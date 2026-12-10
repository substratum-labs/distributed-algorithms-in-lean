import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedDiscoveryCarrier

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def Discovery.carried (G : Wiring Node Edge) (root : Node)
    (s : Config Node Edge) (d : Discovery Node Edge) : Prop :=
  (∃ i, d.seen i = true ∧ carriesDiscovery G root i (node s i)) ∨
    ∃ e, true ∈ d.wire e

private theorem seen_kept {s t : Config Node Edge} {a : Act Node Edge}
    {d : Discovery Node Edge} {i : Node} (seen : d.seen i = true) :
    (d.advance G s t a).seen i = true := by
  cases a with
  | invoke _ x => exact x.elim
  | internal | stop | respond => exact seen
  | send port frame => cases frame <;> exact seen
  | receive port frame =>
    cases frame with
    | acknowledgment =>
      by_cases here : i = G.target port
      · subst i
        simp [Discovery.advance,seen]
      · simp [Discovery.advance,Function.update_of_ne here,seen]
    | work job =>
      cases job with
      | wake | register => exact seen
      | search payload =>
        by_cases here : i = G.target port
        · subst i
          simp [Discovery.advance,seen]
        · simp [Discovery.advance,Function.update_of_ne here,seen]

private theorem wire_truth_advanced {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t)
    (valid : CreditInvariant G root s) {d : Discovery Node Edge}
    {e : Edge} (carried : true ∈ d.wire e) :
    (d.advance G s t a).carried G root t := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | internal | respond => exact Or.inr ⟨e,carried⟩
  | send port frame =>
    cases frame with
    | work job => exact Or.inr ⟨e,carried⟩
    | acknowledgment =>
      by_cases here : e = port
      · subst port
        exact Or.inr ⟨e,by simpa [Discovery.advance] using
          (List.mem_append_left [d.seen (G.source e)] carried)⟩
      · exact Or.inr ⟨e,by simpa [Discovery.advance,Function.update_of_ne here] using carried⟩
  | receive port frame =>
    cases frame with
    | work job => cases job <;> exact Or.inr ⟨e,carried⟩
    | acknowledgment =>
      by_cases here : e = port
      · subst port
        cases bits : d.wire e with
        | nil => simp [bits] at carried
        | cons head tail =>
          rw [bits,List.mem_cons] at carried
          rcases carried with first | remains
          · subst head
            refine Or.inl ⟨G.target e,?_,Or.inl (acknowledgment_receiver_owns move valid)⟩
            simp [Discovery.advance,bits]
          · exact Or.inr ⟨e,by simpa [Discovery.advance,bits] using remains⟩
      · exact Or.inr ⟨e,by simpa [Discovery.advance,Function.update_of_ne here] using carried⟩

theorem discovery_carrier_preserved {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t)
    (valid : CreditInvariant G root s) {d : Discovery Node Edge}
    (carried : d.carried G root s) : (d.advance G s t a).carried G root t := by
  rcases carried with ⟨i, seen, localCarrier⟩ | ⟨e, wireCarrier⟩
  · by_cases here : actor G a = i
    · subst i
      have step := actor_step move
      rcases local_discovery_carrier step (valid.incoming (actor G a)) localCarrier with
        remains | ⟨port,sent,source⟩
      · exact Or.inl ⟨actor G a, seen_kept seen, remains⟩
      · subst a
        change d.seen (G.source port) = true at seen
        exact Or.inr ⟨port,by simp [Discovery.advance,seen]⟩
    · exact Or.inl ⟨i, seen_kept seen,(other_endpoint move here).symm ▸ localCarrier⟩
  · exact wire_truth_advanced move valid wireCarrier

def DiscoveringSearch (G : Wiring Node Edge) (s t : Config Node Edge) : Act Node Edge → Prop
  | .receive e (.work (.search _)) =>
    (node s (G.target e)).search.work.distance = none ∧
    (node t (G.target e)).search.work.distance.isSome = true
  | _ => False

theorem actual_discovery_creates_carrier {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t)
    (running : ∀ i, (node s i).stopped = false)
    (found : DiscoveringSearch G s t a) (d : Discovery Node Edge) :
    (d.advance G s t a).carried G root t := by
  cases a with
  | invoke _ x => exact x.elim
  | internal | stop | respond | send => exact found.elim
  | receive port frame =>
    cases frame with
    | acknowledgment => exact found.elim
    | work job =>
      cases job with
      | wake | register => exact found.elim
      | search payload =>
        have action : localStep G root b old parents (G.target port) (node s (G.target port))
            (.receive port (.work (.search payload))) (node t (G.target port)) := actor_step move
        obtain ⟨_,post⟩ := action
        refine Or.inl ⟨G.target port,?_,Or.inl ?_⟩
        · have before := found.1
          have after := found.2
          simp [Discovery.advance,before,after]
        · rw [post]
          exact received_work_owns (.search payload) (running _)

theorem actual_discovery_persists_to_cut (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (n : Nat)
    (witness : ∃ k < n, ∃ a t, r.events.get? k = some (a,t) ∧
      DiscoveringSearch G (r.stateAt k) t a) :
    (discoveryAt G r n).carried G root (r.stateAt n) := by
  induction n with
  | zero => obtain ⟨_,invalid,_⟩ := witness; omega
  | succ n ih =>
    obtain ⟨k,before,a,t,hit,discovery⟩ := witness
    by_cases last : k = n
    · subst k
      rw [Path.poststate hit]
      simpa [discoveryAt,hit] using actual_discovery_creates_carrier
        (run.2 _ _ _ hit) (actual_running run live n) discovery (discoveryAt G r n)
    · have earlier := ih ⟨k,by omega,a,t,hit,discovery⟩
      cases step : r.events.get? n with
      | none => simpa [discoveryAt,Path.stateAt,step] using earlier
      | some event =>
        obtain ⟨a,post⟩ := event
        rw [Path.poststate step]
        simpa [discoveryAt,step] using discovery_carrier_preserved
          (run.2 _ _ _ step) (actual_credits run live n) earlier

/-- Every prior physical first discovery is reflected in the root's
bit at its actual report. The report needs no global label inspection. -/
theorem prior_discovery_sets_root_flag (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) {n : Nat} {t : Config Node Edge}
    (report : r.events.get? n = some (.respond root (),t))
    (witness : ∃ k < n, ∃ a post, r.events.get? k = some (a,post) ∧
      DiscoveringSearch G (r.stateAt k) post a) :
    (discoveryAt G r n).seen root = true := by
  let d := discoveryAt G r n
  let s := r.stateAt n
  have cleared := actual_report_physically_drained run live report
  have valid := actual_credits run live n
  rcases actual_discovery_persists_to_cut run live n witness with ⟨i,seen,held⟩ | ⟨e,onWire⟩
  · rcases held with ⟨atRoot | engaged⟩ | ⟨e,source,positive⟩
    · exact atRoot ▸ seen
    · cases choice : (node s i).engagedVia with
      | none => simp [s,choice] at engaged
      | some e =>
        have target := valid.incoming i e choice
        have debt := valid.balanced e
        rw [(cleared e).2.2] at debt
        unfold credit at debt
        rw [target,choice,ite_eq_left rfl] at debt
        omega
    · have zero := (cleared e).2.1
      rw [source] at zero
      omega
  · have aligned := actual_discovery_alignment run n e
    rw [(cleared e).1] at aligned
    have empty : d.wire e = [] := List.length_eq_zero_iff.mp aligned
    change true ∈ d.wire e at onWire
    simp [empty] at onWire


end DistributedAlgorithms.HybridBFS.Integrated

