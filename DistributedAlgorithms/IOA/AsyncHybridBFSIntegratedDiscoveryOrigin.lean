import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedDiscoveryDelivery

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge}

private def Discovery.unset (d : Discovery Node Edge) : Prop :=
  (∀ i, d.seen i = false) ∧ (∀ e, true ∉ d.wire e)

private theorem unset_preserved {s t : Config Node Edge} {a : Act Node Edge}
    {d : Discovery Node Edge} (unset : d.unset) (noDiscovery : ¬ DiscoveringSearch G s t a) :
    (d.advance G s t a).unset := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | internal | stop | respond => exact unset
  | send port frame =>
    cases frame with
    | work job => exact unset
    | acknowledgment =>
      refine ⟨unset.1,?_⟩
      intro e
      by_cases here : e = port
      · subst e
        simp [Discovery.advance,unset.1,unset.2]
      · simpa [Discovery.advance,Function.update_of_ne here] using unset.2 e
  | receive port frame =>
    cases frame with
    | work job =>
      cases job with
      | wake | register => exact unset
      | search payload =>
        refine ⟨?_,unset.2⟩
        intro i
        by_cases here : i = G.target port
        · subst i
          have nowhere : ¬ ((node s (G.target port)).search.work.distance = none ∧
              (node t (G.target port)).search.work.distance.isSome = true) := noDiscovery
          simpa [Discovery.advance,unset.1] using nowhere
        · simpa [Discovery.advance,Function.update_of_ne here] using unset.1 i
    | acknowledgment =>
      have wireFalse := unset.2 port
      have emptyHead : (d.wire port).headD false = false := by
        cases bits : d.wire port with
        | nil => rfl
        | cons first tail =>
          cases first
          · rfl
          · simp [bits] at wireFalse
      have emptyTail : true ∉ (d.wire port).tail := by
        cases bits : d.wire port with
        | nil => simp
        | cons first tail =>
          exact fun h => wireFalse (by rw [bits]; exact List.mem_cons_of_mem _ h)
      refine ⟨?_,?_⟩
      · intro i
        by_cases here : i = G.target port
        · subst i
          change Function.update d.seen (G.target port)
              (d.seen (G.target port) || (d.wire port).headD false) (G.target port) = false
          rw [Function.update_self,unset.1,emptyHead]
          rfl
        · simpa [Discovery.advance,Function.update_of_ne here] using unset.1 i
      · intro e
        by_cases here : e = port
        · subst e
          simpa [Discovery.advance] using emptyTail
        · simpa [Discovery.advance,Function.update_of_ne here] using unset.2 e

theorem set_flag_has_actual_discovery {r : Path (Config Node Edge) (Act Node Edge)} {n : Nat}
    {i : Node} (set : (discoveryAt G r n).seen i = true) :
    ∃ k < n, ∃ a post, r.events.get? k = some (a,post) ∧
      DiscoveringSearch G (r.stateAt k) post a := by
  classical
  by_contra missing
  have allUnset (k : Nat) (before : k ≤ n) : (discoveryAt G r k).unset := by
    induction k with
    | zero => simp [Discovery.unset,discoveryAt,Discovery.empty]
    | succ k ih =>
      cases hit : r.events.get? k with
      | none => simpa [discoveryAt,hit] using ih (Nat.le_of_succ_le before)
      | some event =>
        obtain ⟨a,t⟩ := event
        have noDiscovery : ¬ DiscoveringSearch G (r.stateAt k) t a :=
          fun discovered => missing ⟨k,Nat.lt_of_succ_le before,a,t,hit,discovered⟩
        simpa [discoveryAt,hit] using unset_preserved (ih (Nat.le_of_succ_le before)) noDiscovery
  rw [(allUnset n le_rfl).1 i] at set
  contradiction


end DistributedAlgorithms.HybridBFS.Integrated

