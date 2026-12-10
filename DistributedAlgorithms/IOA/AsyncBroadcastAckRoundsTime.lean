import DistributedAlgorithms.IOA.AsyncBroadcastAckAnswerTime
import Mathlib.Data.Fintype.Card

namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring ParentRel)
open scoped NNReal ENNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] [Fintype Node]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root value input).Task → Option Duration}

omit [Fintype Node] in
private theorem joined_later (run : r.IsExecution (network G root value input))
    {i : Node} {a b : Nat} (order : a ≤ b) (atA : joined (r.stateAt a) i) :
    joined (r.stateAt b) i := by
  unfold joined at *
  rwa [(joined_node_stable run order atA).2]

private def reached (r : Path (Config Node Edge) (Act Node Edge)) (k : Nat) : Finset Node :=
  Finset.univ.filter fun i => (node (r.stateAt k) i).payload.isSome

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem mem_reached (i : Node) (k : Nat) :
    i ∈ reached r k ↔ joined (r.stateAt k) i := by simp [reached,joined]

omit [Fintype Node] in
private theorem crossing_edge (run : r.IsExecution (network G root value input))
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) (cut : Nat)
    (incomplete : ¬ ∀ i, joined (r.stateAt cut) i) :
    ∃ e, joined (r.stateAt cut) (G.source e) ∧ ¬ joined (r.stateAt cut) (G.target e) := by
  classical
  by_contra! none
  apply incomplete
  intro i
  have path := connected i
  induction path with
  | refl => exact (rooted_joined run cut).1
  | @tail u v _ way already =>
    obtain ⟨e,src,dst⟩ := way
    subst u
    subst v
    exact none e already

private theorem add_cost (x : ℝ≥0) (k : Nat) : (k : ℝ≥0)*x+x = ((k+1 : Nat) : ℝ≥0)*x := by
  simp [Nat.cast_add,add_mul]

/-- Each interval of length ell+3d either finds the population already
joined or adds a new process across an actual graph edge. -/
theorem broadcast_known_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {ell d : Duration}
    (sends : ∀ e, bound (searchTask G root value input e) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ a, time a ≤ (Fintype.card Node : ℝ≥0)*(ell.val+3*d.val) ∧ ∀ i, joined (r.stateAt a) i := by
  let cost : ℝ≥0 := ell.val+3*d.val
  let n := Fintype.card Node
  have gain (steps : Nat) : ∃ a, time a ≤ (steps : ℝ≥0)*cost ∧ min steps n ≤ (reached r a).card := by
    induction steps with
    | zero => exact ⟨0,by simp [clock.origin],by simp⟩
    | succ steps ih =>
      obtain ⟨a,onTime,enough⟩ := ih
      classical
      by_cases all : ∀ i, joined (r.stateAt a) i
      · have univ : reached r a = Finset.univ := by
          ext i
          simp [mem_reached]
          exact all i
        exact ⟨a,onTime.trans (by rw [← add_cost]; exact le_self_add),by simp [univ,n]⟩
      · obtain ⟨e,known,unknown⟩ := crossing_edge run connected a all
        obtain ⟨b,new,due⟩ := search_discovers_by run live clock e (sends e) (deliveries e) known
        have later : a ≤ b := by
          by_contra! tooSoon
          exact unknown (joined_later run tooSoon.le new)
        have enlarged : insert (G.target e) (reached r a) ⊆ reached r b := by
          intro i here
          rcases Finset.mem_insert.mp here with rfl | old
          · exact (mem_reached _ _).mpr new
          · exact (mem_reached _ _).mpr (joined_later run later ((mem_reached _ _).mp old))
        have step := Finset.card_le_card enlarged
        rw [Finset.card_insert_of_notMem (fun present => unknown ((mem_reached _ _).mp present))] at step
        have max : (reached r b).card ≤ n := Finset.card_le_univ _
        have timed : time b ≤ (steps : ℝ≥0)*cost+cost :=
          due.trans (add_le_add_left onTime cost)
        exact ⟨b,(add_cost cost steps) ▸ timed,by omega⟩
  obtain ⟨a,timely,enough⟩ := gain n
  have covers : reached r a = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [n] using enough
  exact ⟨a,timely,fun i => (mem_reached _ _).mp (by rw [covers]; exact Finset.mem_univ _)⟩

private theorem bounded_cut {I : Type} [Fintype I] (clock : r.Admissible (tasks G root value input) bound time)
    (P : I → Config Node Edge → Prop)
    (persists : ∀ i {a b}, a ≤ b → P i (r.stateAt a) → P i (r.stateAt b))
    {anchor : Nat} {limit : ℝ≥0} (anchorOnTime : time anchor ≤ limit)
    (witness : ∀ i, ∃ a, time a ≤ limit ∧ P i (r.stateAt a)) :
    ∃ b ≥ anchor, time b ≤ limit ∧ ∀ i, P i (r.stateAt b) := by
  classical
  let a (i : I) := (witness i).choose
  let last := Finset.univ.sup a
  have lastOnTime : time last ≤ limit := by
    by_cases has : (Finset.univ : Finset I).Nonempty
    · obtain ⟨i,_,eq⟩ := (Finset.univ : Finset I).exists_mem_eq_sup has a
      change last = a i at eq
      rw [eq]
      exact (witness i).choose_spec.1
    · have empty : (Finset.univ : Finset I) = ∅ := Finset.not_nonempty_iff_eq_empty.mp has
      have zero : last = 0 := by simp [last,empty]
      rw [zero,clock.origin]
      exact zero_le
  refine ⟨max anchor last,Nat.le_max_left ..,?_,?_⟩
  · rcases le_total anchor last with prior | later
    · rwa [max_eq_right prior]
    · rwa [max_eq_left later]
  · intro i
    apply persists i _ (witness i).choose_spec.2
    have localLe : a i ≤ last := Finset.le_sup (f := a) (Finset.mem_univ i)
    exact localLe.trans (Nat.le_max_right ..)

omit [Fintype Node] in
private theorem reply_later (run : r.IsExecution (network G root value input))
    {i : Node} {e : Edge} {a b : Nat} (order : a ≤ b)
    (has : ((node (r.stateAt a) i).replies e).isSome) :
    ((node (r.stateAt b) i).replies e).isSome := by
  obtain ⟨ans,known⟩ := Option.isSome_iff_exists.mp has
  exact Option.isSome_iff_exists.mpr ⟨ans,reply_persists run order known⟩

/-- Starting from any boundary where everyone is joined, all nonchild
answers fit within two send-and-delivery intervals. -/
theorem negative_replies_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {ell d : Duration}
    (sends : ∀ e, bound (searchTask G root value input e) = some ell)
    (negative : ∀ e, bound (portTask G root value input e 1) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    {a : Nat} (everyone : ∀ i, joined (r.stateAt a) i) :
    ∃ b ≥ a, time b ≤ time a+2*(ell.val+3*d.val) ∧
      ∀ e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e)),
        (node (r.stateAt a) (G.target e)).parent ≠ some e →
        ((node (r.stateAt b) (G.source e)).replies e).isSome := by
  let step := ell.val+3*d.val
  let wanted (e : Edge) (s : Config Node Edge) :=
    e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e)) →
    (node (r.stateAt a) (G.target e)).parent ≠ some e →
    ((node s (G.source e)).replies e).isSome
  have monotone (e : Edge) {j k : Nat} (after : j ≤ k) (known : wanted e (r.stateAt j)) :
      wanted e (r.stateAt k) := fun port notChild => reply_later run after (known port notChild)
  apply bounded_cut clock wanted monotone le_self_add
  intro e
  classical
  by_cases allowed : e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e))
  · by_cases isChild : (node (r.stateAt a) (G.target e)).parent = some e
    · exact ⟨a,le_self_add,fun _ different => (different isChild).elim⟩
    · obtain ⟨j,m,t,sent,bySend⟩ := search_sent_by run live clock e (sends e) (everyone _) allowed
      have queueNow : Packet.search m ∈ queue (r.stateAt (j+1)) e := by
        rw [Path.poststate sent,queue_sent (run.2 _ _ _ sent)]
        simp
      obtain ⟨k,_,s,receipt,byReceipt⟩ := queued_packet_by run clock e (deliveries e) queueNow
      rcases (first_search run live e ⟨k,Nat.lt_succ_self k,m,s,receipt⟩).2 with child | ⟨f,earlier,pending⟩
      · have equals : (node (r.stateAt a) (G.target e)).parent = some e := by
          rcases le_total a (k+1) with after | before
          · exact (joined_node_stable run after (everyone _)).1.symm.trans child
          · exact parent_persists run before child
        exact (isChild equals).elim
      · have onWire : (node (r.stateAt f) (G.source (G.reverse e))).refusals (G.reverse e) = true := by
          rwa [G.source_reverse]
        obtain ⟨j',t',actual,byReply⟩ :=
          negative_sent_by run live clock (G.reverse e) (negative _) onWire
        obtain ⟨b,stored,byStore⟩ := reply_stored_by run live clock (deliveries _) actual
        rw [G.target_reverse,G.reverse_reverse] at stored
        have boundF : time f ≤ time a+step := by
          have arriving : time (k+1) ≤ time a+step := by
            simpa [step,add_assoc] using byReceipt.trans (add_le_add_left bySend (3*d.val))
          exact (clock.mono earlier).trans arriving
        have returned : time b ≤ time f+step := by
          simpa [step,add_assoc] using byStore.trans (add_le_add_left byReply (3*d.val))
        refine ⟨b,?_,fun _ _ => stored⟩
        simpa [step,two_mul,add_assoc] using returned.trans (add_le_add_left boundF step)
  · exact ⟨a,le_self_add,fun port _ => (allowed port).elim⟩

private def childLink (G : Wiring Node Edge) (s : Config Node Edge) (p c : Node) : Prop :=
  ParentRel G (fun j => (node s j).parent) p c

private noncomputable def descendants (G : Wiring Node Edge) (s : Config Node Edge) (i : Node) : Finset Node := by
  classical
  exact Finset.univ.filter fun j => Relation.ReflTransGen (childLink G s) i j

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem in_descendants {s : Config Node Edge} {i j : Node} :
    j ∈ descendants G s i ↔ Relation.ReflTransGen (childLink G s) i j := by
  classical
  simp [descendants]

private theorem child_descendants_lt (run : r.IsExecution (network G root value input)) (k : Nat)
    {p c : Node} (link : childLink G (r.stateAt k) p c) :
    (descendants G (r.stateAt k) c).card < (descendants G (r.stateAt k) p).card := by
  classical
  have subset : descendants G (r.stateAt k) c ⊆ descendants G (r.stateAt k) p :=
    fun _ below => in_descendants.mpr ((Relation.ReflTransGen.single link).trans (in_descendants.mp below))
  apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset subset).mpr ?_)
  refine ⟨p,in_descendants.mpr .refl,?_⟩
  intro reversed
  have path := in_descendants.mp reversed
  have wellFounded : WellFounded (childLink G (r.stateAt k)) := parent_wellFounded run k
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with equal | loop
  · subst c
    exact wellFounded.irrefl.irrefl p link
  · exact wellFounded.transGen.irrefl.irrefl p ((Relation.TransGen.single link).trans loop)

omit [Fintype Node] in
private theorem outgoing_stays (run : r.IsExecution (network G root value input))
    {i : Node} {a b : Nat} (after : a ≤ b) (joinedA : joined (r.stateAt a) i) :
    outgoing G i (node (r.stateAt b) i) = outgoing G i (node (r.stateAt a) i) := by
  unfold outgoing
  rw [(joined_node_stable run after joinedA).1]

/-- At a boundary with all joins and nonchild answers already observed,
subtree aggregation consumes one send-and-delivery interval per
strict decrease of the descendant set. -/
theorem subtree_ready_by (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {ell d : Duration}
    (positive : ∀ e, bound (portTask G root value input e 2) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    {a : Nat} (everyone : ∀ i, joined (r.stateAt a) i)
    (negatives : ∀ e ∈ outgoing G (G.source e) (node (r.stateAt a) (G.source e)),
      (node (r.stateAt a) (G.target e)).parent ≠ some e →
      ((node (r.stateAt a) (G.source e)).replies e).isSome)
    (i : Node) :
    ∃ b ≥ a, time b ≤ time a+(Fintype.card Node : ℝ≥0)*(ell.val+3*d.val) ∧ ready G i (node (r.stateAt b) i) := by
  classical
  let size (i : Node) := (descendants G (r.stateAt a) i).card
  let step := ell.val+3*d.val
  have prove (n : Nat) : ∀ i, size i = n → ∃ b ≥ a, time b ≤ time a+(n : ℝ≥0)*step ∧
      ready G i (node (r.stateAt b) i) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i sizeI
      let wanted (e : Edge) (s : Config Node Edge) :=
        e ∈ outgoing G i (node (r.stateAt a) i) → ((node s i).replies e).isSome
      have persists (e : Edge) {b c : Nat} (later : b ≤ c) (known : wanted e (r.stateAt b)) :
          wanted e (r.stateAt c) := fun port => reply_later run later (known port)
      have witnesses (e : Edge) : ∃ b, time b ≤ time a+(n : ℝ≥0)*step ∧ wanted e (r.stateAt b) := by
        by_cases eligible : e ∈ outgoing G i (node (r.stateAt a) i)
        · have owner : G.source e = i := (Finset.mem_filter.mp eligible).2.1
          subst i
          by_cases child : (node (r.stateAt a) (G.target e)).parent = some e
          · have smaller := child_descendants_lt run a (show childLink G (r.stateAt a) (G.source e) (G.target e) from
                ⟨e,child,rfl⟩)
            change size (G.target e) < size (G.source e) at smaller
            rw [sizeI] at smaller
            obtain ⟨b,later,childTime,readyChild⟩ := ih _ smaller _ rfl
            have notRoot : G.target e ≠ root := by
              intro eq
              rw [eq,(rooted_joined run a).2.1] at child
              contradiction
            have kept := parent_persists run later child
            obtain ⟨j,result,t,hit,sendTime⟩ := positive_sent_by run live clock notRoot
              (G.source_reverse e) (positive _) kept readyChild
            obtain ⟨c,observed,answerTime⟩ := reply_stored_by run live clock (deliveries _) hit
            rw [G.target_reverse,G.reverse_reverse] at observed
            have reportedBy : time c ≤ time b+step := by
              simpa [step,add_assoc] using answerTime.trans (add_le_add_left sendTime (3*d.val))
            have cast : (↑(size (G.target e)+1) : ℝ≥0) ≤ ↑n := by exact_mod_cast Nat.succ_le_of_lt smaller
            have multiply : (↑(size (G.target e)+1) : ℝ≥0)*step ≤ (n : ℝ≥0)*step := by
              gcongr
            have within : time c ≤ time a+(↑(size (G.target e)+1) : ℝ≥0)*step := by
              rw [← add_cost]
              simpa [add_assoc] using reportedBy.trans (add_le_add_left childTime step)
            exact ⟨c,within.trans (add_le_add_right multiply (time a)),fun _ => observed⟩
          · exact ⟨a,le_self_add,fun _ => negatives e eligible child⟩
        · exact ⟨a,le_self_add,fun port => (eligible port).elim⟩
      obtain ⟨b,after,onTime,all⟩ :=
        bounded_cut clock wanted persists (anchor := a) le_self_add witnesses
      refine ⟨b,after,onTime,joined_later run after (everyone i),?_⟩
      intro e port
      rw [outgoing_stays run after (everyone i)] at port
      exact all e port
  obtain ⟨b,later,when,done⟩ := prove (size i) i rfl
  have bound : size i ≤ Fintype.card Node := Finset.card_le_univ _
  have cast : (size i : ℝ≥0) ≤ ↑(Fintype.card Node) := by exact_mod_cast bound
  have multiply : (size i : ℝ≥0)*step ≤ (Fintype.card Node : ℝ≥0)*step := by gcongr
  exact ⟨b,later,when.trans (add_le_add_right multiply (time a)),done⟩

/-- Every admissible clock for the actual stop-free broadcast gives a
root report in linear time. The three-delivery factor charges a FIFO
packet for the two other possible packet kinds queued ahead of it. -/
theorem root_reports_within_linear_time (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (clock : r.Admissible (tasks G root value input) bound time) {ell d : Duration}
    (search : ∀ e, bound (searchTask G root value input e) = some ell)
    (negative : ∀ e, bound (portTask G root value input e 1) = some ell)
    (positive : ∀ e, bound (portTask G root value input e 2) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    (output : bound (outputTask G root value input) = some ell)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ j result t, r.events.get? j = some (.respond root result,t) ∧
      time (j+1) ≤ (2*(Fintype.card Node : ℝ≥0)+2)*(ell.val+3*d.val)+ell.val ∧
      (∀ i, (node (r.stateAt j) i).payload = some value ∧ input i ≤ result) ∧ ∃ i, result = input i := by
  let step := ell.val+3*d.val
  let n : ℝ≥0 := Fintype.card Node
  obtain ⟨a,knownBy,all⟩ := broadcast_known_by run live clock search deliveries connected
  obtain ⟨b,later,answered,negAtB⟩ := negative_replies_by run live clock search negative deliveries all
  have everyone (i) := joined_later run later (all i)
  have priorAnswers (e : Edge) (port : e ∈ outgoing G (G.source e) (node (r.stateAt b) (G.source e)))
      (notChild : (node (r.stateAt b) (G.target e)).parent ≠ some e) :
      ((node (r.stateAt b) (G.source e)).replies e).isSome := by
    rw [outgoing_stays run later (all _)] at port
    rw [(joined_node_stable run later (all (G.target e))).1] at notChild
    exact negAtB e port notChild
  obtain ⟨c,_,children,readyRoot⟩ :=
    subtree_ready_by run live clock positive deliveries everyone priorAnswers root
  obtain ⟨j,result,t,hit,timely⟩ := root_report_by run live clock output readyRoot
  have first : time b ≤ n*step+2*step :=
    answered.trans (add_le_add_left knownBy (2*step))
  have second : time c ≤ (n*step+2*step)+n*step :=
    children.trans (add_le_add_left first (n*step))
  have final : time (j+1) ≤ ((n*step+2*step)+n*step)+ell.val :=
    timely.trans (add_le_add_left second ell.val)
  have algebra : ((n*step+2*step)+n*step)+ell.val = (2*n+2)*step+ell.val := by ring
  rw [algebra] at final
  exact ⟨j,result,t,hit,final,root_report_maximum run connected hit⟩

/-- In the fixed fair execution the actual root completion is unique,
so the same bound applies to its worst admissible clock. -/
theorem root_timeUntil_linear (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    (domain : Nonempty (r.Clock fair bound)) {ell d : Duration}
    (search : ∀ e, bound (searchTask G root value input e) = some ell)
    (negative : ∀ e, bound (portTask G root value input e 1) = some ell)
    (positive : ∀ e, bound (portTask G root value input e 2) = some ell)
    (deliveries : ∀ e, bound (deliveryTask G root value input e) = some d)
    (output : bound (outputTask G root value input) = some ell)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ (j : r.EventOccurrence) (result : Nat) (t : Config Node Edge),
      r.events.get? j.val = some (.respond root result,t) ∧
      r.timeUntil fair bound domain j ≤
        ((((2*(Fintype.card Node : ℝ≥0)+2)*(ell.val+3*d.val)+ell.val) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨first⟩ := domain
  obtain ⟨j,result,t,hit,_,_⟩ :=
    root_reports_within_linear_time fair.1 live first.property search negative positive deliveries output connected
  let occurrence : r.EventOccurrence := ⟨j,by rw [hit]; rfl⟩
  refine ⟨occurrence,result,t,hit,?_⟩
  apply iSup_le
  intro clock
  obtain ⟨k,other,s,reported,due,_⟩ :=
    root_reports_within_linear_time fair.1 live clock.property search negative positive deliveries output connected
  have same := root_reports_once fair.1 reported hit
  apply ENNReal.coe_le_coe.mpr
  change clock.val (j+1) ≤ _
  rwa [same] at due

end DistributedAlgorithms.AsyncBroadcastAck
