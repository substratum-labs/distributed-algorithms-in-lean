import DistributedAlgorithms.IOA.AsyncGHSAtomicRequestIdentity
import DistributedAlgorithms.IOA.AsyncGHSAtomicSearchParticipation
import DistributedAlgorithms.IOA.AsyncGHSSearchParticipationForest

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem search_credit_names_exact_level {p : Port} {l f level : Nat} {mode : Mode}
    (credit : childSearchAt level (p,.initiate l f mode) = true) :
    mode = .searching ∧ l = level := by
  cases mode <;> simp_all [childSearchAt]

/-- At the image of a zero-count physical boundary, an earlier physical
search request marked as a credit by its actual stage has a counted
nonparent Report service with that exact request send. The claim assumes the
probe and debit-origin invariants only before the observation. -/
theorem atomic_zero_report_count_has_exact_return
    (run : r.IsExecution (network G)) {n a p l f mode t}
    (stage : AtomicInitiateStage G r p l f mode a)
    (sent : r.events.get? a = some (.send p (.initiate l f mode),t))
    (credit : childSearchAt (stage.post (.inl (G.source p))).level (p,.initiate l f mode) = true)
    (before : a < n)
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor k, k < n → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin G r actor k))
    (zero : (((projectAtomic G r).stateAt (r.localCount (atomicHandlerNetwork G) n)).localState
      (G.source p)).reportsDue = 0) :
    ∃ k < n, ∃ answer : CountedDebitOrigin G r (G.source p) k,
      answer.epoch.requestSend = a := by
  have ⟨searching,level⟩ := search_credit_names_exact_level credit
  have stable := stage.stableLevel _ stage.before le_rfl
  have counted : CountedSearchSend (G := G) r (G.source p) a :=
    ⟨p,l,f,t,by simpa only [searching] using sent,rfl,level.trans stable.symm⟩
  rw [show (projectAtomic G r).stateAt (r.localCount (atomicHandlerNetwork G) n) = _ from
    (atomic_handler_execution run).2 n] at zero
  exact counted_request_has_debit_at_zero run counts origins zero counted before

/-- A searching installation may post its Report in that same
handler. This can only happen with an empty list of new children
and no inherited count, and the immediate candidate is absent. -/
theorem atomic_immediate_search_report_has_no_child
    (run : r.IsExecution (network G)) {j i p l core tail t e value}
    (event : (projectAtomic G r).events.get? j = some (.internal i (),t))
    (head : (((projectAtomic G r).stateAt j).localState i).inbox =
      (p,.initiate l core .searching) :: tail)
    (emitted : (e,Packet.report value) ∈ atomicHandlerBatch G (projectAtomic G r) i j) :
    let before := ((projectAtomic G r).stateAt j).localState i
    installationChildren G before i p = [] ∧ before.reportsDue = 0 ∧ value = none := by
  obtain ⟨_,_,_,counter,_,_,_,suffix,batch,shape⟩ :=
    atomic_search_installation_broadcasts_to_exact_children run event head
  obtain ⟨_,zero,_,_,_,_⟩ := atomic_emitted_report_has_ready_snapshot run event emitted
  rw [zero] at counter
  let before := ((projectAtomic G r).stateAt j).localState i
  let children := installationChildren G before i p
  change 0 = before.reportsDue + children.length at counter
  have empty : children = [] := List.length_eq_zero_iff.mp (by omega)
  have dueZero : before.reportsDue = 0 := by omega
  refine ⟨empty,dueZero,?_⟩
  change atomicHandlerBatch G (projectAtomic G r) i j = _ at batch
  rw [batch,show installationChildren G before i p = [] from empty] at emitted
  rcases shape with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩
  · simp at emitted
  · simp at emitted
  · exact (Packet.report.inj (Prod.mk.inj (List.mem_singleton.mp emitted)).2)

/-- One concrete leaf handler can correspond to two abstract moves:
it begins the search and posts its immediate Report at the same
atomic index. -/
theorem ParticipationForest.begin_and_report_leaf
    {s : ParticipationForest Node} {v : Node}
    (waiting : s.color v = .waiting)
    (parent : ∀ p, s.child p v → s.color p = .searching)
    (leaf : ∀ c, ¬ s.child v c) :
    Relation.ReflTransGen ParticipationForest.Move s
      ((s.recolor v .searching).recolor v .reported) := by
  have beginSearch : ParticipationForest.Move s (s.recolor v .searching) :=
    .handler (.begin waiting parent)
  have finishSearch : ParticipationForest.Move (s.recolor v .searching)
      ((s.recolor v .searching).recolor v .reported) :=
    .handler (.finish (Function.update_self _ _ _) (fun c edge => (leaf c edge).elim))
  exact (Relation.ReflTransGen.single beginSearch).tail finishSearch


end DistributedAlgorithms.GHS.Protocol

