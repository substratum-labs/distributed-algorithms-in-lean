import DistributedAlgorithms.IOA.AsyncGHSBranchGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- The indices of physical Connect sends in the prefix ending at
state n. Queue staging, delivery and local reconsideration are
different actions and contribute no indices. -/
def ConnectSends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {j : Fin n // ∃ p l t, r.events.get? j.val = some (.send p (.connect l),t)}

/-- Every actual Connect send maps injectively to an orientation of
a Branch edge at the end of the prefix. -/
private noncomputable def connectSendsToDarts
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (n : Nat) : ConnectSends r n ↪ (BranchGraph W (r.stateAt n)).Dart := by
  let H := BranchGraph W (r.stateAt n)
  classical
  let port (j : ConnectSends r n) := j.property.choose
  have sent (j : ConnectSends r n) :
      ∃ l t, r.events.get? j.val.val = some (.send (port j) (.connect l),t) :=
    j.property.choose_spec
  let dart (j : ConnectSends r n) : H.Dart :=
    ⟨(W.source (port j),W.target (port j)), by
      obtain ⟨l,t,event⟩ := sent j
      have marked := branch_persists run.2 j.val.isLt.le (sent_connect_has_branch run event)
      exact Or.inl ⟨port j,rfl,rfl,marked⟩⟩
  refine ⟨dart,?_⟩
  intro i j eq
  have eqPort : port i = port j := onePort
    (congrArg (fun d : H.Dart => d.fst) eq) (congrArg (fun d : H.Dart => d.snd) eq)
  obtain ⟨l,u,first⟩ := sent i
  obtain ⟨m,v,second⟩ := sent j
  rw [←eqPort] at second
  exact Subtype.ext (Fin.ext (connect_send_index_unique run first second))

/-- The number of physical Connect sends up to state n is bounded by
twice the number of distinct undirected Branch edges by that state. -/
theorem connect_sends_le_twice_branch_edges
    [Fintype Node] (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p) (n : Nat) :
    Nat.card (ConnectSends r n) ≤ 2 * (BranchGraph W (r.stateAt n)).edgeSet.ncard := by
  classical
  let H := BranchGraph W (r.stateAt n)
  let sendDart := connectSendsToDarts W run onePort n
  have bound := Nat.card_le_card_of_injective sendDart sendDart.injective
  have cardDarts : Nat.card H.Dart = 2 * H.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, H.dart_card_eq_twice_card_edges, edgeFinset_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rwa [cardDarts] at bound

/-- Whenever the marked graph at the prefix boundary is a forest,
there are at most two physical Connect sends per possible tree edge. -/
theorem connect_sends_le_twice_vertex_sub_one_of_acyclic
    [Fintype Node] [Nonempty Node] (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {n : Nat} (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    Nat.card (ConnectSends r n) ≤ 2 * (Fintype.card Node - 1) := by
  apply (connect_sends_le_twice_branch_edges W run onePort n).trans
  apply Nat.mul_le_mul_left
  have bound := forest.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at bound
  omega


end DistributedAlgorithms.GHS.Protocol

