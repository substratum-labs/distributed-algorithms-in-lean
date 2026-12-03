import DistributedAlgorithms.IOA.LabeledFIFOProjection
import DistributedAlgorithms.IOA.Hide
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-! An asynchronous multicast network of endpoint automata and pairwise FIFO links. -/
namespace DistributedAlgorithms.IOA.Multicast

open SerialFIFO

inductive Action (Node M Input Output Local : Type) where
  | invoke (atNode : Node) (x : Input)
  | respond (atNode : Node) (y : Output)
  | stop (atNode : Node)
  | internal (atNode : Node) (detail : Local)
  | send («from» : Node) (targets : Finset Node) (msg : M)
  | receive (src dst : Node) (msg : M)

variable {Node M Input Output Local : Type}
local notation "Act" => Action Node M Input Output Local
abbrev Component (Node : Type) := Node ⊕ (Node × Node)

/-- Broadcast sends a message to every node, including the source. -/
def broadcast [Fintype Node] (i : Node) (m : M) : Act :=
  .send i Finset.univ m

/-- One controlling component, if any. Internal actions remain private. -/
def control : Act → Option (Component Node × Role)
  | .invoke .. | .stop .. => none
  | .respond i _ => some (.inl i, .output)
  | .internal i _ => some (.inl i, .internal)
  | .send i _ _ => some (.inl i, .output)
  | .receive i j _ => some (.inr (i, j), .output)

variable [DecidableEq Node]

/-- Input participation for endpoints and addressed pairwise links. -/
def listener (c : Component Node) (a : Act) : Bool :=
  match c, a with
  | .inl i, .invoke j _ => decide (i = j)
  | .inl i, .stop j => decide (i = j)
  | .inl i, .receive _ j _ => decide (i = j)
  | .inr e, .send i targets _ => decide (i = e.1 ∧ e.2 ∈ targets)
  | _, _ => false

def role (c : Component Node) (a : Act) : Role :=
  if control a = some (c, .output) then .output
  else if control a = some (c, .internal) then .internal
  else if listener c a then .input else .absent

structure Endpoints (State : Node → Type) (M Input Output Local : Type) where
  process : (i : Node) → Automaton (State i) (Action Node M Input Output Local)
  interface : ∀ i a, (process i).role a = role (.inl i) a

def port (e : Node × Node) : Act → Option (Port × M)
  | .send i targets m => if i = e.1 ∧ e.2 ∈ targets then some (.send, m) else none
  | .receive i j m => if i = e.1 ∧ j = e.2 then some (.receive, m) else none
  | _ => none

/-- A link uses the same FIFO queue as a standalone channel. -/
abbrev fifo (e : Node × Node) : Automaton (List M) Act := LabeledFIFO.channel (port e)

def LocalState (State : Node → Type) (M : Type) : Component Node → Type
  | .inl i => State i
  | .inr _ => List M

variable {State : Node → Type}

def family (P : Endpoints State M Input Output Local)
    (c : Component Node) : Automaton (LocalState State M c) Act :=
  match c with
  | .inl i => P.process i
  | .inr e => fifo e

theorem family_role (P : Endpoints State M Input Output Local) (c : Component Node)
    (a : Act) : (family P c).role a = role c a := by
  cases c with
  | inl i => exact P.interface i a
  | inr e =>
    rcases e with ⟨u, v⟩
    cases a with
    | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
      simp [family, fifo, LabeledFIFO.channel, port, role, control, listener]
    | send i targets m =>
      by_cases h : i = u ∧ v ∈ targets <;>
        simp [family, fifo, LabeledFIFO.channel, port, role, control, listener, h]
    | receive i j m =>
      by_cases h : i = u ∧ j = v <;>
        simp [family, fifo, LabeledFIFO.channel, port, role, control, listener, h]

private theorem output_iff (c : Component Node) (a : Act) :
    role c a = .output ↔ control a = some (c, .output) := by
  unfold role
  by_cases h1 : control a = some (c, .output)
  · simp [h1]
  · by_cases h2 : control a = some (c, .internal)
    · simp [h2]
    · by_cases h3 : listener c a = true <;> simp [h1, h2, h3]

private theorem internal_iff (c : Component Node) (a : Act) :
    role c a = .internal ↔ control a = some (c, .internal) := by
  unfold role
  by_cases h1 : control a = some (c, .output)
  · simp [h1]
  · by_cases h2 : control a = some (c, .internal)
    · simp [h2]
    · by_cases h3 : listener c a = true <;> simp [h1, h2, h3]

private theorem internal_unheard {c d : Component Node} {a : Act}
    (h : control a = some (c, .internal)) : listener d a = false := by
  cases a <;> cases d <;> simp_all [control, listener]

private theorem other_absent {c d : Component Node} {a : Act} (ne : c ≠ d)
    (h : role c a = .internal) : role d a = .absent := by
  have owned := (internal_iff c a).1 h
  have h1 : control a ≠ some (d, .output) := by
    rw [owned]; simp
  have h2 : control a ≠ some (d, .internal) := by
    rw [owned]; simp [ne]
  simp [role, h1, h2, internal_unheard owned]

private theorem finset_exists_list {α : Type} [DecidableEq α] (s : Finset α) :
    ∃ l : List α, ∀ x, x ∈ s ↔ x ∈ l := by
  refine Finset.induction_on s ⟨[], by simp⟩ ?_
  intro a t _ ⟨l, hl⟩
  exact ⟨a :: l, by simp [hl]⟩

private theorem participants_iff (a : Act) :
    ∃ L : List (Component Node), ∀ c, role c a ≠ .absent ↔ c ∈ L := by
  cases a with
  | invoke i _ =>
    refine ⟨[.inl i], fun c => ?_⟩
    cases c <;> simp [role, control, listener]
  | respond i _ =>
    refine ⟨[.inl i], fun c => ?_⟩
    cases c with
    | inl u =>
      simp [role, control, listener]
      exact eq_comm
    | inr e =>
      simp [role, control, listener]
  | stop i =>
    refine ⟨[.inl i], fun c => ?_⟩
    cases c <;> simp [role, control, listener]
  | internal i _ =>
    refine ⟨[.inl i], fun c => ?_⟩
    cases c with
    | inl u =>
      simp [role, control, listener]
      exact eq_comm
    | inr e =>
      simp [role, control, listener]
  | send i targets _ =>
    rcases finset_exists_list targets with ⟨ts, hts⟩
    refine ⟨.inl i :: ts.map (fun v => .inr (i, v)), fun c => ?_⟩
    cases c with
    | inl u =>
      simp [role, control, listener]
      exact eq_comm
    | inr e =>
      rcases e with ⟨u, v⟩
      constructor
      · intro h
        simp [role, control, listener] at h
        rcases h with ⟨rfl, hv⟩
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨v, (hts v).1 hv, rfl⟩)
      · intro h
        rcases List.mem_cons.1 h with h1 | h2
        · cases h1
        · rcases List.mem_map.1 h2 with ⟨w, hw, heq⟩
          have hpair := Prod.mk.inj (Sum.inr.inj heq)
          simp [role, control, listener, hpair.1, ← hpair.2, (hts w).2 hw]
  | receive i j _ =>
    refine ⟨[.inr (i, j), .inl j], fun c => ?_⟩
    cases c with
    | inl u =>
      simp [role, control, listener]
    | inr e =>
      rcases e with ⟨u, v⟩
      simp [role, control, listener]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- Every label has at most one controller and finitely many listeners (at most one
endpoint, or the target links of a finite destination set), even when `Node` is
infinite. Thus each label has finite participation. -/
theorem compatible (P : Endpoints State M Input Output Local) : FamilyCompatible (family P) where
  pairwise c d ne a := by
    rw [family_role, family_role]
    refine ⟨?_, other_absent ne, other_absent (Ne.symm ne)⟩
    intro hc hd
    rw [output_iff] at hc hd
    exact ne (congrArg Prod.fst (Option.some.inj (hc.symm.trans hd)))
  finite_participation a := by
    rcases participants_iff a with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    intro c
    rw [family_role]
    have hc := hL c
    grind

noncomputable def network (P : Endpoints State M Input Output Local) :=
  familyProduct (family P) (compatible P)

/-- Link traffic is hidden from the endpoint service trace. Stop inputs stay visible. -/
def communication : Act → Bool
  | .send .. | .receive .. => true
  | _ => false

noncomputable def service (P : Endpoints State M Input Output Local) :=
  hide (network P) communication

/-- Hiding changes observability, while the original execution remains available
for communication accounting. -/
theorem service_observable (P : Endpoints State M Input Output Local)
    (r : Path ((c : Component Node) → LocalState State M c) Act) :
    r.observable (service P) =
      (r.observable (network P)).filter (fun a => !communication a) := by
  unfold Path.observable Word.filter
  rw [Word.filterMap_filterMap]
  congr 1
  funext a
  cases hr : (network P).role a <;> cases hh : communication a <;>
    simp [service, hide, external, hr, hh, Option.guard]

section Delivery

variable {Node M Input Output Local : Type} [DecidableEq Node]
variable {State : Node → Type}

local notation "Label" => Action Node M Input Output Local

abbrev NetworkState (ProcState : Node → Type) (Payload : Type) :=
  (c : Component Node) → LocalState ProcState Payload c

/-- Read the state of one sender–receiver queue. -/
abbrev linkQueue (s : NetworkState State M) (edge : Node × Node) : List M :=
  s (.inr edge)

variable (P : Endpoints State M Input Output Local)

omit [DecidableEq Node] in
/-- One submission is one communication event regardless of recipient count. -/
theorem submission_count_step {W : Type} {r : Path W Label} {i : Nat} {src : Node}
    {targets : Finset Node} {m : M} {t : W}
    (event : r.events.get? i = some (.send src targets m, t)) :
    r.events.count (fun e => match e.1 with | .send .. => some () | _ => none) (i+1) =
      r.events.count (fun e => match e.1 with | .send .. => some () | _ => none) i + 1 := by
  simp [Word.count_succ, event]

/-- Each addressed FIFO gains exactly one copy, and every other FIFO
remains unchanged, in the same global step. -/
theorem submission_queue_step {s t : NetworkState State M} {src : Node} {edge : Node × Node}
    {targets : Finset Node} {m : M}
    (step : (network P).step s (.send src targets m) t) :
    linkQueue t edge =
      if src = edge.1 ∧ edge.2 ∈ targets then linkQueue s edge ++ [m]
      else linkQueue s edge := by
  have component := step.2 (.inr edge)
  by_cases addressed : src = edge.1 ∧ edge.2 ∈ targets
  · simpa [Participates, family, fifo, LabeledFIFO.channel, port, addressed,
      SerialFIFO.single, SerialFIFO.channel] using component
  · simpa [Participates, family, fifo, LabeledFIFO.channel, port, addressed, LocalState] using component

/-- For finite populations, count the changed queues over all ordered pairs,
including pairs whose source did not submit the message. -/
theorem submission_fanout [Fintype Node] {s t : NetworkState State M} {src : Node}
    {targets : Finset Node} {m : M}
    (step : (network P).step s (.send src targets m) t) :
    (Finset.univ.filter (fun edge : Node × Node =>
      (linkQueue t edge).length ≠
        (linkQueue s edge).length)).card = targets.card := by
  let outgoing : Node ↪ Node × Node := ⟨fun dst => (src, dst), fun _ _ eq => congrArg Prod.snd eq⟩
  suffices eq : (Finset.univ.filter (fun edge : Node × Node =>
      (linkQueue t edge).length ≠
        (linkQueue s edge).length)) = targets.map outgoing by
    rw [eq, Finset.card_map]
  ext edge
  rw [Finset.mem_filter, Finset.mem_map, submission_queue_step P (edge := edge) step]
  have addressed : (∃ dst ∈ targets, outgoing dst = edge) ↔ src = edge.1 ∧ edge.2 ∈ targets := by
    constructor
    · rintro ⟨dst, member, rfl⟩
      exact ⟨rfl, member⟩
    · rintro ⟨source, member⟩
      exact ⟨edge.2, member, Prod.ext source rfl⟩
  rw [addressed]
  by_cases member : src = edge.1 ∧ edge.2 ∈ targets
  · let before : List M := s (.inr edge)
    simp only [Finset.mem_univ, true_and, member, iff_true]
    change (before ++ [m]).length ≠ before.length
    simp
  · simp [member]

variable [Nonempty M]

omit [Nonempty M] in
private theorem input_port (src dst : Node) (m : M) :
    port (src, dst) (.receive src dst m : Label) = some (.receive, m) := by
  simp [port]

noncomputable def submitRank (r : Path (NetworkState State M) Label)
    (src dst : Node) (n : Nat) : Nat :=
  (LabeledFIFO.submitted r (port (src,dst)) (fun s => s (.inr (src,dst))) n).length

noncomputable def deliveryRank (r : Path (NetworkState State M) Label)
    (src dst : Node) (n : Nat) : Nat :=
  (LabeledFIFO.delivered r (port (src,dst)) (fun s => s (.inr (src,dst))) n).length

omit [Nonempty M] in
private theorem decode_submit {a : Label} {src dst : Node} {m : M}
    (decoded : port (src,dst) a = some (.send, m)) :
    ∃ targets, a = .send src targets m ∧ dst ∈ targets := by
  cases a <;> simp_all [port]

omit [Nonempty M] in
private theorem decode_delivery {a : Label} {src dst : Node} {m : M}
    (decoded : port (src,dst) a = some (.receive, m)) :
    a = .receive src dst m := by
  cases a <;> simp_all [port]

/-- Receipt has a unique earlier same-rank submission addressed to this receiver. -/
theorem receipt_has_submission (r : Path (NetworkState State M) Label)
    (run : r.IsExecution (network P)) {i : Nat} {src dst : Node} {m : M} {s}
    (event : r.events.get? i = some (.receive src dst m, s)) :
    ∃! j, j < i ∧ (∃ targets t, r.events.get? j = some (.send src targets m, t) ∧ dst ∈ targets) ∧
      submitRank r src dst j = deliveryRank r src dst i := by
  have exec := family_execution_projection (compatible P) r run (.inr (src,dst))
  obtain ⟨j, before, a, t, hit, decoded, rank⟩ :=
    LabeledFIFO.projected_receive_cause exec event (input_port src dst m)
  obtain ⟨targets, rfl, member⟩ := decode_submit decoded
  refine ⟨j, ⟨before, ⟨targets, t, hit, member⟩, rank⟩, ?_⟩
  rintro k ⟨_, ⟨other, u, otherHit, otherMember⟩, otherRank⟩
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · have strict := LabeledFIFO.projected_send_rank_strict exec lt otherHit
      (show port (src,dst) (.send src other m : Label) = some (.send, m) by simp [port, otherMember])
    change submitRank r src dst k < submitRank r src dst j at strict
    change submitRank r src dst j = deliveryRank r src dst i at rank
    omega
  · exact eq
  · have strict := LabeledFIFO.projected_send_rank_strict exec gt hit decoded
    change submitRank r src dst j < submitRank r src dst k at strict
    change submitRank r src dst j = deliveryRank r src dst i at rank
    omega

/-- The observed receive order agrees with the submission order for two
occurrences with the same source and destination. -/
theorem per_pair_fifo (r : Path (NetworkState State M) Label)
    (run : r.IsExecution (network P)) {i₁ i₂ j₁ j₂ : Nat} {src dst : Node}
    {a₁ b₂} {targets : Finset Node} {m₁ m₂ : M}
    (before : i₁ < i₂) (send₁ : r.events.get? i₁ = some (.send src targets m₁, a₁))
    (member : dst ∈ targets)
    (recv₂ : r.events.get? j₂ = some (.receive src dst m₂, b₂))
    (rank₁ : submitRank r src dst i₁ = deliveryRank r src dst j₁)
    (rank₂ : submitRank r src dst i₂ = deliveryRank r src dst j₂) :
    j₁ < j₂ := by
  have exec := family_execution_projection (compatible P) r run (.inr (src,dst))
  have strict := LabeledFIFO.projected_send_rank_strict exec before send₁
    (show port (src,dst) (.send src targets m₁ : Label) = some (.send, m₁) by simp [port, member])
  change submitRank r src dst i₁ < submitRank r src dst i₂ at strict
  rcases Nat.lt_trichotomy j₁ j₂ with lt | eq | gt
  · exact lt
  · subst j₂
    omega
  · have wrong := LabeledFIFO.projected_receive_rank_strict exec gt recv₂ (input_port src dst m₂)
    change deliveryRank r src dst j₂ < deliveryRank r src dst j₁ at wrong
    omega

variable [Countable Node]
variable (processTasks : ∀ i, TaskPartition (P.process i))

/-- Independent tasks for every sender–receiver FIFO and the endpoint tasks. -/
def localTasks (c : Component Node) : TaskPartition (family P c) :=
  match c with
  | .inl i => processTasks i
  | .inr (src,dst) => LabeledFIFO.deliveryTask (port (src,dst)) (.receive src dst) (input_port src dst)

abbrev tasks : TaskPartition (network P) :=
  familyTaskPartition (compatible P) (localTasks P processTasks)

/-- Every addressed node has exactly one matching receive occurrence in a fair
execution. Fairness is per sender–receiver delivery task. -/
theorem multicast_delivered (r : Path (NetworkState State M) Label)
    (run : r.IsFairExecution (tasks P processTasks)) {i : Nat} {src dst : Node}
    {targets : Finset Node} {m : M} {s}
    (event : r.events.get? i = some (.send src targets m, s)) (member : dst ∈ targets) :
    ∃! j, i < j ∧ (∃ t, r.events.get? j = some (.receive src dst m, t)) ∧
      deliveryRank r src dst j = submitRank r src dst i := by
  have fair := family_fair_execution_projection (compatible P) (localTasks P processTasks)
    r run (.inr (src,dst))
  have send : port (src,dst) (.send src targets m : Label) = some (.send, m) := by simp [port, member]
  obtain ⟨j, after, a, t, hit, decoded, rank⟩ :=
    LabeledFIFO.projected_send_delivery (receiveLabel := .receive src dst)
      (decodesReceive := input_port src dst) fair event send
  have eq := decode_delivery decoded
  subst a
  refine ⟨j, ⟨after, ⟨t, hit⟩, rank⟩, ?_⟩
  rintro k ⟨_, ⟨u, otherHit⟩, otherRank⟩
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · have strict := LabeledFIFO.projected_receive_rank_strict fair.1 lt otherHit (input_port src dst m)
    change deliveryRank r src dst k < deliveryRank r src dst j at strict
    change deliveryRank r src dst j = submitRank r src dst i at rank
    omega
  · exact eq
  · have strict := LabeledFIFO.projected_receive_rank_strict fair.1 gt hit decoded
    change deliveryRank r src dst j < deliveryRank r src dst k at strict
    change deliveryRank r src dst j = submitRank r src dst i at rank
    omega

/-- Broadcast is a multicast to the complete finite population, including the
sender. The guarantee is unconditional over the choice of recipient. -/
theorem broadcast_delivered [Fintype Node] (r : Path (NetworkState State M) Label)
    (run : r.IsFairExecution (tasks P processTasks)) {i : Nat} {src : Node} {m : M} {s}
    (event : r.events.get? i = some (broadcast src m, s)) (dst : Node) :
    ∃! j, i < j ∧ (∃ t, r.events.get? j = some (.receive src dst m, t)) ∧
      deliveryRank r src dst j = submitRank r src dst i :=
  multicast_delivered P processTasks r run event (Finset.mem_univ dst)

end Delivery

end DistributedAlgorithms.IOA.Multicast
