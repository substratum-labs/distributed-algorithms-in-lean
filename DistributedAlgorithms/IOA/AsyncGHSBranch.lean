import DistributedAlgorithms.IOA.AsyncGHSNetwork

namespace DistributedAlgorithms.GHS.Protocol

variable {Node Port : Type} [DecidableEq Port]

omit [DecidableEq Port] in
theorem least_spec (weight : Port → Nat) {ports : List Port} {p : Port}
    (picked : least weight ports = some p) :
    p ∈ ports ∧ ∀ e ∈ ports, weight p ≤ weight e := by
  induction ports generalizing p with
  | nil => simp [least] at picked
  | cons e tail ih =>
    cases other : least weight tail with
    | none =>
      have empty : tail = [] := by
        cases tail with
        | nil => rfl
        | cons d rest =>
          simp only [least] at other
          split at other <;> contradiction
      simp_all [least]
    | some q =>
      have below := ih other
      simp only [least, other, Option.some.injEq] at picked
      split at picked
      · subst p
        exact ⟨by simp, by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | mem
          · exact le_rfl
          · exact (by assumption : weight e ≤ weight q).trans (below.2 d mem)⟩
      · subst p
        exact ⟨List.mem_cons_of_mem _ below.1, by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | mem
          · exact Nat.le_of_not_ge (by assumption)
          · exact below.2 d mem⟩

def KeepsBranches (s t : State Port) : Prop :=
  ∀ p, s.status p = .branch → t.status p = .branch

omit [DecidableEq Port] in
theorem KeepsBranches.trans {s t u : State Port} (left : KeepsBranches s t)
    (right : KeepsBranches t u) : KeepsBranches s u :=
  fun p h => right p (left p h)

/-- Local port marks move from Basic to Rejected or Branch, or from
Rejected to Branch. Neither a return to Basic nor removal of Branch occurs. -/
structure PortMarksAdvance (old new : Port → Status) : Prop where
  branch : ∀ p, old p = .branch → new p = .branch
  nonbasic : ∀ p, old p ≠ .basic → new p ≠ .basic

abbrev KeepsPortMarks (s t : State Port) : Prop :=
  PortMarksAdvance s.status t.status

omit [DecidableEq Port] in
theorem PortMarksAdvance.trans {s t u : Port → Status} (left : PortMarksAdvance s t)
    (right : PortMarksAdvance t u) : PortMarksAdvance s u :=
  ⟨fun p h => right.branch p (left.branch p h), fun p h => right.nonbasic p (left.nonbasic p h)⟩

private theorem select_keeps_marks (s : State Port) (e : Port) :
    KeepsPortMarks s (select s e) := by
  constructor
  · intro p old
    by_cases same : p = e <;> simp [select, same, old]
  · intro p old
    by_cases same : p = e <;> simp [select, same, old]

private theorem reject_basic_keeps_marks (s : State Port) (e : Port) :
    KeepsPortMarks s (rejectBasic s e) := by
  constructor
  · intro p old
    by_cases same : p = e
    · subst p
      simp [rejectBasic, old]
    · unfold rejectBasic
      split <;> simp [same, old]
  · intro p old
    unfold rejectBasic
    split
    · by_cases same : p = e <;> simp [same, old]
    · exact old

private theorem wake_keeps_marks (ports : List Port) (weight : Port → Nat) (s : State Port) :
    KeepsPortMarks s (wake ports weight s) := by
  unfold wake
  split
  · split
    · exact ⟨fun _ h => h, fun _ h => h⟩
    · exact select_keeps_marks _ _
  · exact ⟨fun _ h => h, fun _ h => h⟩

omit [DecidableEq Port] in
private theorem relay_keeps (s : State Port) : KeepsPortMarks s (relayReport s) := by
  unfold relayReport
  split
  · split <;> exact ⟨fun _ h => h, fun _ h => h⟩
  · exact ⟨fun _ h => h, fun _ h => h⟩

omit [DecidableEq Port] in
private theorem probe_keeps (ports : List Port) (weight : Port → Nat) (s : State Port) :
    KeepsPortMarks s (probe ports weight s) := by
  unfold probe
  split
  · exact relay_keeps {s with testing := none}
  · exact ⟨fun _ h => h, fun _ h => h⟩

omit [DecidableEq Port] in
private theorem best_keeps (s : State Port) (p : Port) (w : Option Nat) :
    KeepsPortMarks s (updateBest s p w) := by
  unfold updateBest
  split <;> exact ⟨fun _ h => h, fun _ h => h⟩

private theorem follow_keeps (s : State Port) : KeepsPortMarks s (followBest s) := by
  unfold followBest
  split
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · split
    · exact ⟨fun _ h => h, fun _ h => h⟩
    · exact select_keeps_marks _ _

private theorem connect_keeps (ports : List Port) (weight : Port → Nat) (s : State Port)
    (p : Port) (l : Nat) : KeepsPortMarks s (receiveConnect ports weight s p l) := by
  refine (wake_keeps_marks ports weight s).trans ?_
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact select_keeps_marks _ _
    · split <;> exact select_keeps_marks _ _
  · split <;> exact ⟨fun _ h => h, fun _ h => h⟩

private theorem initiate_keeps (ports : List Port) (weight : Port → Nat) (s : State Port)
    (p : Port) (l f : Nat) (m : Mode) : KeepsPortMarks s (receiveInitiate ports weight s p l f m) := by
  unfold receiveInitiate
  dsimp only
  split
  · constructor
    · intro q marked
      exact (probe_keeps ports weight _).branch q marked
    · intro q marked
      exact (probe_keeps ports weight _).nonbasic q marked
  · exact ⟨fun _ h => h, fun _ h => h⟩

private theorem test_keeps (ports : List Port) (weight : Port → Nat) (s : State Port)
    (p : Port) (l : Nat) (f : Option Nat) : KeepsPortMarks s (receiveTest ports weight s p l f) := by
  refine (wake_keeps_marks ports weight s).trans ?_
  unfold receiveTest
  dsimp only
  split
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · split
    · exact ⟨fun _ h => h, fun _ h => h⟩
    · refine (reject_basic_keeps_marks _ p).trans ?_
      split
      · exact probe_keeps _ _ _
      · exact ⟨fun _ h => h, fun _ h => h⟩

private theorem report_keeps (s : State Port) (p : Port) (w : Option Nat) :
    KeepsPortMarks s (receiveReport s p w) := by
  unfold receiveReport
  split
  · exact (best_keeps {s with reportsDue := s.reportsDue - 1} p w).trans (relay_keeps _)
  · split
    · exact ⟨fun _ h => h, fun _ h => h⟩
    · split
      · exact follow_keeps _
      · split <;> exact ⟨fun _ h => h, fun _ h => h⟩

theorem dispatch_keeps_marks (ports : List Port) (weight : Port → Nat) (s : State Port)
    (p : Port) (packet : Packet) : KeepsPortMarks s (dispatch ports weight s p packet) := by
  cases packet
  · exact connect_keeps _ _ _ _ _
  · exact initiate_keeps _ _ _ _ _ _ _
  · exact test_keeps _ _ _ _ _ _
  · exact (best_keeps {s with testing := none} p (some (weight p))).trans (relay_keeps _)
  · exact (reject_basic_keeps_marks _ _).trans (probe_keeps _ _ _)
  · exact report_keeps _ _ _
  · exact follow_keeps _

theorem handle_keeps_marks (ports : List Port) (weight : Port → Nat) (s : State Port) :
    KeepsPortMarks s (handle ports weight s) := by
  cases head : s.inbox with
  | nil =>
    simp only [handle, head]
    exact ⟨fun _ h => h, fun _ h => h⟩
  | cons packet rest =>
    obtain ⟨p,m⟩ := packet
    simp only [handle, head]
    exact dispatch_keeps_marks ports weight {s with inbox := rest} p m

variable {G : Links Node Port}

theorem local_step_keeps_marks {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) : KeepsPortMarks s t := by
  cases a with
  | invoke j x =>
    cases x
    obtain ⟨_, rfl⟩ := step
    unfold wakeInput
    split
    · exact ⟨fun _ h => h, fun _ h => h⟩
    · exact wake_keeps_marks _ _ _
  | respond _ x => exact x.elim
  | stop | receive =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨fun _ h => h, fun _ h => h⟩
  | internal j x =>
    cases x
    obtain ⟨_, _, _, _, _, rfl⟩ := step
    exact handle_keeps_marks _ _ _
  | send =>
    obtain ⟨_, _, _, _, rfl⟩ := step
    exact ⟨fun _ h => h, fun _ h => h⟩

theorem select_keeps (s : State Port) (e : Port) : KeepsBranches s (select s e) :=
  (select_keeps_marks s e).branch

theorem rejectBasic_keeps (s : State Port) (e : Port) : KeepsBranches s (rejectBasic s e) :=
  (reject_basic_keeps_marks s e).branch

theorem wake_keeps (ports : List Port) (weight : Port → Nat) (s : State Port) :
    KeepsBranches s (wake ports weight s) :=
  (wake_keeps_marks ports weight s).branch

theorem dispatch_keeps (ports : List Port) (weight : Port → Nat) (s : State Port)
    (p : Port) (packet : Packet) : KeepsBranches s (dispatch ports weight s p packet) :=
  (dispatch_keeps_marks ports weight s p packet).branch

theorem handle_keeps (ports : List Port) (weight : Port → Nat) (s : State Port) :
    KeepsBranches s (handle ports weight s) :=
  (handle_keeps_marks ports weight s).branch

theorem local_step_keeps {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) : KeepsBranches s t :=
  (local_step_keeps_marks step).branch


end DistributedAlgorithms.GHS.Protocol

