import DistributedAlgorithms.IOA.Simulation

/-! Two FIFO channels in series. Lynch, *Distributed Algorithms*, §8.5.5,
Example 8.5.6, pp. 225–227, using the channel of Example 8.1.1. -/

namespace DistributedAlgorithms.IOA.SerialFIFO

/-- Each action carries a port and a message. Only the port determines participation. -/
inductive Port where
  | send | pass | receive
  deriving DecidableEq

open Port

/-- The input appends a message and the output removes a matching head.
All other ports are absent. -/
def channel (M : Type) (i o : Port) (distinct : i ≠ o) : Automaton (List M) (Port × M) where
  role a := if a.1 = i then .input else if a.1 = o then .output else .absent
  initial q := q = []
  step q a t := if a.1 = i then t = q ++ [a.2] else a.1 = o ∧ q = a.2 :: t
  initialized := ⟨[], rfl⟩
  step_labeled := by
    rintro q ⟨p, m⟩ t st
    by_cases h : p = i
    · simp [h]
    · obtain ⟨rfl, _⟩ := show p = o ∧ q = m :: t by simpa [h] using st
      simp [Ne.symm distinct]
  input_enabled := by
    rintro q ⟨p, m⟩ h
    by_cases eq : p = i
    · exact ⟨q ++ [m], by simp [eq]⟩
    · simp only [ite_eq_right eq] at h
      split at h <;> contradiction

abbrev downstream (M : Type) := channel M pass receive (by decide)
abbrev upstream (M : Type) := channel M send pass (by decide)
abbrev single (M : Type) := channel M send receive (by decide)

/-- The only shared port is the output of B and the input of A. -/
theorem compatible (M : Type) : Compatible (downstream M) (upstream M) := by
  rintro ⟨p, m⟩
  cases p <;> exact of_decide_eq_true rfl

/-- A is the first state coordinate, although messages enter B first. -/
def series (M : Type) : Automaton (List M × List M) (Port × M) :=
  hide (product (downstream M) (upstream M) (compatible M)) (fun a => a.1 == pass)

/-- Messages already at A precede all messages waiting at B. -/
def Represents (s : List M × List M) (q : List M) : Prop := q = s.1 ++ s.2

/-- Match a send or receive with one step and a shared pass with zero steps. -/
theorem simulation (M : Type) : IsSimulation (series M) (single M) Represents where
  inputs := by rintro ⟨p, m⟩; cases p <;> exact of_decide_eq_true rfl
  outputs := by rintro ⟨p, m⟩; cases p <;> exact of_decide_eq_true rfl
  start := by
    intro s init
    change s.1 = [] ∧ s.2 = [] at init
    exact ⟨[], rfl, by simp [Represents, init.1, init.2]⟩
  step := by
    rintro s ⟨p, m⟩ t q _ st _ (rfl : q = s.1 ++ s.2)
    cases p with
    | send =>
      have stay : t.1 = s.1 := st.2.1
      have enqueue : t.2 = s.2 ++ [m] := st.2.2
      exact ⟨[(send, m)], (s.1 ++ s.2) ++ [m], .cons rfl (.nil _),
        by simp [Represents, stay, enqueue], rfl⟩
    | pass =>
      have enqueue : t.1 = s.1 ++ [m] := st.2.1
      have head : s.2 = m :: t.2 := st.2.2.2
      exact ⟨[], _, .nil _, by simp [Represents, head, enqueue], rfl⟩
    | receive =>
      have head : s.1 = m :: t.1 := st.2.1.2
      have stay : t.2 = s.2 := st.2.2
      refine ⟨[(receive, m)], t.1 ++ s.2, .cons ?_ (.nil _), by rw [Represents, stay], rfl⟩
      exact ⟨rfl, by rw [head]; rfl⟩

/-- Every initialized observable word of the series, finite or infinite, is a
trace of the single channel (Theorem 8.12 applied to Example 8.5.6). -/
theorem trace_inclusion {w : Word (Port × M)} (hw : IsTrace (series M) w) :
    IsTrace (single M) w :=
  (simulation M).trace_inclusion hw

/-- Two sends, two passes, then two receives, with both queue contents at each boundary. -/
def twoMessagePath (x y : M) : Path (List M × List M) (Port × M) :=
  Path.ofList ([], [])
    [((send, x), ([], [x])), ((send, y), ([], [x, y])),
     ((pass, x), ([x], [y])), ((pass, y), ([x, y], [])),
     ((receive, x), ([y], [])), ((receive, y), ([], []))]

/-- The displayed path is initialized and every event is a step of the hidden product. -/
theorem twoMessage_execution (x y : M) : (twoMessagePath x y).IsExecution (series M) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | _ | _ | _ | n
  all_goals cases hit
  all_goals exact ⟨of_decide_eq_true rfl, by repeat constructor, by repeat constructor⟩

/-- After the first pass, the second message is still upstream and cannot be received. -/
theorem twoMessage_refusal {x y : M} (different : x ≠ y) (t : List M × List M) :
    ¬ (series M).step ([x], [y]) (receive, y) t := by
  intro st
  have head : [x] = y :: t.1 := st.2.1.2
  exact different (List.cons.inj head).1

/-- Hiding both passes leaves the two sends and their receives in FIFO order. -/
theorem twoMessage_observable (x y : M) :
    (twoMessagePath x y).observable (series M) =
      Word.ofList [(send, x), (send, y), (receive, x), (receive, y)] := by
  rw [Path.observable_of_finite (twoMessagePath x y) (series M) rfl]
  rfl

end DistributedAlgorithms.IOA.SerialFIFO
