import DistributedAlgorithms.Synchronous

namespace DistributedAlgorithms.FloodMax

/-- Local election output of a node. -/
inductive Status where
  | unknown
  | leader
  | nonleader
  deriving DecidableEq, Repr

/-- Local state of a node running FloodMax or OptFloodMax. -/
structure State where
  uid : Nat
  estimate : Nat
  fresh : Bool
  rounds : Nat
  status : Status
  deriving DecidableEq, Repr

/-- Maximum payload delivered in an inbox, with missing payloads defaulting to `0`. -/
def inboxMax {n : Nat} (inbox : Fin n → Option Nat) : Nat :=
  (List.finRange n).foldr (fun u acc => max ((inbox u).getD 0) acc) 0

private theorem foldr_max_le {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) :
    xs.foldr (fun x acc => max (f x) acc) 0 ≤ M := by
  induction xs with
  | nil => exact Nat.zero_le M
  | cons a tl ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr
      ⟨h a (List.mem_cons.mpr (Or.inl rfl)),
       ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))⟩

private theorem le_foldr_max {α : Type} (xs : List α) (f : α → Nat) {a : α}
    (ha : a ∈ xs) :
    f a ≤ xs.foldr (fun x acc => max (f x) acc) 0 := by
  induction xs with
  | nil => cases ha
  | cons b tl ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp ha with
    | inl h =>
      subst h
      exact Nat.le_max_left _ _
    | inr h =>
      exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem inboxMax_le {n : Nat} (inbox : Fin n → Option Nat) (M : Nat)
    (h : ∀ u : Fin n, (inbox u).getD 0 ≤ M) :
    inboxMax inbox ≤ M :=
  foldr_max_le (List.finRange n) (fun u => (inbox u).getD 0) M (fun u _ => h u)

theorem le_inboxMax {n : Nat} (inbox : Fin n → Option Nat) (u : Fin n) :
    (inbox u).getD 0 ≤ inboxMax inbox :=
  le_foldr_max (List.finRange n) (fun x => (inbox x).getD 0) (List.mem_finRange u)

theorem le_inboxMax_of_eq_some {n : Nat} (inbox : Fin n → Option Nat) {u : Fin n} {m : Nat}
    (h : inbox u = some m) :
    m ≤ inboxMax inbox := by
  have hle := le_inboxMax inbox u
  rw [h] at hle
  exact hle

theorem inboxMax_eq_zero {n : Nat} (inbox : Fin n → Option Nat)
    (h : ∀ u : Fin n, inbox u = none) :
    inboxMax inbox = 0 := by
  apply Nat.le_antisymm _ (Nat.zero_le _)
  apply inboxMax_le
  intro u
  rw [h u]
  exact Nat.le_refl 0

/-- Shared synchronous protocol for FloodMax (`optimized = false`) and
OptFloodMax (`optimized = true`). At `deadline = 0`, nodes initialize directly to
`Status.leader` as the boundary singleton extension. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (deadline : Nat)
    (optimized : Bool) : Synchronous.Protocol n Nat State Nat where
  edge := edge
  init := fun _ u =>
    { uid := u
      estimate := u
      fresh := true
      rounds := 0
      status := if deadline = 0 then Status.leader else Status.unknown }
  send := fun _ s _ =>
    if s.rounds < deadline then
      if !optimized || s.fresh then some s.estimate else none
    else
      none
  update := fun _ s inbox =>
    let nextEst := max s.estimate (inboxMax inbox)
    let nextRounds := s.rounds + 1
    let nextStatus :=
      if nextRounds < deadline then
        Status.unknown
      else if nextRounds = deadline then
        if nextEst = s.uid then Status.leader else Status.nonleader
      else
        s.status
    { uid := s.uid
      estimate := nextEst
      fresh := if s.estimate < nextEst then true else false
      rounds := nextRounds
      status := nextStatus }

private theorem run_succ_apply {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (t : Nat) (v : Fin n) :
    Synchronous.run (protocol edge deadline optimized) input (t + 1) v =
      Synchronous.step (protocol edge deadline optimized)
        (Synchronous.run (protocol edge deadline optimized) input t) v := rfl

private theorem step_uid {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) (v : Fin n) :
    (Synchronous.step (protocol edge deadline optimized) s v).uid = (s v).uid := rfl

private theorem step_rounds {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) (v : Fin n) :
    (Synchronous.step (protocol edge deadline optimized) s v).rounds = (s v).rounds + 1 := rfl

private theorem step_estimate {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) (v : Fin n) :
    (Synchronous.step (protocol edge deadline optimized) s v).estimate =
      max (s v).estimate
        (inboxMax (fun u => Synchronous.delivery (protocol edge deadline optimized) s u v)) := rfl

private theorem step_fresh {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) (v : Fin n) :
    (Synchronous.step (protocol edge deadline optimized) s v).fresh =
      if (s v).estimate < (Synchronous.step (protocol edge deadline optimized) s v).estimate then
        true
      else
        false := rfl

private theorem step_status {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) (v : Fin n) :
    (Synchronous.step (protocol edge deadline optimized) s v).status =
      if (s v).rounds + 1 < deadline then
        Status.unknown
      else if (s v).rounds + 1 = deadline then
        if (Synchronous.step (protocol edge deadline optimized) s v).estimate = (s v).uid then
          Status.leader
        else
          Status.nonleader
      else
        (s v).status := rfl

/-- Every node's local round counter equals the global synchronous round `t`. -/
theorem rounds_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input t v).rounds = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ_apply, step_rounds, ih]

/-- Every node preserves its own initial UID permanently. -/
theorem uid_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input t v).uid = input v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ_apply, step_uid, ih]

/-- Before `deadline`, every node's decision status remains `Status.unknown`. -/
theorem status_unknown_before_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : t < deadline) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input t v).status = Status.unknown := by
  cases t with
  | zero =>
    have hne : deadline ≠ 0 := by omega
    change (if deadline = 0 then Status.leader else Status.unknown) = Status.unknown
    rw [ite_eq_right hne]
  | succ t =>
    rw [run_succ_apply, step_status, rounds_eq]
    rw [ite_eq_left ht]

/-- At and after `deadline`, every node's send function produces `none`. -/
theorem send_none_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : deadline ≤ t) (u v : Fin n) :
    (protocol edge deadline optimized).send u
      (Synchronous.run (protocol edge deadline optimized) input t u) v = none := by
  have hnot : ¬ (Synchronous.run (protocol edge deadline optimized) input t u).rounds < deadline := by
    rw [rounds_eq]
    omega
  change (if (Synchronous.run (protocol edge deadline optimized) input t u).rounds < deadline then
    if !optimized || (Synchronous.run (protocol edge deadline optimized) input t u).fresh then
      some (Synchronous.run (protocol edge deadline optimized) input t u).estimate
    else none
  else none) = none
  rw [ite_eq_right hnot]

/-- At and after `deadline`, no messages are delivered on any pair of nodes. -/
theorem delivery_none_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : deadline ≤ t) (u v : Fin n) :
    Synchronous.delivery (protocol edge deadline optimized)
      (Synchronous.run (protocol edge deadline optimized) input t) u v = none := by
  unfold Synchronous.delivery
  rw [send_none_after_deadline edge deadline optimized input ht u v]
  split <;> rfl

/-- Once `deadline` has been reached, one additional round leaves every node's status unchanged. -/
theorem status_succ_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : deadline ≤ t) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input (t + 1) v).status =
      (Synchronous.run (protocol edge deadline optimized) input t v).status := by
  rw [run_succ_apply, step_status, rounds_eq]
  have h1 : ¬ t + 1 < deadline := by omega
  have h2 : t + 1 ≠ deadline := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-- At and after `deadline`, every node's decision status equals its status at `deadline`. -/
theorem status_unchanged_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : deadline ≤ t) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input t v).status =
      (Synchronous.run (protocol edge deadline optimized) input deadline v).status := by
  induction t with
  | zero =>
    have hd : deadline = 0 := by omega
    rw [hd]
  | succ t ih =>
    by_cases h : deadline ≤ t
    · rw [status_succ_after_deadline edge deadline optimized input h v, ih h]
    · have hd : t + 1 = deadline := by omega
      rw [hd]

/-- Once `deadline` has been reached, no messages arrive so estimates also remain unchanged. -/
theorem estimate_succ_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : deadline ≤ t) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input (t + 1) v).estimate =
      (Synchronous.run (protocol edge deadline optimized) input t v).estimate := by
  rw [run_succ_apply, step_estimate]
  rw [inboxMax_eq_zero _ (fun u => delivery_none_after_deadline edge deadline optimized input ht u v)]
  exact Nat.le_antisymm
    (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)
    (Nat.le_max_left _ _)

/-- At and after `deadline`, every node's estimate equals its estimate at `deadline`. -/
theorem estimate_unchanged_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : deadline ≤ t) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input t v).estimate =
      (Synchronous.run (protocol edge deadline optimized) input deadline v).estimate := by
  induction t with
  | zero =>
    have hd : deadline = 0 := by omega
    rw [hd]
  | succ t ih =>
    by_cases h : deadline ≤ t
    · rw [estimate_succ_after_deadline edge deadline optimized input h v, ih h]
    · have hd : t + 1 = deadline := by omega
      rw [hd]

private theorem delivery_getD_le {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) (M : Nat)
    (hs : ∀ u : Fin n, (s u).estimate ≤ M) (u v : Fin n) :
    (Synchronous.delivery (protocol edge deadline optimized) s u v).getD 0 ≤ M := by
  unfold Synchronous.delivery
  split
  · change ((if (s u).rounds < deadline then
      if !optimized || (s u).fresh then some (s u).estimate else none
    else none).getD 0) ≤ M
    split
    · split
      · exact hs u
      · exact Nat.zero_le M
    · exact Nat.zero_le M
  · exact Nat.zero_le M

/-- If every initial UID is at most `M`, then every node's estimate remains at most `M`
throughout the entire execution. -/
theorem estimate_le_bound {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (M : Nat)
    (hM : ∀ u : Fin n, input u ≤ M) (t : Nat) :
    ∀ v : Fin n, (Synchronous.run (protocol edge deadline optimized) input t v).estimate ≤ M := by
  induction t with
  | zero =>
    intro v
    exact hM v
  | succ t ih =>
    intro v
    rw [run_succ_apply, step_estimate]
    exact Nat.max_le.mpr
      ⟨ih v, inboxMax_le _ M (fun u => delivery_getD_le edge deadline optimized _ M ih u v)⟩

/-- A node's estimate is nondecreasing from round `t` to round `t + 1`. -/
theorem estimate_mono_succ {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input t v).estimate ≤
      (Synchronous.run (protocol edge deadline optimized) input (t + 1) v).estimate := by
  rw [run_succ_apply, step_estimate]
  exact Nat.le_max_left _ _

/-- A node's estimate is monotone across arbitrary round indices `t₁ ≤ t₂`. -/
theorem estimate_mono {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input t₁ v).estimate ≤
      (Synchronous.run (protocol edge deadline optimized) input t₂ v).estimate := by
  induction t₂ with
  | zero =>
    have h : t₁ = 0 := by omega
    subst h
    exact Nat.le_refl _
  | succ t₂ ih =>
    by_cases h : t₁ ≤ t₂
    · exact Nat.le_trans (ih h) (estimate_mono_succ edge deadline optimized input t₂ v)
    · have heq : t₁ = t₂ + 1 := by omega
      subst heq
      exact Nat.le_refl _

theorem fresh_zero {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input 0 v).fresh = true := rfl

/-- If a node is not fresh after step `t → t + 1`, its estimate did not change in that step. -/
theorem estimate_eq_of_fresh_false {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (t : Nat) (v : Fin n)
    (hfresh : (Synchronous.run (protocol edge deadline optimized) input (t + 1) v).fresh = false) :
    (Synchronous.run (protocol edge deadline optimized) input (t + 1) v).estimate =
      (Synchronous.run (protocol edge deadline optimized) input t v).estimate := by
  have hmono := estimate_mono_succ edge deadline optimized input t v
  rw [run_succ_apply, step_fresh] at hfresh
  split at hfresh
  · cases hfresh
  · rename_i hnot
    rw [← run_succ_apply] at hnot
    omega

/-- Before `deadline`, an active sender delivers its current estimate along any outgoing edge. -/
theorem delivery_eq_some_of_active {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : t < deadline) {u v : Fin n} (he : edge u v = true)
    (hact : (!optimized || (Synchronous.run (protocol edge deadline optimized) input t u).fresh) = true) :
    Synchronous.delivery (protocol edge deadline optimized)
      (Synchronous.run (protocol edge deadline optimized) input t) u v =
      some (Synchronous.run (protocol edge deadline optimized) input t u).estimate := by
  unfold Synchronous.delivery
  have hr : (Synchronous.run (protocol edge deadline optimized) input t u).rounds < deadline := by
    rw [rounds_eq]
    exact ht
  change (if edge u v = true then
    if (Synchronous.run (protocol edge deadline optimized) input t u).rounds < deadline then
      if (!optimized || (Synchronous.run (protocol edge deadline optimized) input t u).fresh) = true then
        some (Synchronous.run (protocol edge deadline optimized) input t u).estimate
      else none
    else none
  else none) = some (Synchronous.run (protocol edge deadline optimized) input t u).estimate
  rw [ite_eq_left he, ite_eq_left hr, ite_eq_left hact]

private theorem estimate_le_succ_of_active {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : t < deadline) {u v : Fin n} (he : edge u v = true)
    (hact : (!optimized || (Synchronous.run (protocol edge deadline optimized) input t u).fresh) = true) :
    (Synchronous.run (protocol edge deadline optimized) input t u).estimate ≤
      (Synchronous.run (protocol edge deadline optimized) input (t + 1) v).estimate := by
  rw [run_succ_apply, step_estimate]
  have hdel := delivery_eq_some_of_active edge deadline optimized input ht he hact
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  exact le_inboxMax_of_eq_some (u := u)
    (fun sender => Synchronous.delivery (protocol edge deadline optimized)
      (Synchronous.run (protocol edge deadline optimized) input t) sender v) hdel

/-- Single-edge propagation in both FloodMax and OptFloodMax: for any directed edge `u → v`
and any round `t < deadline`, `u`'s estimate at round `t` is at most `v`'s estimate at
round `t + 1`. -/
theorem edge_propagate {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat)
    {u v : Fin n} (he : edge u v = true) :
    ∀ t, t < deadline →
      (Synchronous.run (protocol edge deadline optimized) input t u).estimate ≤
        (Synchronous.run (protocol edge deadline optimized) input (t + 1) v).estimate := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hact :
        (!optimized || (Synchronous.run (protocol edge deadline optimized) input 0 u).fresh) = true := by
      rw [fresh_zero]
      cases optimized <;> rfl
    exact estimate_le_succ_of_active edge deadline optimized input ht he hact
  | succ t ih =>
    intro ht
    cases hact : (!optimized || (Synchronous.run (protocol edge deadline optimized) input (t + 1) u).fresh)
    · have hfresh : (Synchronous.run (protocol edge deadline optimized) input (t + 1) u).fresh = false := by
        cases hf : (Synchronous.run (protocol edge deadline optimized) input (t + 1) u).fresh
        · rfl
        · rw [hf] at hact
          cases optimized <;> cases hact
      have heq := estimate_eq_of_fresh_false edge deadline optimized input t u hfresh
      rw [heq]
      exact Nat.le_trans (ih (by omega))
        (estimate_mono_succ edge deadline optimized input (t + 1) v)
    · exact estimate_le_succ_of_active edge deadline optimized input ht he hact

/-- Walk propagation: if `v` is reachable from `winner` by a directed walk of at most
`t ≤ deadline` hops, then by round `t` node `v`'s estimate is at least `input winner`. -/
theorem walk_propagate {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat)
    (winner : Fin n) {t : Nat} {v : Fin n}
    (hw : Synchronous.Walk edge (fun x => x == winner) t v)
    (ht : t ≤ deadline) :
    input winner ≤
      (Synchronous.run (protocol edge deadline optimized) input t v).estimate := by
  revert ht
  induction hw with
  | seed v hseed =>
    intro _
    have hvw : v = winner := beq_iff_eq.mp hseed
    subst hvw
    exact Nat.le_refl _
  | @wait t v _ ih =>
    intro ht
    exact Nat.le_trans (ih (by omega))
      (estimate_mono_succ edge deadline optimized input t v)
  | @hop t u v _ he ih =>
    intro ht
    exact Nat.le_trans (ih (by omega))
      (edge_propagate edge deadline optimized input he t (by omega))

/-- For a positive deadline, a node's decision at `deadline` compares its estimate at
`deadline` against its own initial UID. -/
theorem status_at_pos_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat)
    (hpos : 0 < deadline) (v : Fin n) :
    (Synchronous.run (protocol edge deadline optimized) input deadline v).status =
      if (Synchronous.run (protocol edge deadline optimized) input deadline v).estimate = input v then
        Status.leader
      else
        Status.nonleader := by
  cases deadline with
  | zero => cases hpos
  | succ d =>
    rw [run_succ_apply, step_status, rounds_eq, uid_eq]
    have hnot : ¬ d + 1 < d + 1 := by omega
    rw [ite_eq_right hnot, ite_eq_left rfl]

/-- End-to-end correctness for a designated maximum-UID node `winner`:
if `winner` has the maximum UID, UIDs are pairwise distinct, and every vertex is reachable
from `winner` by a directed walk of at most `deadline` hops, then at all rounds
`t ≥ deadline`, `winner` outputs `Status.leader` and every other vertex outputs
`Status.nonleader`. -/
theorem election_correct_of_max {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (winner : Fin n)
    (hmax : ∀ u : Fin n, input u ≤ input winner)
    (hinj : Function.Injective input)
    (hreach : ∀ v : Fin n, Synchronous.Walk edge (fun x => x == winner) deadline v) :
    ∀ t, deadline ≤ t → ∀ v : Fin n,
      (Synchronous.run (protocol edge deadline optimized) input t v).status =
        if v = winner then Status.leader else Status.nonleader := by
  intro t ht v
  rw [status_unchanged_after_deadline edge deadline optimized input ht v]
  cases deadline with
  | zero =>
    have hw0 := hreach v
    cases hw0 with
    | seed _ hseed =>
      have hvw : v = winner := beq_iff_eq.mp hseed
      rw [ite_eq_left hvw]
      change (if (0 : Nat) = 0 then Status.leader else Status.unknown) = Status.leader
      rw [ite_eq_left rfl]
  | succ d =>
    rw [status_at_pos_deadline edge (d + 1) optimized input (Nat.zero_lt_succ d) v]
    have hge : input winner ≤
        (Synchronous.run (protocol edge (d + 1) optimized) input (d + 1) v).estimate :=
      walk_propagate edge (d + 1) optimized input winner (hreach v) (Nat.le_refl (d + 1))
    have hle :
        (Synchronous.run (protocol edge (d + 1) optimized) input (d + 1) v).estimate ≤
        input winner :=
      estimate_le_bound edge (d + 1) optimized input (input winner) hmax (d + 1) v
    have hest :
        (Synchronous.run (protocol edge (d + 1) optimized) input (d + 1) v).estimate =
        input winner :=
      Nat.le_antisymm hle hge
    rw [hest]
    by_cases hv : v = winner
    · subst hv
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : input winner ≠ input v := by
        intro h
        exact hv (hinj h).symm
      rw [ite_eq_right hne, ite_eq_right hv]

private theorem exists_max_fin_pos {n : Nat} (hn : 0 < n) (f : Fin n → Nat) :
    ∃ w : Fin n, ∀ u : Fin n, f u ≤ f w := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      intro u
      have hu : u = ⟨0, Nat.zero_lt_succ 0⟩ := by
        apply Fin.ext
        have := u.isLt
        omega
      subst hu
      exact Nat.le_refl _
    | succ m =>
      let lift : Fin (m + 1) → Fin (m + 2) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      rcases ih (Nat.zero_lt_succ m) (fun i => f (lift i)) with ⟨w, hw⟩
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      by_cases hcmp : f (lift w) ≤ f last
      · refine ⟨last, ?_⟩
        intro u
        by_cases hu : u.val < m + 1
        · have heq : u = lift ⟨u.val, hu⟩ := Fin.ext rfl
          rw [heq]
          exact Nat.le_trans (hw ⟨u.val, hu⟩) hcmp
        · have heq : u = last := by
            apply Fin.ext
            change u.val = m + 1
            have := u.isLt
            omega
          subst heq
          exact Nat.le_refl _
      · refine ⟨lift w, ?_⟩
        intro u
        by_cases hu : u.val < m + 1
        · have heq : u = lift ⟨u.val, hu⟩ := Fin.ext rfl
          rw [heq]
          exact hw ⟨u.val, hu⟩
        · have heq : u = last := by
            apply Fin.ext
            change u.val = m + 1
            have := u.isLt
            omega
          subst heq
          omega

/-- Every `Nat`-valued function on a nonempty finite vertex set `Fin n` attains a maximum. -/
theorem exists_max_fin {n : Nat} (hne : Nonempty (Fin n)) (f : Fin n → Nat) :
    ∃ w : Fin n, ∀ u : Fin n, f u ≤ f w := by
  rcases hne with ⟨v⟩
  exact exists_max_fin_pos (Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt) f

/-- Unique leader election for both FloodMax (`optimized = false`) and OptFloodMax
(`optimized = true`).

Mathematical hypotheses:
- `hne`: the network is nonempty (`Fin n` contains at least one vertex).
- `hdiam`: the directed graph has all-pairs directed diameter at most `deadline`, i.e., for
  every ordered pair `(u, v)`, there is a directed walk from `u` to `v` of at most `deadline`
  hops (at `deadline = 0`, this forces the network to be a singleton).
- `hinj`: initial node UIDs are globally unique (the assignment `input` is injective).

Conclusion:
There exists a unique elected `winner` holding the maximum UID, and at every round
`t ≥ deadline`, `winner` has `Status.leader` while every other node has `Status.nonleader`. -/
theorem election_correct {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat)
    (hne : Nonempty (Fin n))
    (hdiam : ∀ u v : Fin n, Synchronous.Walk edge (fun x => x == u) deadline v)
    (hinj : Function.Injective input) :
    ∃ winner : Fin n,
      (∀ u : Fin n, input u ≤ input winner) ∧
      ∀ t, deadline ≤ t → ∀ v : Fin n,
        (Synchronous.run (protocol edge deadline optimized) input t v).status =
          if v = winner then Status.leader else Status.nonleader := by
  rcases exists_max_fin hne input with ⟨winner, hmax⟩
  exact ⟨winner, hmax,
    election_correct_of_max edge deadline optimized input winner hmax hinj (hdiam winner)⟩

/-- All ordered node pairs, matching the exact pair list used in `Synchronous.roundMessages`. -/
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

/-- Number of directed edges `u → v` in the graph, defined over the same pair list as
`Synchronous.roundMessages` by filtering on `edge` alone. -/
def directedEdgeCount {n : Nat} (edge : Fin n → Fin n → Bool) : Nat :=
  Synchronous.occupied (allPairs n) (fun uv => edge uv.1 uv.2)

private theorem occupied_congr {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) :
    Synchronous.occupied xs f = Synchronous.occupied xs g := by
  unfold Synchronous.occupied
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : f a = g a := h a (List.mem_cons.mpr (Or.inl rfl))
    have htl : ∀ x ∈ tl, f x = g x := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    cases hga : g a
    · have hfa : f a = false := ha.trans hga
      simp [hfa, hga, ih htl]
    · have hfa : f a = true := ha.trans hga
      simp [hfa, hga, ih htl]

private theorem occupied_mono {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true) :
    Synchronous.occupied xs f ≤ Synchronous.occupied xs g := by
  unfold Synchronous.occupied
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    have htl : ∀ x ∈ tl, f x = true → g x = true :=
      fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    have hle := ih htl
    cases hfa : f a
    · cases hga : g a
      · simp [hfa, hga]; omega
      · simp [hfa, hga]; omega
    · have hga : g a = true := h a (List.mem_cons.mpr (Or.inl rfl)) hfa
      simp [hfa, hga]; omega

private theorem occupied_eq_zero {α : Type} (xs : List α) (f : α → Bool)
    (h : ∀ x ∈ xs, f x = false) :
    Synchronous.occupied xs f = 0 := by
  unfold Synchronous.occupied
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have hfa : f a = false := h a (List.mem_cons.mpr (Or.inl rfl))
    have htl : ∀ x ∈ tl, f x = false := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    simp [hfa, ih htl]

/-- Actual delivery occurs only across pairs where `edge u v = true`. -/
theorem delivery_isSome_imp_edge {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) (u v : Fin n)
    (h : (Synchronous.delivery (protocol edge deadline optimized) s u v).isSome = true) :
    edge u v = true := by
  unfold Synchronous.delivery at h
  split at h
  · assumption
  · cases h

/-- In any configuration, at most `directedEdgeCount edge` messages are delivered in one round. -/
theorem roundMessages_le_directedEdgeCount {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (s : Fin n → State) :
    Synchronous.roundMessages (protocol edge deadline optimized) s ≤ directedEdgeCount edge :=
  occupied_mono (allPairs n) _ _ (fun uv _ h =>
    delivery_isSome_imp_edge edge deadline optimized s uv.1 uv.2 h)

/-- At and after `deadline`, zero messages are delivered in each round. -/
theorem roundMessages_eq_zero_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) {t : Nat}
    (ht : deadline ≤ t) :
    Synchronous.roundMessages (protocol edge deadline optimized)
      (Synchronous.run (protocol edge deadline optimized) input t) = 0 := by
  apply occupied_eq_zero
  intro uv _
  exact congrArg Option.isSome
    (delivery_none_after_deadline edge deadline optimized input ht uv.1 uv.2)

/-- Before `deadline` in basic FloodMax, delivery occupancy on `(u, v)` agrees exactly
with `edge u v`. -/
theorem delivery_isSome_basic_before_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (input : Fin n → Nat) {t : Nat} (ht : t < deadline) (u v : Fin n) :
    (Synchronous.delivery (protocol edge deadline false)
      (Synchronous.run (protocol edge deadline false) input t) u v).isSome = edge u v := by
  cases he : edge u v
  · have hnone : Synchronous.delivery (protocol edge deadline false)
        (Synchronous.run (protocol edge deadline false) input t) u v = none := by
      unfold Synchronous.delivery
      change (if edge u v = true then _ else none) = none
      rw [he, ite_eq_right Bool.false_ne_true]
    exact congrArg Option.isSome hnone
  · exact congrArg Option.isSome
      (delivery_eq_some_of_active edge deadline false input ht he rfl)

/-- Before `deadline`, basic FloodMax delivers exactly `directedEdgeCount edge` messages
per round. -/
theorem roundMessages_basic_before_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (input : Fin n → Nat) {t : Nat} (ht : t < deadline) :
    Synchronous.roundMessages (protocol edge deadline false)
      (Synchronous.run (protocol edge deadline false) input t) = directedEdgeCount edge :=
  occupied_congr (allPairs n) _ _ (fun uv _ =>
    delivery_isSome_basic_before_deadline edge deadline input ht uv.1 uv.2)

/-- Exact prefix message traffic for basic FloodMax (`optimized = false`):
for every horizon `t` and every directed graph `edge` and initial assignment `input`,
exactly `min t deadline * directedEdgeCount edge` messages are actually delivered during
the first `t` rounds (one per directed edge before `deadline`, and none thereafter). -/
theorem basic_messages {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (input : Fin n → Nat) (t : Nat) :
    Synchronous.messages (protocol edge deadline false) input t =
      min t deadline * directedEdgeCount edge := by
  induction t with
  | zero =>
    simp only [Synchronous.messages, Nat.min_eq_left (Nat.zero_le deadline), Nat.zero_mul]
  | succ t ih =>
    change Synchronous.messages (protocol edge deadline false) input t +
        Synchronous.roundMessages (protocol edge deadline false)
          (Synchronous.run (protocol edge deadline false) input t) =
      min (t + 1) deadline * directedEdgeCount edge
    rw [ih]
    by_cases ht : t < deadline
    · rw [roundMessages_basic_before_deadline edge deadline input ht,
          Nat.min_eq_left (Nat.le_of_lt ht),
          Nat.min_eq_left ht,
          Nat.succ_mul]
    · have hge : deadline ≤ t := by omega
      rw [roundMessages_eq_zero_after_deadline edge deadline false input hge,
          Nat.min_eq_right hge,
          Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ t)),
          Nat.add_zero]

/-- Prefix message upper bound valid for both FloodMax and OptFloodMax across arbitrary
directed graphs, deadlines, and initial UID assignments. -/
theorem messages_le {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (optimized : Bool) (input : Fin n → Nat) (t : Nat) :
    Synchronous.messages (protocol edge deadline optimized) input t ≤
      min t deadline * directedEdgeCount edge := by
  induction t with
  | zero =>
    exact Nat.zero_le _
  | succ t ih =>
    change Synchronous.messages (protocol edge deadline optimized) input t +
        Synchronous.roundMessages (protocol edge deadline optimized)
          (Synchronous.run (protocol edge deadline optimized) input t) ≤
      min (t + 1) deadline * directedEdgeCount edge
    by_cases ht : t < deadline
    · rw [Nat.min_eq_left (Nat.le_of_lt ht)] at ih
      rw [Nat.min_eq_left ht, Nat.succ_mul]
      exact Nat.add_le_add ih
        (roundMessages_le_directedEdgeCount edge deadline optimized _)
    · have hge : deadline ≤ t := by omega
      rw [Nat.min_eq_right hge] at ih
      rw [roundMessages_eq_zero_after_deadline edge deadline optimized input hge,
          Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ t)),
          Nat.add_zero]
      exact ih

/-- Prefix message traffic upper bound for OptFloodMax (`optimized = true`):
for every horizon `t`, directed graph `edge`, and initial UID assignment `input`,
at most `min t deadline * directedEdgeCount edge` messages are actually delivered during
the first `t` rounds, with non-edges and rounds at or after `deadline` contributing zero
deliveries. -/
theorem optimized_messages_bound {n : Nat} (edge : Fin n → Fin n → Bool)
    (deadline : Nat) (input : Fin n → Nat) (t : Nat) :
    Synchronous.messages (protocol edge deadline true) input t ≤
      min t deadline * directedEdgeCount edge :=
  messages_le edge deadline true input t

end DistributedAlgorithms.FloodMax
