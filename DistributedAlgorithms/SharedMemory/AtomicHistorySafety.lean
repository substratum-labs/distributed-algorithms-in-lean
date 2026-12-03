import DistributedAlgorithms.SharedMemory.AtomicHistory

/-!
Prefix closure and the infinite-history construction for Lynch §13.1.1.
The finite argument preserves the sequential replay relation. For streams,
determinism lets the compactness argument carry only invocation indices and
cuts. The branch then determines every sequential output and state.
-/

namespace DistributedAlgorithms.SharedMemory.AtomicHistory

variable {Input Output State : Type}

private def liftTake {h : History Input Output} {n : Nat}
    (i : Fin (h.take n).length) : Fin h.length :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp [Nat.min_le_right])⟩

private theorem liftTake_mk {h : History Input Output} {n : Nat} (i : Fin h.length)
    (hi : i.val < (h.take n).length) : liftTake (⟨i.val, hi⟩ : Fin (h.take n).length) = i :=
  Fin.ext rfl

private theorem get_take_lift {h : History Input Output} {n : Nat}
    (i : Fin (h.take n).length) : (h.take n).get i = h.get (liftTake i) := by
  simp [List.get_eq_getElem, liftTake]

theorem wellFormed_take {h : History Input Output} (wf : WellFormed h) (n : Nat) :
    WellFormed (h.take n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hk ht
    simp only [get_take_lift] at hk ht
    exact Fin.ext (congrArg (fun x : Fin h.length => x.val) (wf.1 (liftTake i) (liftTake j) hk ht))
  · intro r hr
    simp only [get_take_lift] at hr
    obtain ⟨i, hi, hk, ht⟩ := wf.2.1 (liftTake r) hr
    have hir : i.val < r.val := hi
    refine ⟨⟨i.val, Nat.lt_trans hir r.isLt⟩, hir, ?_, ?_⟩
    · simpa only [get_take_lift, liftTake_mk] using hk
    · simpa only [get_take_lift, liftTake_mk] using ht
  · intro i j hj
    simp only [get_take_lift] at hj
    obtain ⟨r, hi, hr, ho⟩ := wf.2.2 (liftTake i) (liftTake j) hj
    have hrj : r.val < j.val := hr
    refine ⟨⟨r.val, Nat.lt_trans hrj j.isLt⟩, hi, hr, ?_⟩
    simpa only [ObservedResponse, get_take_lift, liftTake_mk] using ho

private def restrictChosen {h : History Input Output} (n : Nat) (a : Chosen h)
    (hi : a.invocation.val < (h.take n).length) : Chosen (h.take n) where
  key := a.key
  input := a.input
  output := a.output
  invocation := ⟨a.invocation.val, hi⟩
  response := a.response.bind fun r =>
    if hr : r.val < (h.take n).length then some ⟨r.val, hr⟩ else none

private theorem restrict_valid {h : History Input Output} {n : Nat} {a : Chosen h}
    (wf : WellFormed h) (valid : a.Valid) (hi) : (restrictChosen n a hi).Valid := by
  refine ⟨?_, ?_⟩
  · simpa only [restrictChosen, get_take_lift, liftTake_mk] using valid.1
  · have absent : (∀ r : Fin (h.take n).length, a.response ≠ some (liftTake r)) →
        ∀ r : Fin (h.take n).length, ¬ ObservedResponse (h.take n) a.key r := by
      intro hn r ho
      exact hn r ((chosen_response_iff wf valid _).mp
        (by simpa only [ObservedResponse, get_take_lift, liftTake_mk] using ho))
    have reply := valid.2
    cases he : a.response with
    | none =>
      simp only [restrictChosen, he, Option.bind_none]
      exact absent (by simp [he])
    | some r =>
      rw [he] at reply
      simp only [restrictChosen, he, Option.bind_some]
      by_cases inside : r.val < (h.take n).length
      · rw [dite_eq_left inside]
        exact ⟨reply.1, by simpa only [get_take_lift, liftTake_mk] using reply.2⟩
      · rw [dite_eq_right inside]
        apply absent
        intro s hs
        have eq := Option.some.inj (he.symm.trans hs)
        exact inside (by rw [eq]; exact s.isLt)

private def restrictPoints {h : History Input Output} (n : Nat) :
    List (Placed h) → List (Placed (h.take n))
  | [] => []
  | p :: ps =>
    if p.2 ≤ (h.take n).length then
      if hi : p.1.invocation.val < (h.take n).length then
        (restrictChosen n p.1 hi, p.2) :: restrictPoints n ps
      else []
    else []

private theorem restrict_mem {h : History Input Output} {n : Nat}
    {ps : List (Placed h)} {q : Placed (h.take n)} (hq : q ∈ restrictPoints n ps) :
    ∃ p ∈ ps, ∃ hi, q = (restrictChosen n p.1 hi, p.2) ∧ p.2 ≤ (h.take n).length := by
  induction ps with
  | nil => simp [restrictPoints] at hq
  | cons p ps ih =>
    simp only [restrictPoints] at hq
    split at hq <;> rename_i hc
    · split at hq <;> rename_i hi
      · rcases List.mem_cons.mp hq with eq | hq
        · exact ⟨p, by simp, hi, eq, hc⟩
        · obtain ⟨a, ha, hb⟩ := ih hq
          exact ⟨a, List.mem_cons_of_mem _ ha, hb⟩
      · simp at hq
    · simp at hq

private theorem mem_restrict {h : History Input Output} {n : Nat}
    {ps : List (Placed h)} {p : Placed h} (hp : p ∈ ps)
    (windows : ∀ a ∈ ps, InWindow a)
    (ordered : ps.Pairwise (fun a b => a.2 ≤ b.2))
    (hc : p.2 ≤ (h.take n).length) :
    ∃ hi, (restrictChosen n p.1 hi, p.2) ∈ restrictPoints n ps := by
  induction ps with
  | nil => simp at hp
  | cons a as ih =>
    have ac : a.2 ≤ (h.take n).length := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hc
      · exact Nat.le_trans ((List.pairwise_cons.mp ordered).1 p hp) hc
    have ai := Nat.lt_of_succ_le (Nat.le_trans (windows a (by simp)).1 ac)
    rw [restrictPoints, ite_eq_left ac, dite_eq_left ai]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ai, by simp⟩
    · obtain ⟨hi, hm⟩ := ih hp (fun b hb => windows b (List.mem_cons_of_mem _ hb))
        (List.pairwise_cons.mp ordered).2
      exact ⟨hi, List.mem_cons_of_mem _ hm⟩

private theorem restrict_replay {h : History Input Output} {n : Nat}
    {step : State → Input → Output → State → Prop} {initial : State}
    {ps : List (Placed h)} (hr : Replay step initial (ps.map Prod.fst)) :
    Replay step initial ((restrictPoints n ps).map Prod.fst) := by
  induction ps generalizing initial with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨next, hs, hr⟩ := hr
    simp only [restrictPoints]
    split
    · split
      · exact ⟨next, hs, ih hr⟩
      · trivial
    · trivial

private theorem restrict_pairwise {h : History Input Output} {n : Nat}
    {ps : List (Placed h)} {R : Placed (h.take n) → Placed (h.take n) → Prop}
    {S : Placed h → Placed h → Prop} (hp : ps.Pairwise S)
    (transfer : ∀ a b ha hb, S a b →
      R (restrictChosen n a.1 ha, a.2) (restrictChosen n b.1 hb, b.2)) :
    (restrictPoints n ps).Pairwise R := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    simp only [restrictPoints]
    split
    · split
      · rename_i hi
        obtain ⟨head, tail⟩ := List.pairwise_cons.mp hp
        refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
        intro q hq
        obtain ⟨a, ha, ai, rfl, _⟩ := restrict_mem hq
        exact transfer p a hi ai (head a ha)
      · exact List.Pairwise.nil
    · exact List.Pairwise.nil

private theorem restrict_interval {h : History Input Output}
    {step : State → Input → Output → State → Prop} {initial : State}
    {points : List (Placed h)} (witness : IntervalWitness step initial h points) (n : Nat) :
    IntervalWitness step initial (h.take n) (restrictPoints n points) := by
  obtain ⟨⟨wf, valid, distinct, covers⟩, replay, windows, ordered⟩ := witness
  refine ⟨⟨wellFormed_take wf n, ?_, ?_, ?_⟩,
    restrict_replay replay, ?_, restrict_pairwise ordered (fun _ _ _ _ h => h)⟩
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, hp, hi, rfl, _⟩ := restrict_mem hq
    exact restrict_valid wf (valid p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) hi
  · simp only [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map] at distinct ⊢
    exact restrict_pairwise distinct (by
      intro a b ha hb hne he
      exact hne (Fin.ext (congrArg (fun x : Fin (h.take n).length => x.val) he)))
  · intro r hr
    obtain ⟨a, ha, ar⟩ := List.mem_map.mp
      (covers (liftTake r) (by simpa only [get_take_lift, liftTake_mk] using hr))
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have upper := (windows p hp).2
    have hc : p.2 ≤ (h.take n).length := by
      rw [Chosen.upper, ar] at upper
      exact Nat.le_trans upper (Nat.le_of_lt r.isLt)
    obtain ⟨hi, hm⟩ := mem_restrict hp windows ordered hc
    apply List.mem_map.mpr
    refine ⟨restrictChosen n p.1 hi, List.mem_map.mpr ⟨_, hm, rfl⟩, ?_⟩
    simp only [restrictChosen, ar, Option.bind_some]
    rw [dite_eq_left (show (liftTake r).val < (h.take n).length from r.isLt)]
    rfl
  · intro q hq
    obtain ⟨p, hp, hi, rfl, hc⟩ := restrict_mem hq
    refine ⟨(windows p hp).1, ?_⟩
    have upper := (windows p hp).2
    cases he : p.1.response with
    | none => simpa [Chosen.upper, restrictChosen, he] using hc
    | some r =>
      by_cases hr : r.val < (h.take n).length
      · simpa only [Chosen.upper, restrictChosen, he, Option.bind_some, dite_eq_left hr] using upper
      · simpa only [Chosen.upper, restrictChosen, he, Option.bind_some, dite_eq_right hr] using hc


theorem intervalWitness_take {h : History Input Output}
    {step : State → Input → Output → State → Prop} {initial : State}
    {points : List (Placed h)} (witness : IntervalWitness step initial h points) (n : Nat) :
    ∃ prefixPoints : List (Placed (h.take n)),
      IntervalWitness step initial (h.take n) prefixPoints :=
  ⟨restrictPoints n points, restrict_interval witness n⟩

/-- The relational presentation of a total deterministic transition. -/
def DeterministicStep (step : State → Input → Output × State)
    (state : State) (input : Input) (output : Output) (next : State) : Prop :=
  step state input = (output, next)

namespace PrefixControl

private def writer : Key := ⟨0, 0⟩
private def reader : Key := ⟨1, 0⟩

/-- A write takes effect before a read, and the write's reply arrives last. -/
def events : History (Option Nat) Nat :=
  [.invoke writer (some 7), .invoke reader none, .respond reader 7, .respond writer 7]

def step (state : Nat) (input : Option Nat) : Nat × Nat :=
  let next := input.getD state
  (next, next)

private def write : Chosen events := ⟨writer, some 7, 7, ⟨0, by decide⟩, some ⟨3, by decide⟩⟩
private def read : Chosen events := ⟨reader, none, 7, ⟨1, by decide⟩, some ⟨2, by decide⟩⟩

private theorem full : IntervalWitness (DeterministicStep step) 0 events [(write, 1), (read, 2)] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨7, rfl, 7, rfl, trivial⟩, ?_, ?_⟩
  · unfold WellFormed ObservedResponse
    decide
  · intro a ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨rfl, by decide, rfl⟩
    · exact ⟨rfl, by decide, rfl⟩
  · exact List.nodup_cons.mpr ⟨by decide, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  · have covers : ∀ r : Fin events.length, (events.get r).isInvocation = false →
        some r ∈ ([write.response, read.response] : List (Option (Fin events.length))) := by decide
    exact covers
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · exact List.pairwise_cons.mpr ⟨by simp, by simp⟩

/-- Growing the prefix preserves the placed write and its value, while making its reply observed. -/
theorem response_exposed :
    ∃ (short : List (Placed (events.take 3))) (long : List (Placed events)),
      IntervalWitness (DeterministicStep step) 0 (events.take 3) short ∧
      IntervalWitness (DeterministicStep step) 0 events long ∧
      short.map (fun p => (p.1.invocation.val, p.2, p.1.output, p.1.response.map Fin.val)) =
        [(0, 1, 7, none), (1, 2, 7, some 2)] ∧
      long.map (fun p => (p.1.invocation.val, p.2, p.1.output, p.1.response.map Fin.val)) =
        [(0, 1, 7, some 3), (1, 2, 7, some 2)] :=
  ⟨_, _, restrict_interval full 3, full, rfl, rfl⟩

end PrefixControl


/-- The first `n` events of a stream, with event indices starting at zero. -/
def streamPrefix (stream : Nat → Event Input Output) (n : Nat) : History Input Output :=
  List.ofFn fun i : Fin n => stream i.val

private theorem streamPrefix_length (stream : Nat → Event Input Output) (n : Nat) :
    (streamPrefix stream n).length = n := by simp [streamPrefix]

private theorem streamPrefix_get {stream : Nat → Event Input Output} {n : Nat}
    (i : Fin (streamPrefix stream n).length) :
    (streamPrefix stream n).get i = stream i.val := by
  rw [List.get_eq_getElem]
  exact List.getElem_ofFn _

private theorem streamPrefix_take (stream : Nat → Event Input Output) {m n : Nat}
    (h : m ≤ n) : (streamPrefix stream n).take m = streamPrefix stream m := by
  apply List.ext_getElem
  · simp [streamPrefix, Nat.min_eq_left h]
  · intro i hi hj
    rw [List.getElem_take]
    exact (streamPrefix_get ⟨i, _⟩).trans (streamPrefix_get ⟨i, hj⟩).symm

-- A node records invocation indices and their cuts in replay order.
private abbrev Schedule := List (Nat × Nat)

private def pointIndex {h : History Input Output} (p : Placed h) : Nat × Nat :=
  (p.1.invocation.val, p.2)

private def truncateSchedule (n : Nat) (xs : Schedule) : Schedule :=
  xs.filter fun p => decide (p.2 ≤ n)

private theorem truncate_twice {m n : Nat} (h : m ≤ n) (xs : Schedule) :
    truncateSchedule m (truncateSchedule n xs) = truncateSchedule m xs := by
  simp only [truncateSchedule, List.filter_filter]
  congr 1
  funext p
  by_cases hp : p.2 ≤ m
  · simp [hp, Nat.le_trans hp h]
  · simp [hp]

private theorem restrict_indices {h : History Input Output} {n : Nat}
    {points : List (Placed h)} (placement : Placement points) :
    (restrictPoints n points).map pointIndex =
      truncateSchedule (h.take n).length (points.map pointIndex) := by
  obtain ⟨windows, order⟩ := placement
  induction points with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
    have tailEq := ih (fun q hq => windows q (List.mem_cons_of_mem _ hq)) tail
    by_cases hc : p.2 ≤ (h.take n).length
    · have hi := Nat.lt_of_succ_le (Nat.le_trans (windows p (by simp)).1 hc)
      rw [restrictPoints, ite_eq_left hc, dite_eq_left hi]
      simp only [List.map_cons, truncateSchedule, List.filter_cons, pointIndex,
        decide_eq_true_eq, hc, ↓reduceIte]
      exact congrArg ((p.1.invocation.val, p.2) :: ·) tailEq
    · rw [restrictPoints, ite_eq_right hc]
      simp only [List.map_nil, List.map_cons, truncateSchedule, List.filter_cons,
        pointIndex, decide_eq_true_eq, hc, ↓reduceIte]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro q hq hle
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact hc (Nat.le_trans (head a ha) (of_decide_eq_true hle))

private def ScheduleNode (step : State → Input → Output × State) (initial : State)
    (stream : Nat → Event Input Output) (n : Nat) (xs : Schedule) : Prop :=
  ∃ points, IntervalWitness (DeterministicStep step) initial (streamPrefix stream n) points ∧
    points.map pointIndex = xs

private theorem node_truncate {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {m n : Nat} {xs : Schedule} (h : m ≤ n)
    (node : ScheduleNode step initial stream n xs) :
    ScheduleNode step initial stream m (truncateSchedule m xs) := by
  obtain ⟨points, witness, rfl⟩ := node
  have hw := restrict_interval witness m
  have hi := restrict_indices (n := m) witness.2.2
  have ht := streamPrefix_take stream h
  have hl : ((streamPrefix stream n).take m).length = m :=
    (congrArg List.length ht).trans (streamPrefix_length stream m)
  rw [hl] at hi
  generalize restrictPoints m points = ps at hw hi
  revert ps
  rw [ht]
  intro ps hw hi
  exact ⟨ps, hw, hi⟩

private theorem node_bounds {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {n : Nat} {xs : Schedule}
    (node : ScheduleNode step initial stream n xs) :
    ∀ p ∈ xs, p.1 < p.2 ∧ p.2 ≤ n := by
  obtain ⟨points, witness, rfl⟩ := node
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have window := witness.2.2.1 q hq
  refine ⟨window.1, Nat.le_trans window.2 ?_⟩
  refine Nat.le_trans ?_ (Nat.le_of_eq (streamPrefix_length stream n))
  cases hr : q.1.response with
  | none => simp [Chosen.upper, hr]
  | some r => exact Nat.le_of_lt (by simp [Chosen.upper, hr])

private theorem node_nodup {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {n : Nat} {xs : Schedule}
    (node : ScheduleNode step initial stream n xs) : (xs.map Prod.fst).Nodup := by
  obtain ⟨points, witness, rfl⟩ := node
  have distinct := witness.1.2.2.1
  simp only [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map] at distinct ⊢
  exact distinct.imp (fun h eq => h (Fin.ext eq))

private theorem node_invocation {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {n : Nat} {xs : Schedule}
    (node : ScheduleNode step initial stream n xs) {p : Nat × Nat} (hp : p ∈ xs) :
    ∃ key input, stream p.1 = .invoke key input := by
  obtain ⟨points, witness, rfl⟩ := node
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  have valid := witness.1.2.1 a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact ⟨a.1.key, a.1.input, (streamPrefix_get _).symm.trans valid.1⟩

private theorem node_order {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {n : Nat} {xs : Schedule}
    (node : ScheduleNode step initial stream n xs) :
    xs.Pairwise (fun a b => a.2 ≤ b.2) := by
  obtain ⟨points, witness, rfl⟩ := node
  exact List.pairwise_map.mpr witness.2.2.2

private theorem bounded_nodup_length {xs pool : List Nat} (hd : xs.Nodup)
    (hs : ∀ a ∈ xs, a ∈ pool) : xs.length ≤ pool.length := by
  induction xs generalizing pool with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hd
    have ha := hs a (by simp)
    have htail := ih tail (pool := pool.erase a) (by
      intro b hb
      apply (List.mem_erase_of_ne (show b ≠ a from fun e => fresh (e ▸ hb))).mpr
      exact hs b (List.mem_cons_of_mem _ hb))
    have hlen := List.length_erase_of_mem ha
    have positive : 0 < pool.length := by
      cases pool with
      | nil => simp at ha
      | cons => simp
    simp only [List.length_cons] at *
    omega

private def listsUpTo (alphabet : List (Nat × Nat)) : Nat → List Schedule
  | 0 => [[]]
  | k + 1 => [] :: alphabet.flatMap (fun x => (listsUpTo alphabet k).map (x :: ·))

private theorem mem_listsUpTo {alphabet : List (Nat × Nat)} {xs : Schedule} {k : Nat}
    (hl : xs.length ≤ k) (hs : ∀ x ∈ xs, x ∈ alphabet) :
    xs ∈ listsUpTo alphabet k := by
  induction k generalizing xs with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [eq, listsUpTo]
  | succ k ih =>
    cases xs with
    | nil => simp [listsUpTo]
    | cons x xs =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨x, hs x (by simp), List.mem_map.mpr ⟨xs, ?_, rfl⟩⟩
      exact ih (Nat.le_of_succ_le_succ hl) (fun y hy => hs y (List.mem_cons_of_mem _ hy))

private def scheduleCandidates (stream : Nat → Event Input Output) (n : Nat) : List Schedule :=
  let alphabet := (List.range n).flatMap fun i =>
    (List.range (n + 1)).map fun k => (i, k)
  (listsUpTo alphabet n).filter fun xs =>
    decide (xs.map Prod.fst).Nodup && xs.all fun p => (stream p.1).isInvocation

private theorem node_candidate {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {n : Nat} {xs : Schedule}
    (node : ScheduleNode step initial stream n xs) : xs ∈ scheduleCandidates stream n := by
  apply List.mem_filter.mpr
  constructor
  · apply mem_listsUpTo
    · have hl := bounded_nodup_length (pool := List.range n) (node_nodup node) (by
        intro i hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨h₁, h₂⟩ := node_bounds node p hp
        exact List.mem_range.mpr (Nat.lt_of_lt_of_le h₁ h₂))
      simpa using hl
    · intro p hp
      obtain ⟨h₁, h₂⟩ := node_bounds node p hp
      exact List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr (Nat.lt_of_lt_of_le h₁ h₂),
        List.mem_map.mpr ⟨p.2, List.mem_range.mpr (Nat.lt_succ_of_le h₂), rfl⟩⟩
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (node_nodup node), List.all_eq_true.mpr ?_⟩
    intro p hp
    obtain ⟨key, input, hi⟩ := node_invocation node hp
    rw [hi]
    rfl

private theorem frequently_on_list {α : Type} {P : α → Nat → Prop} {xs : List α}
    (h : ∀ bound : Nat, ∃ x ∈ xs, ∃ m ≥ bound, P x m) :
    ∃ x ∈ xs, ∀ bound : Nat, ∃ m ≥ bound, P x m := by
  classical
  induction xs with
  | nil =>
    obtain ⟨x, hx, _⟩ := h 0
    simp at hx
  | cons a as ih =>
    by_cases ha : ∀ bound : Nat, ∃ m ≥ bound, P a m
    · exact ⟨a, by simp, ha⟩
    · have cutoff : ∃ bound : Nat, ∀ m ≥ bound, ¬ P a m := by
        simpa only [Classical.not_forall, not_exists, not_and] using ha
      obtain ⟨b, hb⟩ := cutoff
      obtain ⟨x, hx, hf⟩ := ih (by
        intro bound
        obtain ⟨y, hy, m, hm, hp⟩ := h (max b bound)
        refine ⟨y, ?_, m, Nat.le_trans (Nat.le_max_right _ _) hm, hp⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (hb m (Nat.le_trans (Nat.le_max_left _ _) hm) hp).elim
        · exact hy)
      exact ⟨x, List.mem_cons_of_mem _ hx, hf⟩

private def Persistent (node : Nat → Schedule → Prop) (n : Nat) (xs : Schedule) : Prop :=
  ∀ bound : Nat, ∃ m ≥ bound, ∃ ys, node m ys ∧ truncateSchedule n ys = xs

private theorem persistent_child {node : Nat → Schedule → Prop}
    {candidates : Nat → List Schedule}
    (closed : ∀ {m n xs}, m ≤ n → node n xs → node m (truncateSchedule m xs))
    (finite : ∀ {n xs}, node n xs → xs ∈ candidates n)
    {n : Nat} {xs : Schedule} (hx : Persistent node n xs) :
    ∃ ys, Persistent node (n + 1) ys ∧ truncateSchedule n ys = xs := by
  let P := fun ys m => ∃ zs, node m zs ∧ truncateSchedule (n + 1) zs = ys ∧
    truncateSchedule n ys = xs
  have many : ∀ bound : Nat, ∃ ys ∈ candidates (n + 1), ∃ m ≥ bound, P ys m := by
    intro bound
    obtain ⟨m, hm, zs, hz, eq⟩ := hx (max (n + 1) bound)
    have hn := Nat.le_trans (Nat.le_max_left (n + 1) bound) hm
    refine ⟨_, finite (closed hn hz), m, Nat.le_trans (Nat.le_max_right _ _) hm, zs, hz, rfl, ?_⟩
    rw [truncate_twice (Nat.le_succ n), eq]
  obtain ⟨ys, _, hy⟩ := frequently_on_list many
  obtain ⟨_, _, _, _, _, parent⟩ := hy 0
  exact ⟨ys, fun bound => by
    obtain ⟨m, hm, zs, hz, eq, _⟩ := hy bound
    exact ⟨m, hm, zs, hz, eq⟩, parent⟩

/-- Choose a branch from nodes having extensions at arbitrarily high levels. -/
private theorem compatible_schedule_branch {node : Nat → Schedule → Prop}
    {candidates : Nat → List Schedule}
    (closed : ∀ {m n xs}, m ≤ n → node n xs → node m (truncateSchedule m xs))
    (finite : ∀ {n xs}, node n xs → xs ∈ candidates n)
    (bounds : ∀ {n xs}, node n xs → ∀ p ∈ xs, p.1 < p.2 ∧ p.2 ≤ n)
    (existsNode : ∀ n, ∃ xs, node n xs) :
    ∃ branch : Nat → Schedule,
      (∀ n, node n (branch n)) ∧
      (∀ n, truncateSchedule n (branch (n + 1)) = branch n) := by
  classical
  have root : Persistent node 0 [] := by
    intro bound
    obtain ⟨xs, hx⟩ := existsNode bound
    refine ⟨bound, Nat.le_refl _, xs, hx, List.filter_eq_nil_iff.mpr ?_⟩
    intro p hp hz
    have positive := (bounds hx p hp).1
    have zero := of_decide_eq_true hz
    omega
  let child (n : Nat) (xs : {xs // Persistent node n xs}) :=
    persistent_child (node := node) (candidates := candidates) closed (fun h => finite h) xs.property
  let path : (n : Nat) → {xs // Persistent node n xs} :=
    Nat.rec ⟨[], root⟩ (fun n prev =>
      ⟨Classical.choose (child n prev), (Classical.choose_spec (child n prev)).1⟩)
  refine ⟨fun n => (path n).val, ?_, ?_⟩
  · intro n
    change node n (path n).val
    obtain ⟨m, hm, xs, hx, eq⟩ := (path n).property n
    rw [← eq]
    exact closed hm hx
  · intro n
    change truncateSchedule n (path (n + 1)).val = (path n).val
    exact (Classical.choose_spec (child n (path n))).2


private theorem schedule_branch {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output}
    (existsNode : ∀ n, ∃ xs, ScheduleNode step initial stream n xs) :
    ∃ branch : Nat → Schedule,
      (∀ n, ScheduleNode step initial stream n (branch n)) ∧
      (∀ n, truncateSchedule n (branch (n + 1)) = branch n) :=
  compatible_schedule_branch node_truncate node_candidate node_bounds existsNode


private def atCut (k : Nat) (xs : Schedule) : Schedule :=
  xs.filter fun p => decide (p.2 = k)

private theorem schedule_split {n : Nat} {xs : Schedule}
    (ordered : xs.Pairwise (fun a b => a.2 ≤ b.2))
    (bound : ∀ p ∈ xs, p.2 ≤ n + 1) :
    xs = truncateSchedule n xs ++ atCut (n + 1) xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    have tailBound : ∀ q ∈ ps, q.2 ≤ n + 1 :=
      fun q hq => bound q (List.mem_cons_of_mem _ hq)
    by_cases early : p.2 ≤ n
    · have ne : p.2 ≠ n + 1 := by omega
      simp only [truncateSchedule, atCut, List.filter_cons, decide_eq_true_eq,
        early, ne, ↓reduceIte, List.cons_append, List.cons.injEq, true_and]
      exact ih tail tailBound
    · have same : ∀ q ∈ p :: ps, q.2 = n + 1 := by
        have hp := bound p (by simp)
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · have h₁ := head q hq
          have h₂ := tailBound q hq
          omega
      have empty : truncateSchedule n (p :: ps) = [] := List.filter_eq_nil_iff.mpr (by
        intro q hq hle
        have h₁ := same q hq
        have h₂ := of_decide_eq_true hle
        omega)
      have all : atCut (n + 1) (p :: ps) = p :: ps :=
        List.filter_eq_self.mpr (fun q hq => decide_eq_true (same q hq))
      rw [empty, all, List.nil_append]

private theorem atCut_tag (k : Nat) (xs : Schedule) :
    ((atCut k xs).map Prod.fst).map (fun i => (i, k)) = atCut k xs := by
  rw [List.map_map]
  calc
    _ = (atCut k xs).map id := List.map_congr_left (by
      intro p hp
      have h := of_decide_eq_true (List.mem_filter.mp hp).2
      exact Prod.ext rfl h.symm)
    _ = _ := List.map_id _

/-- Flatten the ordered blocks at positive cuts through cut `n`,
tagging each invocation with its cut. -/
def blockSchedule (blocks : Nat → List Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => blockSchedule blocks n ++ (blocks (n + 1)).map (fun i => (i, n + 1))

private theorem branch_blocks_of_bounds {branch : Nat → Schedule}
    (bounds : ∀ n, ∀ p ∈ branch n, p.1 < p.2 ∧ p.2 ≤ n)
    (ordered : ∀ n, (branch n).Pairwise (fun a b => a.2 ≤ b.2))
    (adjacent : ∀ n, truncateSchedule n (branch (n + 1)) = branch n) :
    ∀ n, blockSchedule (fun k => (atCut k (branch k)).map Prod.fst) n = branch n := by
  intro n
  induction n with
  | zero =>
    change [] = branch 0
    cases h : branch 0 with
    | nil => rfl
    | cons p ps =>
      have hb := bounds 0 p (by rw [h]; simp)
      omega
  | succ n ih =>
    rw [blockSchedule, ih, atCut_tag]
    have split := schedule_split (ordered (n + 1))
      (fun p hp => (bounds (n + 1) p hp).2)
    rw [adjacent n] at split
    exact split.symm

private theorem branch_blocks {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {branch : Nat → Schedule}
    (nodes : ∀ n, ScheduleNode step initial stream n (branch n))
    (adjacent : ∀ n, truncateSchedule n (branch (n + 1)) = branch n) :
    ∀ n, blockSchedule (fun k => (atCut k (branch k)).map Prod.fst) n = branch n :=
  branch_blocks_of_bounds (fun n => node_bounds (nodes n)) (fun n => node_order (nodes n)) adjacent

/-- Keep exactly the placements through cut `n`, preserving replay order. -/
def scheduleThrough (n : Nat) (placements : List (Nat × Nat)) : List (Nat × Nat) :=
  truncateSchedule n placements

@[simp] theorem mem_scheduleThrough {n : Nat} {xs : List (Nat × Nat)} {p : Nat × Nat} :
    p ∈ scheduleThrough n xs ↔ p ∈ xs ∧ p.2 ≤ n := by
  simp [scheduleThrough, truncateSchedule]

theorem scheduleThrough_sublist (n : Nat) (xs : List (Nat × Nat)) :
    (scheduleThrough n xs).Sublist xs := List.filter_sublist

theorem scheduleThrough_twice {m n : Nat} (h : m ≤ n) (xs : List (Nat × Nat)) :
    scheduleThrough m (scheduleThrough n xs) = scheduleThrough m xs :=
  truncate_twice h xs

theorem scheduleThrough_blockSchedule (blocks : Nat → List Nat) {m n : Nat} (h : m ≤ n) :
    scheduleThrough m (blockSchedule blocks n) = blockSchedule blocks m := by
  induction n with
  | zero => simp [show m = 0 by omega, blockSchedule, scheduleThrough, truncateSchedule]
  | succ n ih =>
    rw [blockSchedule]
    by_cases e : m = n + 1
    · subst m
      rw [show (blockSchedule blocks n ++ (blocks (n + 1)).map (fun i => (i, n + 1))) =
          blockSchedule blocks (n + 1) from rfl]
      apply List.filter_eq_self.mpr
      intro p hp
      have bound : ∀ k, ∀ q ∈ blockSchedule blocks k, q.2 ≤ k := by
        intro k
        induction k with
        | zero => simp [blockSchedule]
        | succ k ih =>
          intro q hq
          rw [blockSchedule] at hq
          rcases List.mem_append.mp hq with hq | hq
          · exact Nat.le_succ_of_le (ih q hq)
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
            exact Nat.le_refl _
      exact decide_eq_true (bound _ _ hp)
    · have hn : m ≤ n := by omega
      rw [scheduleThrough, truncateSchedule, List.filter_append]
      have empty : ((blocks (n + 1)).map (fun i => (i, n + 1))).filter
          (fun p => decide (p.2 ≤ m)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp hle
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
        have := of_decide_eq_true hle
        omega
      rw [empty, List.append_nil]
      exact ih hn

/-- Recover the ordered effect blocks from a finite schedule. -/
theorem blocks_of_placements {xs : List (Nat × Nat)}
    (ordered : xs.Pairwise (fun a b => a.2 ≤ b.2))
    (before : ∀ p ∈ xs, p.1 < p.2) :
    ∃ blocks : Nat → List Nat,
      (∀ k i, i ∈ blocks k ↔ (i, k) ∈ xs) ∧
      (∀ n, blockSchedule blocks n = scheduleThrough n xs) := by
  let branch := fun n => scheduleThrough n xs
  let blocks := fun k => (atCut k (branch k)).map Prod.fst
  refine ⟨blocks, ?_, branch_blocks_of_bounds ?_ ?_ ?_⟩
  · intro k i
    change i ∈ (atCut k (scheduleThrough k xs)).map Prod.fst ↔ (i, k) ∈ xs
    constructor
    · intro hi
      obtain ⟨⟨j, d⟩, hm, rfl⟩ := List.mem_map.mp hi
      obtain ⟨hd, eq⟩ := List.mem_filter.mp hm
      have eq : d = k := of_decide_eq_true eq
      exact eq ▸ (mem_scheduleThrough.mp hd).1
    · intro hi
      exact List.mem_map.mpr ⟨(i, k), List.mem_filter.mpr
        ⟨mem_scheduleThrough.mpr ⟨hi, Nat.le_refl _⟩, decide_eq_true rfl⟩, rfl⟩
  · intro n p hp
    obtain ⟨hm, upper⟩ := mem_scheduleThrough.mp hp
    exact ⟨before p hm, upper⟩
  · intro n
    exact ordered.sublist (scheduleThrough_sublist n xs)
  · intro n
    exact scheduleThrough_twice (Nat.le_succ n) xs

/-- Finite valid placement schedules closed under restriction have a common
ordered block schedule. Finiteness follows from the bound on invocation indices
and uniqueness of each invocation, independently of the data types. -/
theorem exists_blockSchedule_of_prefixes
    (node : Nat → List (Nat × Nat) → Prop)
    (closed : ∀ {m n xs}, m ≤ n → node n xs → node m (scheduleThrough m xs))
    (bounds : ∀ {n xs}, node n xs → ∀ p ∈ xs, p.1 < p.2 ∧ p.2 ≤ n)
    (distinct : ∀ {n xs}, node n xs → (xs.map Prod.fst).Nodup)
    (ordered : ∀ {n xs}, node n xs → xs.Pairwise (fun a b => a.2 ≤ b.2))
    (existsNode : ∀ n, ∃ xs, node n xs) :
    ∃ blocks : Nat → List Nat, (∀ i, i ∈ blocks 0 → False) ∧
      (∀ n, node n (blockSchedule blocks n)) := by
  let candidates : Nat → List Schedule := fun n =>
    listsUpTo ((List.range n).flatMap fun i => (List.range (n + 1)).map fun k => (i, k)) n
  have finite : ∀ {n xs}, node n xs → xs ∈ candidates n := by
    intro n xs hw
    apply mem_listsUpTo
    · have hl := bounded_nodup_length (pool := List.range n) (distinct hw) (by
        intro i hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨h₁, h₂⟩ := bounds hw p hp
        exact List.mem_range.mpr (Nat.lt_of_lt_of_le h₁ h₂))
      simpa using hl
    · intro p hp
      obtain ⟨h₁, h₂⟩ := bounds hw p hp
      exact List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr (Nat.lt_of_lt_of_le h₁ h₂),
        List.mem_map.mpr ⟨p.2, List.mem_range.mpr (Nat.lt_succ_of_le h₂), rfl⟩⟩
  obtain ⟨branch, nodes, adjacent⟩ := compatible_schedule_branch (node := node)
    (candidates := candidates) (fun h hw => closed h hw) (fun hw => finite hw)
    (fun hw => bounds hw) existsNode
  let blocks := fun k => (atCut k (branch k)).map Prod.fst
  have flatten : ∀ n, blockSchedule blocks n = branch n :=
    branch_blocks_of_bounds (fun n => bounds (nodes n)) (fun n => ordered (nodes n)) adjacent
  refine ⟨blocks, ?_, fun n => (flatten n).symm ▸ nodes n⟩
  intro i hi
  have base := flatten 0
  change [] = branch 0 at base
  change i ∈ (atCut 0 (branch 0)).map Prod.fst at hi
  simp [← base, atCut] at hi

/-- Run a list of invocation indices in order, recording each output next to its
invocation index. Non-invocation indices are ignored by this total function. -/
def replayIndices (step : State → Input → Output × State)
    (stream : Nat → Event Input Output) (state : State) : List Nat → List (Nat × Output) × State
  | [] => ([], state)
  | i :: rest =>
    match stream i with
    | .respond .. => replayIndices step stream state rest
    | .invoke _ input =>
      let (output, next) := step state input
      let (tail, final) := replayIndices step stream next rest
      ((i, output) :: tail, final)

/-- Deterministic sequential replay of the blocks through the specified cut. -/
def replayThrough (step : State → Input → Output × State)
    (stream : Nat → Event Input Output) (initial : State)
    (blocks : Nat → List Nat) (n : Nat) : List (Nat × Output) × State :=
  replayIndices step stream initial ((blockSchedule blocks n).map Prod.fst)

private theorem replayIndices_append (step : State → Input → Output × State)
    (stream : Nat → Event Input Output) (initial : State) (xs ys : List Nat) :
    replayIndices step stream initial (xs ++ ys) =
      let before := replayIndices step stream initial xs
      let after := replayIndices step stream before.2 ys
      (before.1 ++ after.1, after.2) := by
  induction xs generalizing initial with
  | nil => simp [replayIndices]
  | cons x xs ih =>
    simp only [List.cons_append, replayIndices]
    split
    · exact ih initial
    · rename_i key input he
      rw [ih (step initial input).2]
      rfl

theorem replayThrough_succ (step : State → Input → Output × State)
    (stream : Nat → Event Input Output) (initial : State)
    (blocks : Nat → List Nat) (n : Nat) :
    replayThrough step stream initial blocks (n + 1) =
      let before := replayThrough step stream initial blocks n
      let after := replayIndices step stream before.2 (blocks (n + 1))
      (before.1 ++ after.1, after.2) := by
  simp only [replayThrough, blockSchedule, List.map_append, List.map_map]
  rw [show (blocks (n + 1)).map (Prod.fst ∘ fun i => (i, n + 1)) = blocks (n + 1)
    from List.map_id _]
  exact replayIndices_append step stream initial _ _

private theorem replay_matches {h : History Input Output}
    {step : State → Input → Output × State} {stream : Nat → Event Input Output}
    (aligned : ∀ i : Fin h.length, h.get i = stream i.val)
    {state : State} {ops : List (Chosen h)}
    (valid : ∀ a ∈ ops, a.Valid)
    (replay : Replay (DeterministicStep step) state ops) :
    (replayIndices step stream state (ops.map fun a => a.invocation.val)).1 =
      ops.map (fun a => (a.invocation.val, a.output)) := by
  induction ops generalizing state with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨next, hs, hr⟩ := replay
    have hv := (valid a (by simp)).1
    rw [aligned] at hv
    simp only [List.map_cons, replayIndices, hv]
    change step state a.input = (a.output, next) at hs
    rw [hs]
    have ht := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb)) hr
    exact congrArg ((a.invocation.val, a.output) :: ·) ht

/-- Well-formedness conditions stated on stream indices. -/
def StreamWellFormed (stream : Nat → Event Input Output) : Prop :=
  (∀ i j, (stream i).key = (stream j).key →
    (stream i).isInvocation = (stream j).isInvocation → i = j) ∧
  (∀ r, (stream r).isInvocation = false →
    ∃ i, i < r ∧ (stream i).key = (stream r).key ∧ (stream i).isInvocation = true) ∧
  (∀ i j, i < j ∧ (stream i).isInvocation = true ∧ (stream j).isInvocation = true ∧
    (stream i).key.process = (stream j).key.process →
    ∃ r, i < r ∧ r < j ∧ (stream r).key = (stream i).key ∧ (stream r).isInvocation = false)

private theorem streamWellFormed_of_prefixes {stream : Nat → Event Input Output}
    (wf : ∀ n, WellFormed (streamPrefix stream n)) : StreamWellFormed stream := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hk ht
    let n := max i j + 1
    let a : Fin (streamPrefix stream n).length := ⟨i, by
      rw [streamPrefix_length]
      exact Nat.lt_succ_of_le (Nat.le_max_left _ _)⟩
    let b : Fin (streamPrefix stream n).length := ⟨j, by
      rw [streamPrefix_length]
      exact Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩
    have eq := (wf n).1 a b (by simpa only [streamPrefix_get] using hk)
      (by simpa only [streamPrefix_get] using ht)
    exact congrArg Fin.val eq
  · intro r hr
    let b : Fin (streamPrefix stream (r + 1)).length := ⟨r, by simp [streamPrefix_length]⟩
    obtain ⟨i, hi, hk, ht⟩ := (wf (r + 1)).2.1 b (by simpa only [streamPrefix_get] using hr)
    exact ⟨i.val, hi, by simpa only [streamPrefix_get] using hk,
      by simpa only [streamPrefix_get] using ht⟩
  · intro i j hj
    let a : Fin (streamPrefix stream (j + 1)).length := ⟨i, by
      rw [streamPrefix_length]; exact Nat.lt_succ_of_lt hj.1⟩
    let b : Fin (streamPrefix stream (j + 1)).length := ⟨j, by simp [streamPrefix_length]⟩
    obtain ⟨r, ha, hb, ho⟩ := (wf (j + 1)).2.2 a b
      (by simpa only [streamPrefix_get, Fin.lt_def] using hj)
    exact ⟨r.val, ha, hb, by simpa only [ObservedResponse, streamPrefix_get] using ho⟩

/-- A single stream-wide witness. Blocks are in replay order at their cut.
Each observed response is produced by replay through its event index, the cut
immediately before the response. Omitted pending calls need no block entry. -/
structure InfiniteIntervalWitness (step : State → Input → Output × State)
    (initial : State) (stream : Nat → Event Input Output) where
  wellFormed : StreamWellFormed stream
  blocks : Nat → List Nat
  invocation : ∀ k i, i ∈ blocks k → i < k ∧ ∃ key input, stream i = .invoke key input
  distinct : ∀ n, ((blockSchedule blocks n).map Prod.fst).Nodup
  response : ∀ r key output, stream r = .respond key output →
    ∃ i input, stream i = .invoke key input ∧
      (i, output) ∈ (replayThrough step stream initial blocks r).1

private theorem branch_response {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output} {branch : Nat → Schedule}
    (nodes : ∀ n, ScheduleNode step initial stream n (branch n))
    (adjacent : ∀ n, truncateSchedule n (branch (n + 1)) = branch n)
    {r : Nat} {key : Key} {output : Output} (response : stream r = .respond key output) :
    ∃ i input, stream i = .invoke key input ∧
      (i, output) ∈ (replayIndices step stream initial ((branch r).map Prod.fst)).1 := by
  obtain ⟨ps, witness, indices⟩ := nodes (r + 1)
  let ri : Fin (streamPrefix stream (r + 1)).length := ⟨r, by simp [streamPrefix_length]⟩
  have observed : (streamPrefix stream (r + 1)).get ri = .respond key output :=
    (streamPrefix_get ri).trans response
  have covered := witness.1.2.2.2 ri (by rw [observed]; rfl)
  obtain ⟨a, ha, reply⟩ := List.mem_map.mp covered
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have valid := witness.1.2.1 p.1 ha
  have hv := valid.1
  rw [streamPrefix_get] at hv
  have replyEvent := valid.2
  rw [reply] at replyEvent
  have keyOutput := Event.respond.inj (replyEvent.2.symm.trans observed)
  have keep : p.2 ≤ ((streamPrefix stream (r + 1)).take r).length := by
    have hw := (witness.2.2.1 p hp).2
    rw [Chosen.upper, reply] at hw
    exact Nat.le_trans hw (by simp [ri, List.length_take, streamPrefix_length])
  obtain ⟨hi, hm⟩ := mem_restrict hp witness.2.2.1 witness.2.2.2 keep
  let short := restrictPoints r ps
  have hw := restrict_interval witness r
  have hindex := restrict_indices (n := r) witness.2.2
  have hlength : ((streamPrefix stream (r + 1)).take r).length = r := by
    simp [List.length_take, streamPrefix_length]
  rw [hlength, indices, adjacent r] at hindex
  have aligned : ∀ i : Fin ((streamPrefix stream (r + 1)).take r).length,
      ((streamPrefix stream (r + 1)).take r).get i = stream i.val :=
    fun i => (get_take_lift i).trans (streamPrefix_get (liftTake i))
  have trace := replay_matches aligned hw.1.2.1 hw.2.1
  have invIndices : (branch r).map Prod.fst =
      (short.map Prod.fst).map (fun a => a.invocation.val) := by
    rw [← hindex]
    simp only [short, List.map_map]
    rfl
  refine ⟨p.1.invocation.val, p.1.input, keyOutput.1 ▸ hv, ?_⟩
  rw [invIndices, trace, ← keyOutput.2]
  exact List.mem_map.mpr ⟨restrictChosen r p.1 hi, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩

/-- Finite interval witnesses for every prefix of a deterministic object
give one compatible witness for the entire stream. -/
theorem infiniteIntervalWitness_of_prefixes
    {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output}
    (prefixes : ∀ n, ∃ points,
      IntervalWitness (DeterministicStep step) initial (streamPrefix stream n) points) :
    Nonempty (InfiniteIntervalWitness step initial stream) := by
  have existsNode : ∀ n, ∃ xs, ScheduleNode step initial stream n xs := by
    intro n
    obtain ⟨points, hp⟩ := prefixes n
    exact ⟨_, points, hp, rfl⟩
  obtain ⟨branch, nodes, adjacent⟩ := schedule_branch existsNode
  let blocks := fun k => (atCut k (branch k)).map Prod.fst
  have flatten : ∀ n, blockSchedule blocks n = branch n := branch_blocks nodes adjacent
  refine ⟨⟨streamWellFormed_of_prefixes (fun n => ?_), blocks, ?_, ?_, ?_⟩⟩
  · obtain ⟨_, hw⟩ := prefixes n
    exact hw.1.1
  · intro k i hi
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hp, cut⟩ := List.mem_filter.mp hp
    have eq := of_decide_eq_true cut
    have before := (node_bounds (nodes k) pair hp).1
    exact ⟨Nat.lt_of_lt_of_le before (Nat.le_of_eq eq), node_invocation (nodes k) hp⟩
  · intro n
    rw [flatten]
    exact node_nodup (nodes n)
  · intro r key output hr
    unfold replayThrough
    rw [flatten]
    exact branch_response nodes adjacent hr


/-- The same stream result for prefixes presented as linearizations. -/
theorem infiniteIntervalWitness_of_linearizable_prefixes
    {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output}
    (prefixes : ∀ n, ∃ ops,
      Linearization (DeterministicStep step) initial (streamPrefix stream n) ops) :
    Nonempty (InfiniteIntervalWitness step initial stream) := by
  apply infiniteIntervalWitness_of_prefixes
  intro n
  obtain ⟨ops, linear⟩ := prefixes n
  exact ⟨placeFrom 0 ops, interval_complete linear⟩

namespace StreamControl

private def writer : Key := ⟨0, 0⟩

/-- A completed write followed by pending invocations from fresh processes. -/
def events : Nat → Event (Option Nat) Nat
  | 0 => .invoke writer (some 7)
  | 1 => .respond writer 7
  | n + 2 => .invoke ⟨n + 1, 0⟩ none

def blocks (k : Nat) : List Nat :=
  if k = 1 then [0] else []

private theorem index_cases (i : Nat) : i = 0 ∨ i = 1 ∨ ∃ n, i = n + 2 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i with
    | zero => exact Or.inr (Or.inl rfl)
    | succ i => exact Or.inr (Or.inr ⟨i, rfl⟩)

private theorem wellFormed : StreamWellFormed events := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hk ht
    rcases index_cases i with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases index_cases j with rfl | rfl | ⟨j, rfl⟩ <;>
      simp [events, Event.key, Event.isInvocation, writer] at * <;> omega
  · intro r hr
    rcases index_cases r with rfl | rfl | ⟨r, rfl⟩
    · cases hr
    · exact ⟨0, by decide, rfl, rfl⟩
    · cases hr
  · intro i j hj
    rcases index_cases i with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases index_cases j with rfl | rfl | ⟨j, rfl⟩ <;>
      simp [events, Event.key, Event.isInvocation, writer] at hj <;> omega

private theorem schedule_succ (n : Nat) : blockSchedule blocks (n + 1) = [(0, 1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockSchedule, ih]
    simp [blocks]

theorem witness : Nonempty (InfiniteIntervalWitness PrefixControl.step 0 events) := by
  refine ⟨⟨wellFormed, blocks, ?_, ?_, ?_⟩⟩
  · intro k i hi
    by_cases hk : k = 1
    · subst k
      have eq : i = 0 := by simpa [blocks] using hi
      subst i
      exact ⟨by decide, writer, some 7, rfl⟩
    · simp [blocks, hk] at hi
  · intro n
    cases n with
    | zero => exact List.nodup_nil
    | succ n => simp [schedule_succ]
  · intro r key output hr
    rcases index_cases r with rfl | rfl | ⟨r, rfl⟩
    · cases hr
    · have eq : writer = key ∧ 7 = output := Event.respond.inj hr
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨0, some 7, rfl, by decide⟩
    · cases hr

/-- The write's value and state persist through every later replay horizon. -/
theorem replay_after_write (n : Nat) :
    replayThrough PrefixControl.step events 0 blocks (n + 1) = ([(0, 7)], 7) := by
  rw [replayThrough, schedule_succ]
  rfl

end StreamControl

end DistributedAlgorithms.SharedMemory.AtomicHistory
