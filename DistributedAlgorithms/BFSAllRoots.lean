import DistributedAlgorithms.BFSTraffic

namespace DistributedAlgorithms.BFSAllRoots

open DistributedAlgorithms.Synchronous

/-- Pointwise node state storing the original `BFS.State` per root, a local clock,
and persistent discovery distances. -/
structure State (n : Nat) where
  bfs : Fin n → BFS.State n
  clock : Nat
  dist : Fin n → Option Nat

/-- A bundle of active root tags carried on a single directed edge in one round. -/
abbrev Bundle (n : Nat) := Fin n → Option Unit

/-- Check whether any root tag is currently active in the local state. -/
def hasActive {n : Nat} (s : State n) : Bool :=
  (List.finRange n).any (fun r => (s.bfs r).active)

/-- Transmit the bundle of active root tags, or `none` if no root tag is active. -/
def sendBundle {n : Nat} (s : State n) : Option (Bundle n) :=
  if hasActive s then
    some (fun r => if (s.bfs r).active then some () else none)
  else
    none

/-- Extract the componentwise single-root inbox for tag `r` from a bundled inbox. -/
def unpack {n : Nat} (inbox : Fin n → Option (Bundle n)) (r : Fin n) :
    Fin n → Option Unit :=
  fun u =>
    match inbox u with
    | none => none
    | some b => b r

/-- Simultaneous tagged BFS from every root in one synchronous protocol.
Each node updates every root's BFS component using only the unpacked local inbox
and its old state, increments its local clock, and persistently records discovery
distances (0 for its own tag, `clock + 1` upon first marking). -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n Unit (State n) (Bundle n) where
  edge := edge
  init := fun v _ =>
    { bfs := fun r => (BFS.protocol edge r).init v ()
      clock := 0
      dist := fun r => if v == r then some 0 else none }
  send := fun _ s _ => sendBundle s
  update := fun v s inbox =>
    let nextBfs : Fin n → BFS.State n :=
      fun r => (BFS.protocol edge r).update v (s.bfs r) (unpack inbox r)
    { bfs := nextBfs
      clock := s.clock + 1
      dist := fun r =>
        match s.dist r with
        | some d => some d
        | none => if (nextBfs r).marked then some (s.clock + 1) else none }

/-- Persistent discovery distance from `root` recorded at receiver `u` after `t` rounds. -/
def distanceAt {n : Nat} (edge : Fin n → Fin n → Bool) (t : Nat) (u root : Fin n) :
    Option Nat :=
  (run (protocol edge) (fun _ => ()) t u).dist root

/-- Unpacking the bundled deliveries for tag `r` matches the deliveries of
the single-root `BFS.protocol edge r`. -/
theorem unpack_delivery {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (v r : Fin n) :
    unpack (fun u => delivery (protocol edge) s u v) r =
      fun u => delivery (BFS.protocol edge r) (fun w => (s w).bfs r) u v := by
  funext u
  cases he : edge u v with
  | false =>
    simp [unpack, delivery, protocol, BFS.protocol, he]
  | true =>
    cases ha : ((s u).bfs r).active with
    | false =>
      cases hAny : hasActive (s u) <;>
        simp [unpack, delivery, protocol, sendBundle, BFS.protocol, he, ha, hAny]
    | true =>
      have hAny : hasActive (s u) = true :=
        List.any_eq_true.mpr ⟨r, List.mem_finRange r, ha⟩
      simp [unpack, delivery, protocol, sendBundle, BFS.protocol, he, ha, hAny]

/-- Local step projection onto each individual `BFS.protocol`. -/
theorem step_bfs_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (v r : Fin n) :
    (step (protocol edge) s v).bfs r =
      step (BFS.protocol edge r) (fun u => (s u).bfs r) v :=
  congrArg ((BFS.protocol edge r).update v ((s v).bfs r)) (unpack_delivery edge s v r)

/-- Per-round configuration projection onto each individual `BFS.protocol`. -/
theorem round_bfs_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (r : Fin n) :
    (fun v => (round (protocol edge) s v).bfs r) =
      round (BFS.protocol edge r) (fun u => (s u).bfs r) := by
  funext v
  exact step_bfs_eq edge s v r

/-- Execution projection: at every round `t`, node `v`'s `r`-component equals
the state of `BFS.protocol edge r` at round `t`. -/
theorem run_bfs_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (v r : Fin n) :
    (run (protocol edge) (fun _ => ()) t v).bfs r =
      run (BFS.protocol edge r) (fun _ => ()) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [run_succ, round]
    rw [step_bfs_eq]
    have hfun : (fun u => (run (protocol edge) (fun _ => ()) t u).bfs r) =
        run (BFS.protocol edge r) (fun _ => ()) t := by
      funext u
      exact ih u
    rw [hfun]

/-- Every node's local clock equals the elapsed round count. -/
theorem clock_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (v : Fin n) :
    (run (protocol edge) (fun _ => ()) t v).clock = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run (protocol edge) (fun _ => ()) t v).clock + 1 = t + 1
    rw [ih]

/-- One-round recurrence for `distanceAt`. -/
theorem distanceAt_succ {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n) :
    distanceAt edge (t + 1) u root =
      match distanceAt edge t u root with
      | some d => some d
      | none =>
        if (run (BFS.protocol edge root) (fun _ => ()) (t + 1) u).marked then
          some (t + 1)
        else
          none := by
  have hbfs : (run (protocol edge) (fun _ => ()) (t + 1) u).bfs root =
      run (BFS.protocol edge root) (fun _ => ()) (t + 1) u :=
    run_bfs_eq edge (t + 1) u root
  have hclk : (run (protocol edge) (fun _ => ()) t u).clock = t :=
    clock_eq edge t u
  change (match distanceAt edge t u root with
    | some d => some d
    | none =>
      if ((run (protocol edge) (fun _ => ()) (t + 1) u).bfs root).marked then
        some ((run (protocol edge) (fun _ => ()) t u).clock + 1)
      else
        none) = _
  rw [hbfs, hclk]

/-- Once recorded, a discovery distance persists across all later rounds. -/
theorem distanceAt_persistent {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n) (k : Nat)
    (h : distanceAt edge t u root = some k) :
    distanceAt edge (t + 1) u root = some k := by
  rw [distanceAt_succ, h]

/-- A recorded distance is absent iff the corresponding root tag is still unmarked. -/
theorem distanceAt_eq_none_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n) :
    distanceAt edge t u root = none ↔
      (run (BFS.protocol edge root) (fun _ => ()) t u).marked = false := by
  induction t with
  | zero =>
    by_cases h : u = root <;> simp [distanceAt, run, protocol, BFS.protocol, h]
  | succ t ih =>
    rw [distanceAt_succ]
    cases hd : distanceAt edge t u root with
    | some d =>
      have hmarked_t : (run (BFS.protocol edge root) (fun _ => ()) t u).marked = true := by
        cases hm : (run (BFS.protocol edge root) (fun _ => ()) t u).marked with
        | true => rfl
        | false =>
          have hnone := ih.mpr hm
          rw [hd] at hnone
          contradiction
      have hmarked_succ : (run (BFS.protocol edge root) (fun _ => ()) (t + 1) u).marked = true :=
        BFS.marked_persistent edge root u t hmarked_t
      simp only [reduceCtorEq, false_iff, Bool.not_eq_false]
      exact hmarked_succ
    | none =>
      cases hm : (run (BFS.protocol edge root) (fun _ => ()) (t + 1) u).marked with
      | false => simp
      | true => simp

/-- An unmarked root tag in the combined protocol has recorded distance `none`. -/
theorem distanceAt_unmarked {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n)
    (h : ((run (protocol edge) (fun _ => ()) t u).bfs root).marked = false) :
    distanceAt edge t u root = none := by
  rw [run_bfs_eq] at h
  exact (distanceAt_eq_none_iff edge t u root).mpr h

private theorem marked_mono {n : Nat} (edge : Fin n → Fin n → Bool)
    (root u : Fin n) {i j : Nat} (hle : i ≤ j)
    (h : (run (BFS.protocol edge root) (fun _ => ()) i u).marked = true) :
    (run (BFS.protocol edge root) (fun _ => ()) j u).marked = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact BFS.marked_persistent edge root u _ ih

private theorem unmarked_earlier {n : Nat} (edge : Fin n → Fin n → Bool)
    (root u : Fin n) {i j : Nat} (hle : i ≤ j)
    (h : (run (BFS.protocol edge root) (fun _ => ()) j u).marked = false) :
    (run (BFS.protocol edge root) (fun _ => ()) i u).marked = false := by
  cases hm : (run (BFS.protocol edge root) (fun _ => ()) i u).marked with
  | false => rfl
  | true =>
    have h' := marked_mono edge root u hle hm
    rw [h] at h'
    contradiction

/-- A recorded distance `k` is present by round `t` iff `k ≤ t` and `k` is the
exact first marking round for `root` at `u`. -/
theorem distanceAt_eq_some_iff_first_marked {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n) (k : Nat) :
    distanceAt edge t u root = some k ↔
      k ≤ t ∧
        (run (BFS.protocol edge root) (fun _ => ()) k u).marked = true ∧
        ∀ j, j < k → (run (BFS.protocol edge root) (fun _ => ()) j u).marked = false := by
  induction t generalizing k with
  | zero =>
    constructor
    · intro h
      by_cases heq : u = root
      · subst u
        simp [distanceAt, run, protocol] at h
        subst k
        refine ⟨Nat.le_refl 0, ?_, fun j hj => by omega⟩
        simp [run, BFS.protocol]
      · simp [distanceAt, run, protocol, heq] at h
    · rintro ⟨hk, hmark, _⟩
      obtain rfl : k = 0 := by omega
      have heq : u = root := by
        simpa [run, BFS.protocol] using hmark
      subst u
      simp [distanceAt, run, protocol]
  | succ t ih =>
    rw [distanceAt_succ]
    cases hd : distanceAt edge t u root with
    | some d =>
      obtain ⟨hd_le, hd_mark, hd_earlier⟩ := (ih d).mp hd
      constructor
      · intro h
        cases h
        exact ⟨by omega, hd_mark, hd_earlier⟩
      · rintro ⟨_, hk_mark, hk_earlier⟩
        have hdk : d = k := by
          by_cases hlt : d < k
          · have hfalse := hk_earlier d hlt
            rw [hd_mark] at hfalse
            contradiction
          · by_cases hgt : k < d
            · have hfalse := hd_earlier k hgt
              rw [hk_mark] at hfalse
              contradiction
            · omega
        simp [hdk]
    | none =>
      have ht_unmarked : (run (BFS.protocol edge root) (fun _ => ()) t u).marked = false :=
        (distanceAt_eq_none_iff edge t u root).mp hd
      cases hm : (run (BFS.protocol edge root) (fun _ => ()) (t + 1) u).marked with
      | false =>
        change (none : Option Nat) = some k ↔ _
        constructor
        · intro h
          cases h
        · rintro ⟨hk_le, hk_mark, _⟩
          have hfalse := unmarked_earlier edge root u hk_le hm
          rw [hk_mark] at hfalse
          contradiction
      | true =>
        change some (t + 1) = some k ↔ _
        constructor
        · intro h
          cases h
          refine ⟨Nat.le_refl _, hm, fun j hj => ?_⟩
          exact unmarked_earlier edge root u (by omega) ht_unmarked
        · rintro ⟨hk_le, hk_mark, _⟩
          have hk_eq : t + 1 = k := by
            by_cases hle : k ≤ t
            · have hfalse := unmarked_earlier edge root u hle ht_unmarked
              rw [hk_mark] at hfalse
              contradiction
            · omega
          simp [hk_eq]

/-- Exact shortest directed distance: `distanceAt edge t u root = some k` iff `k ≤ t`,
there is a directed walk of at most `k` hops from `root` to `u`, and no shorter walk exists. -/
theorem distanceAt_eq_some_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n) (k : Nat) :
    distanceAt edge t u root = some k ↔
      k ≤ t ∧
        Walk edge (fun x => x == root) k u ∧
        ∀ j, j < k → ¬ Walk edge (fun x => x == root) j u := by
  rw [distanceAt_eq_some_iff_first_marked, BFS.first_marked_iff]

/-- Every node records distance `0` for its own tag at every round. -/
theorem distanceAt_self {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u : Fin n) :
    distanceAt edge t u u = some 0 := by
  rw [distanceAt_eq_some_iff]
  exact ⟨Nat.zero_le t, Walk.seed u (by simp), fun _ hj => by omega⟩

/-- An unreachable root tag always has distance `none`. -/
theorem distanceAt_unreachable {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u root : Fin n)
    (hunreach : ∀ k, ¬ Walk edge (fun x => x == root) k u) :
    distanceAt edge t u root = none := by
  rw [distanceAt_eq_none_iff]
  cases hm : (run (BFS.protocol edge root) (fun _ => ()) t u).marked with
  | false => rfl
  | true => exact False.elim (hunreach t ((BFS.marked_iff_walk edge root t u).mp hm))

/-- At a cover, a receiver has a distance for exactly the roots that can
reach it. The cover is a proof assumption and is not an input to the search. -/
theorem distanceAt_isSome_at_cover {n : Nat} (edge : Fin n → Fin n → Bool)
    (D : Nat) (u root : Fin n) (cover : BFS.CoversReachable edge root D) :
    (distanceAt edge D u root).isSome = true ↔
      ∃ k, Walk edge (fun x => x == root) k u := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, ((distanceAt_eq_some_iff edge D u root k).mp hk).2.1⟩
  · intro reachable
    cases h : distanceAt edge D u root with
    | some k => exact ⟨k, rfl⟩
    | none =>
      have marked := (BFS.marked_iff_walk edge root D u).mpr (cover u reachable)
      have unmarked := (distanceAt_eq_none_iff edge D u root).mp h
      rw [marked] at unmarked
      contradiction

/-- A directed edge carries a bundle in configuration `s` iff at least one
individual tagged search transmits on that edge. -/
theorem delivery_isSome_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (u v : Fin n) :
    (delivery (protocol edge) s u v).isSome = true ↔
      ∃ r : Fin n,
        (delivery (BFS.protocol edge r) (fun w => (s w).bfs r) u v).isSome = true := by
  cases he : edge u v with
  | false =>
    simp [delivery, protocol, BFS.protocol, he]
  | true =>
    have hL : (delivery (protocol edge) s u v).isSome = hasActive (s u) := by
      cases hAny : hasActive (s u) <;>
        simp [delivery, protocol, sendBundle, he, hAny]
    rw [hL]
    simp only [hasActive, List.any_eq_true, List.mem_finRange, true_and]
    apply exists_congr
    intro r
    cases ha : ((s u).bfs r).active <;> simp [delivery, BFS.protocol, he, ha]

/-- Actual edge occupancy at round `t` iff any individual tagged search sends
on that edge at round `t`. -/
theorem run_delivery_isSome_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (t : Nat) (u v : Fin n) :
    (delivery (protocol edge) (run (protocol edge) (fun _ => ()) t) u v).isSome = true ↔
      ∃ r : Fin n,
        (delivery (BFS.protocol edge r)
          (run (BFS.protocol edge r) (fun _ => ()) t) u v).isSome = true := by
  rw [delivery_isSome_iff]
  apply exists_congr
  intro r
  have hfun : (fun w => (run (protocol edge) (fun _ => ()) t w).bfs r) =
      run (BFS.protocol edge r) (fun _ => ()) t := by
    funext w
    exact run_bfs_eq edge t w r
  rw [hfun]

private def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

private theorem mem_allPairs {n : Nat} (p : Fin n × Fin n) : p ∈ allPairs n := by
  rcases p with ⟨u, v⟩
  exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩

private theorem occupied_eq_zero_iff {α : Type} (xs : List α) (f : α → Bool) :
    occupied xs f = 0 ↔ ∀ x ∈ xs, f x = false := by
  unfold occupied
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : f x with
    | true => simp [hx]
    | false => simp [hx, ih]

private theorem occupied_mono {α : Type} (xs : List α) (a b : α → Bool)
    (h : ∀ x, a x = true → b x = true) :
    occupied xs a ≤ occupied xs b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x
    cases ha : a x <;> cases hb : b x <;> simp_all [occupied] <;> omega

/-- After all reachable distances from every root are covered plus one broadcast round,
no directed edge carries a transmission. -/
theorem delivery_none_after_cover {n : Nat} (edge : Fin n → Fin n → Bool)
    (D t : Nat) (cover : ∀ r : Fin n, BFS.CoversReachable edge r D)
    (late : D + 1 ≤ t) (u v : Fin n) :
    delivery (protocol edge) (run (protocol edge) (fun _ => ()) t) u v = none := by
  cases h : delivery (protocol edge) (run (protocol edge) (fun _ => ()) t) u v with
  | none => rfl
  | some _ =>
    have hSome :
        (delivery (protocol edge) (run (protocol edge) (fun _ => ()) t) u v).isSome = true := by
      simp [h]
    obtain ⟨r, hr⟩ := (run_delivery_isSome_iff edge t u v).mp hSome
    have hQuiet :
        roundMessages (BFS.protocol edge r)
          (run (BFS.protocol edge r) (fun _ => ()) t) = 0 :=
      BFS.quiet_after_cover edge r D t (cover r) late
    have hAllNone := (occupied_eq_zero_iff (allPairs n)
      (fun uv => (delivery (BFS.protocol edge r)
        (run (BFS.protocol edge r) (fun _ => ()) t) uv.1 uv.2).isSome)).mp hQuiet
    have hFalse := hAllNone (u, v) (mem_allPairs (u, v))
    rw [hr] at hFalse
    contradiction

/-- After `D + 1` rounds, where `D` covers all reachable vertices from every root,
every subsequent round sends zero messages. -/
theorem quiet_after_cover {n : Nat} (edge : Fin n → Fin n → Bool)
    (D t : Nat) (cover : ∀ r : Fin n, BFS.CoversReachable edge r D)
    (late : D + 1 ≤ t) :
    roundMessages (protocol edge) (run (protocol edge) (fun _ => ()) t) = 0 := by
  refine (occupied_eq_zero_iff (allPairs n)
    (fun uv => (delivery (protocol edge)
      (run (protocol edge) (fun _ => ()) t) uv.1 uv.2).isSome)).mpr ?_
  rintro ⟨u, v⟩ _
  simp [delivery_none_after_cover edge D t cover late u v]

/-- In any single round, at most one bundle is transmitted per directed edge. -/
theorem roundMessages_le_edges {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) :
    roundMessages (protocol edge) s ≤ BFS.edgesFrom edge (fun _ => true) := by
  unfold roundMessages BFS.edgesFrom
  apply occupied_mono
  rintro ⟨u, v⟩ h
  cases he : edge u v with
  | false => simp [delivery, protocol, he] at h
  | true => simp [he]

/-- Cumulative bundled messages in `t` rounds are at most `t` times the directed edge count. -/
theorem messages_le_rounds_mul_edges {n : Nat} (edge : Fin n → Fin n → Bool) (t : Nat) :
    messages (protocol edge) (fun _ => ()) t ≤ t * BFS.edgesFrom edge (fun _ => true) := by
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    rw [messages, Nat.succ_mul]
    exact Nat.add_le_add ih (roundMessages_le_edges edge _)

/-- Cumulative message count freezes at round `D + 1` once `D` covers every root. -/
theorem messages_eq_after_cover {n : Nat} (edge : Fin n → Fin n → Bool)
    (D t : Nat) (cover : ∀ r : Fin n, BFS.CoversReachable edge r D)
    (late : D + 1 ≤ t) :
    messages (protocol edge) (fun _ => ()) t =
      messages (protocol edge) (fun _ => ()) (D + 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : D + 1 ≤ t
    · rw [messages, quiet_after_cover edge D t cover h, Nat.add_zero]
      exact ih h
    · have heq : t + 1 = D + 1 := by omega
      rw [heq]

/-- Cumulative message bound: when `D` covers all reachable vertices from every root,
the total number of bundled transmissions over any horizon `t` is at most
`(D + 1)` times the number of directed edges. -/
theorem messages_le_cover_mul_edges {n : Nat} (edge : Fin n → Fin n → Bool)
    (D t : Nat) (cover : ∀ r : Fin n, BFS.CoversReachable edge r D) :
    messages (protocol edge) (fun _ => ()) t ≤
      (D + 1) * BFS.edgesFrom edge (fun _ => true) := by
  by_cases h : D + 1 ≤ t
  · rw [messages_eq_after_cover edge D t cover h]
    exact messages_le_rounds_mul_edges edge (D + 1)
  · have hle : t ≤ D + 1 := by omega
    exact Nat.le_trans (messages_le_rounds_mul_edges edge t)
      (Nat.mul_le_mul_right _ hle)

private theorem walk_by_later {n : Nat} {edge : Fin n → Fin n → Bool} {seed : Fin n → Bool}
    {i j : Nat} {v : Fin n} (h : Walk edge seed i v) (hle : i ≤ j) :
    Walk edge seed j v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .wait ih

/-- Every finite directed network admits a common finite discovery horizon covering all roots. -/
theorem exists_cover_all {n : Nat} (edge : Fin n → Fin n → Bool) :
    ∃ D : Nat, ∀ r : Fin n, BFS.CoversReachable edge r D := by
  have coverList (rs : List (Fin n)) :
      ∃ D : Nat, ∀ r ∈ rs, BFS.CoversReachable edge r D := by
    induction rs with
    | nil => exact ⟨0, by simp⟩
    | cons r rs ih =>
      obtain ⟨d1, hd1⟩ := BFS.exists_cover edge r
      obtain ⟨d2, hd2⟩ := ih
      refine ⟨max d1 d2, fun r' hr' v hv => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact walk_by_later (hd1 v hv) (Nat.le_max_left d1 d2)
      · exact walk_by_later (hd2 r' hr' v hv) (Nat.le_max_right d1 d2)
  obtain ⟨D, hD⟩ := coverList (List.finRange n)
  exact ⟨D, fun r => hD r (List.mem_finRange r)⟩

end DistributedAlgorithms.BFSAllRoots
