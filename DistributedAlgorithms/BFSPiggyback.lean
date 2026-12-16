import DistributedAlgorithms.BFSTraffic

namespace DistributedAlgorithms.BFSPiggyback

open DistributedAlgorithms.Synchronous

/-- State of a vertex running single-shot synchronous BFS with a piggybacked
broadcast payload: the underlying plain BFS control state together with an
optional stored payload. -/
structure State (n : Nat) (Payload : Type) where
  bfs : BFS.State n
  payload : Option Payload
  deriving DecidableEq, Repr

/-- Erase payloads from incoming slots to unit marks while preserving slot
occupancy and sender indexing. -/
private def eraseInbox {n : Nat} {Payload : Type}
    (inbox : Fin n → Option Payload) : Fin n → Option Unit :=
  fun u => (inbox u).map (fun _ => ())

/-- Single-shot synchronous BFS that piggybacks `input root` on the sole search
channel. The root starts in the BFS frontier with its own input; nonroot inputs
are ignored. Local updates delegate control and parent tie-breaking to
`BFS.protocol.update` on the payload-erased inbox and record the original slot
at the chosen parent on first reception. -/
def protocol {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Synchronous.Protocol n Payload (State n Payload) Payload where
  edge := edge
  init := fun v input =>
    { bfs := (BFS.protocol edge root).init v ()
      payload := if v == root then some input else none }
  send := fun _ s _ => if s.bfs.active then s.payload else none
  update := fun v s inbox =>
    let bfs' := (BFS.protocol edge root).update v s.bfs (eraseInbox inbox)
    let payload' :=
      if !s.bfs.marked && bfs'.marked then
        match bfs'.parent with
        | some u => inbox u
        | none => s.payload
      else s.payload
    { bfs := bfs', payload := payload' }

private theorem eraseInbox_map {n : Nat} {Payload : Type} (x : Payload)
    (inbox : Fin n → Option Unit) :
    eraseInbox (fun u => (inbox u).map (fun _ => x)) = inbox := by
  funext u
  dsimp only [eraseInbox]
  cases inbox u with
  | none => rfl
  | some a =>
    cases a
    rfl

private theorem delivery_of_proj {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (x : Payload)
    (s : Fin n → State n Payload) (b : Fin n → BFS.State n)
    (hproj : ∀ w, (s w).bfs = b w ∧ (s w).payload = if (b w).marked then some x else none)
    (hact : ∀ w, (b w).active = true → (b w).marked = true)
    (u v : Fin n) :
    delivery (protocol edge root) s u v =
      (delivery (BFS.protocol edge root) b u v).map (fun _ => x) := by
  have ⟨hbfs, hpay⟩ := hproj u
  simp only [delivery, protocol, BFS.protocol, hbfs, hpay]
  by_cases he : edge u v = true
  · by_cases ha : (b u).active = true
    · simp [he, ha, hact u ha]
    · simp [he, ha]
  · simp [he]

private theorem step_payload {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root v : Fin n) (x : Payload)
    (b : BFS.State n) (inbox : Fin n → Option Payload)
    (plainInbox : Fin n → Option Unit)
    (hdel : ∀ u, inbox u = (plainInbox u).map (fun _ => x)) :
    let next := (BFS.protocol edge root).update v b plainInbox
    let stored := if b.marked then some x else none
    (if !b.marked && next.marked then
      match next.parent with
      | some u => inbox u
      | none => stored
    else stored) = if next.marked then some x else none := by
  by_cases hm : b.marked = true
  · simp [BFS.protocol, hm]
  · have hmFalse : b.marked = false := Bool.eq_false_iff.mpr hm
    cases hf : BFS.firstSender plainInbox with
    | none => simp [BFS.protocol, hmFalse, hf]
    | some u =>
      have hsome := List.find?_some (p := fun w : Fin n => (plainInbox w).isSome) hf
      have hpay : inbox u = some x := by
        rw [hdel u]
        cases hslot : plainInbox u with
        | none => simp [hslot] at hsome
        | some _ => rfl
      simp [BFS.protocol, hmFalse, hf, hpay]

/-- At every round boundary, the embedded BFS state matches a plain BFS run and
a vertex holds `some (input root)` iff plain BFS has marked it (otherwise
`none`). -/
theorem run_projection {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) input t v).bfs =
      run (BFS.protocol edge root) (fun _ => ()) t v ∧
    (run (protocol edge root) input t v).payload =
      if (run (BFS.protocol edge root) (fun _ => ()) t v).marked
      then some (input root)
      else none := by
  induction t generalizing v with
  | zero =>
    constructor
    · rfl
    · simp only [run_zero, protocol, BFS.protocol]
      by_cases hv : v = root
      · subst v
        rfl
      · have h : (v == root) = false := by simp [hv]
        simp [h]
  | succ t ih =>
    let s := run (protocol edge root) input t
    let b := run (BFS.protocol edge root) (fun _ => ()) t
    let inbox := fun u => delivery (protocol edge root) s u v
    let bfsInbox := fun u => delivery (BFS.protocol edge root) b u v
    have hdel : ∀ u, inbox u = (bfsInbox u).map (fun _ => input root) := fun u =>
      delivery_of_proj edge root (input root) s b ih (fun w => BFS.active_marked edge root w t) u v
    have herase : eraseInbox inbox = bfsInbox := by
      have hin : inbox = fun u => (bfsInbox u).map (fun _ => input root) := funext hdel
      rw [hin]
      exact eraseInbox_map (input root) bfsInbox
    have hbfs : (run (protocol edge root) input (t + 1) v).bfs =
        run (BFS.protocol edge root) (fun _ => ()) (t + 1) v := by
      change (BFS.protocol edge root).update v (s v).bfs (eraseInbox inbox) =
        (BFS.protocol edge root).update v (b v) bfsInbox
      rw [(ih v).1, herase]
    refine ⟨hbfs, ?_⟩
    change (if !(s v).bfs.marked &&
          ((BFS.protocol edge root).update v (s v).bfs (eraseInbox inbox)).marked then
        match ((BFS.protocol edge root).update v (s v).bfs (eraseInbox inbox)).parent with
        | some u => inbox u
        | none => (s v).payload
      else (s v).payload) =
      if ((BFS.protocol edge root).update v (b v) bfsInbox).marked
      then some (input root) else none
    rw [(ih v).1, (ih v).2, herase]
    exact step_payload edge root v (input root) (b v) inbox bfsInbox hdel

/-- On the actual run, each directed delivery slot equals the matching plain
BFS slot mapped to `input root`. -/
theorem delivery_eq {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) (u v : Fin n) :
    delivery (protocol edge root) (run (protocol edge root) input t) u v =
      (delivery (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) u v).map (fun _ => input root) :=
  delivery_of_proj edge root (input root)
    (run (protocol edge root) input t)
    (run (BFS.protocol edge root) (fun _ => ()) t)
    (run_projection edge root input t)
    (fun w => BFS.active_marked edge root w t)
    u v

/-- At any round boundary `t`, a vertex holds `some (input root)` iff there is
a directed walk from `root` of length at most `t`. -/
theorem payload_iff_walk {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) input t v).payload = some (input root) ↔
      Walk edge (fun u => u == root) t v := by
  rw [(run_projection edge root input t v).2, ← BFS.marked_iff_walk edge root t v]
  cases (run (BFS.protocol edge root) (fun _ => ()) t v).marked <;> simp

private theorem roundMessages_eq_bfs {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) :
    roundMessages (protocol edge root) (run (protocol edge root) input t) =
      roundMessages (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) := by
  unfold roundMessages
  congr 1
  funext uv
  rw [delivery_eq]
  cases delivery (BFS.protocol edge root)
    (run (BFS.protocol edge root) (fun _ => ()) t) uv.1 uv.2 <;> rfl

/-- Piggybacking the payload adds zero messages on any finite prefix of the run. -/
theorem messages_eq_bfs {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (t : Nat) :
    messages (protocol edge root) input t =
      messages (BFS.protocol edge root) (fun _ => ()) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [messages, messages, ih, roundMessages_eq_bfs]

private theorem walk_mono {n : Nat} {edge : Fin n → Fin n → Bool} {seed : Fin n → Bool}
    {i j : Nat} {v : Fin n} (h : Walk edge seed i v) (hle : i ≤ j) :
    Walk edge seed j v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .wait ih

/-- At any boundary `t ≥ D` for a reachability cover `D`, every reachable
vertex holds `some (input root)`. -/
theorem broadcast_by_cover {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (D t : Nat) (cover : BFS.CoversReachable edge root D) (ht : D ≤ t)
    (v : Fin n) (reach : ∃ k, Walk edge (fun u => u == root) k v) :
    (run (protocol edge root) input t v).payload = some (input root) :=
  (payload_iff_walk edge root input t v).mpr (walk_mono (cover v reach) ht)

/-- From round `D + 1` onward after a reachability cover `D`, cumulative
message traffic equals the exact count of directed edges out of reachable
vertices. -/
theorem messages_eq_reachable_edges {n : Nat} {Payload : Type}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (input : Fin n → Payload)
    (D t : Nat) (cover : BFS.CoversReachable edge root D) (ht : D + 1 ≤ t) :
    messages (protocol edge root) input t = BFS.reachableEdges edge root :=
  (messages_eq_bfs edge root input t).trans
    (BFS.messages_eq_reachable_edges edge root D t cover ht)

end DistributedAlgorithms.BFSPiggyback
