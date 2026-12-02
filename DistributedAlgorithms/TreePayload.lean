import DistributedAlgorithms.RegisteredTree

namespace DistributedAlgorithms.TreeBroadcast
open Synchronous

/-- The information available at a single sender during payload dissemination. -/
structure PayloadState (n : Nat) (α : Type) where
  children : Fin n → Bool
  value : Option α
  active : Bool

def payloadProtocol {n : Nat} (e : Fin n → Fin n → Bool) (α : Type) :
    Protocol n ((Fin n → Bool) × Option α) (PayloadState n α) α where
  edge := e
  init := fun _ (ports, value) => ⟨ports,value,value.isSome⟩
  send := fun _ s v => if s.active && s.children v then s.value else none
  update := fun _ s box =>
    if s.value.isSome then {s with active := false}
    else match BFS.firstSender (fun u => (box u).map fun _ => ()) with
      | none => s
      | some u => ⟨s.children,box u,true⟩

def payloadInput {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (x : α) (v : Fin n) : (Fin n → Bool) × Option α :=
  (childPort e r D v, if v == r then some x else none)

private def decorate (ports : Fin n → Bool) (x : α) (s : BFS.State n) : PayloadState n α :=
  ⟨ports,if s.marked then some x else none,s.active⟩

private theorem sends_match {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (s : Fin n → BFS.State n)
    (inv : ∀ u, (s u).active = true → (s u).marked = true) (u v : Fin n) :
    delivery (payloadProtocol e α) (fun i => decorate (childPort e r D i) x (s i)) u v =
      (delivery (BFS.protocol (childPort e r D) r) s u v).map (fun _ => x) := by
  have edge := @cached_edge _ e r D symm u v
  have live := inv u
  cases h : childPort e r D u v <;> cases he : e u v <;>
    cases hm : (s u).marked <;> cases ha : (s u).active <;>
    simp_all [delivery,payloadProtocol,BFS.protocol,decorate]

/-- Simulation of the payload-carrying machine by the BFS frontier on learned ports. -/
theorem payload_run {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (t : Nat) (v : Fin n) :
    run (payloadProtocol e α) (payloadInput e r D x) t v =
      decorate (childPort e r D v) x (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t v) := by
  induction t generalizing v with
  | zero => cases h : v == r <;> simp [run,payloadProtocol,payloadInput,decorate,BFS.protocol,h]
  | succ t ih =>
    let tree := childPort e r D
    let s := run (BFS.protocol tree r) (fun _ => ()) t
    let box := fun u => delivery (BFS.protocol tree r) s u v
    have traffic (u : Fin n) := sends_match e r D symm x s (fun i => BFS.active_marked tree r i t) u v
    have inputs : (fun u => ((box u).map (fun _ => x)).map fun _ => ()) = box := by
      funext u; cases hb : box u <;> rfl
    have boxes : (fun u => delivery (payloadProtocol e α) (run (payloadProtocol e α) (payloadInput e r D x) t) u v) =
        (fun u => (box u).map (fun _ => x)) := by rw [funext ih]; funext u; exact traffic u
    let old := decorate (tree v) x (s v)
    change (payloadProtocol e α).update v _ _ = decorate (tree v) x ((BFS.protocol tree r).update v (s v) box)
    rw [boxes, ih v]
    change (if old.value.isSome then {old with active := false} else
           match BFS.firstSender (fun u => ((box u).map (fun _ => x)).map fun _ => ()) with
           | none => old | some u => ⟨old.children,(box u).map (fun _ => x),true⟩) =
        decorate (tree v) x (if (s v).marked then {s v with active := false} else
           match BFS.firstSender box with | none => s v | some u => ⟨true,true,some u⟩)
    rw [inputs]
    cases hm : (s v).marked
    · cases choice : BFS.firstSender box with
      | none => simp [old,decorate,hm]
      | some u =>
        have occurs := List.find?_some (p := fun i => (box i).isSome) choice
        cases hb : box u <;> simp_all [old,decorate]
    · simp [old,decorate,hm]

/-- Exact value, including the absence of any packet outside the reachable component. -/
theorem receives_iff_distance_le {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) (x : α) (t : Nat) (v : Fin n) :
    (run (payloadProtocol e α) (payloadInput e r D x) t v).value = some x ↔
      Walk e (fun u => u == r) t v := by
  rw [payload_run e r D symm, ← cached_walk_iff e r D symm cover, ← BFS.marked_iff_walk]
  cases h : (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t v).marked <;> simp [decorate,h]

/-- Packet carried by a single physical edge in a single round. -/
theorem payload_delivery {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (t : Nat) (u v : Fin n) :
    delivery (payloadProtocol e α) (run (payloadProtocol e α) (payloadInput e r D x) t) u v =
      (delivery (BFS.protocol (childPort e r D) r)
        (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t) u v).map (fun _ => x) := by
  rw [funext (payload_run e r D symm x t)]
  exact sends_match _ _ _ symm _ _ (fun i => BFS.active_marked _ r i t) u v

private theorem payload_count {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (t : Nat) :
    messages (payloadProtocol e α) (payloadInput e r D x) t =
      messages (BFS.protocol (childPort e r D) r) (fun _ => ()) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [messages,ih,roundMessages,payload_delivery e r D symm,Option.isSome_map]

theorem messages_le_tree_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) (x : α) (t : Nat) :
    messages (payloadProtocol e α) (payloadInput e r D x) t ≤ reachableCount e r - 1 := by
  rw [payload_count e r D symm, ← cached_edges_count e r D symm cover]
  exact BFS.messages_le_edges _ _ _

/-- Each vertex with a child is reached one round before the tree horizon. -/
private theorem parent_by {n} (e : Fin n → Fin n → Bool) (r u v : Fin n) (k D : Nat) (time : D ≤ k+1)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) (isChild : childPort e r D u v = true) :
    Walk (childPort e r D) (fun i => i == r) k u := by
  have ptr := (registration_iff_parent e r D symm v u).mp isChild
  have marked := parent_some_marked e r v D (by simp [ptr])
  obtain ⟨d,hd,shortest,_⟩ := BFS.marked_parent_chain e r v D marked
  cases d with
  | zero =>
    have walk := shortest.1
    cases walk with
    | seed _ hv =>
      have eq : v = r := by simpa using hv
      subst v
      rw [BFS.root_parent] at ptr
      contradiction
  | succ d =>
    obtain ⟨p,first,_,_,parentDist⟩ := BFS.parent_at_discovery e r v d shortest
    have later := BFS.parent_stable e r v hd ((BFS.marked_iff_walk e r _ v).mpr shortest.1)
    have same : p = u := Option.some.inj (first.symm.trans (later.symm.trans ptr))
    subst p
    apply (cached_walk_iff e r D symm cover k u).mpr
    apply walk_later parentDist.1 (by omega)

/-- After D dissemination rounds all tree edges have carried their payload. -/
theorem messages_eq_tree_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (x : α) (t : Nat) (time : D ≤ t) :
    messages (payloadProtocol e α) (payloadInput e r D x) t = reachableCount e r - 1 := by
  rw [payload_count e r D symm, ← cached_edges_count e r D symm cover]
  cases t with
  | zero =>
    obtain rfl : D = 0 := Nat.eq_zero_of_le_zero time
    have no u v : childPort e r 0 u v = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hp := (registration_iff_parent e r 0 symm v u).mp h
      contradiction
    simp [messages,BFS.edgesFrom,occupied,no,List.filter_eq_nil_iff.mpr]
  | succ k =>
    let tree := childPort e r D
    rw [BFS.messages_succ_eq_marked_edges]
    apply congrArg (occupied _)
    funext ⟨u,v⟩
    change (tree u v && (run (BFS.protocol tree r) (fun _ => ()) k u).marked) = (tree u v && true)
    cases h : tree u v with
    | false => rfl
    | true =>
      have hw := parent_by e r u v k D time symm cover h
      simp [(BFS.marked_iff_walk tree r k u).mpr hw]

/-- Count payload transmissions on a particular ordered physical link. -/
def payloadOnEdge {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (x : α) (u v : Fin n) : Nat → Nat
  | 0 => 0
  | t+1 => payloadOnEdge e r D x u v t +
      (delivery (payloadProtocol e α) (run (payloadProtocol e α) (payloadInput e r D x) t) u v).isSome.toNat

theorem payload_on_edge {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (u v : Fin n) (t : Nat) :
    payloadOnEdge e r D x u v (t+1) =
      (childPort e r D u v && (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t u).marked).toNat := by
  have eqv (k : Nat) : payloadOnEdge e r D x u v k = BFS.edgeSends (childPort e r D) r u v k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [payloadOnEdge,BFS.edgeSends,ih,payload_delivery e r D symm,Option.isSome_map]
  rw [eqv, BFS.edgeSends_succ]

/-- No other payload can be created. In particular an application payload
that is itself none still travels as some none. -/
theorem payload_integrity {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (x : α) (t : Nat) (v : Fin n) :
    let value := (run (payloadProtocol e α) (payloadInput e r D x) t v).value
    value = none ∨ value = some x := by
  rw [payload_run e r D symm]
  cases h : (run (BFS.protocol (childPort e r D) r) (fun _ => ()) t v).marked <;> simp [decorate,h]

/-- At the dissemination horizon each cached child link has carried exactly one
copy and every other link has carried zero, for arbitrary payloads. -/
theorem payload_on_edge_by_horizon {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (x : α) (u v : Fin n) (t : Nat) (late : D ≤ t) :
    payloadOnEdge e r D x u v t = (childPort e r D u v).toNat := by
  cases t with
  | zero =>
    obtain rfl : D = 0 := Nat.eq_zero_of_le_zero late
    cases h : childPort e r 0 u v with
    | false => rfl
    | true => have := (registration_iff_parent e r 0 symm v u).mp h; contradiction
  | succ t =>
    rw [payload_on_edge e r D symm]
    cases h : childPort e r D u v with
    | false => rfl
    | true =>
      have hw := parent_by e r u v t D late symm cover h
      simp [(BFS.marked_iff_walk _ r t u).mpr hw]

end DistributedAlgorithms.TreeBroadcast
