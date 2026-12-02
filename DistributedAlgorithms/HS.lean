import DistributedAlgorithms.Ring

/-! Receipt-driven synchronous Hirschberg–Sinclair execution. A list element is
one single-hop transmission; the two directions remain distinct even when their
network destinations coincide. Announcement safety is proved below. HSElection establishes eventual election. -/
namespace DistributedAlgorithms.HS

inductive Side where
  | left | right
  deriving DecidableEq, Repr

def Side.reverse : Side → Side
  | .left => .right
  | .right => .left

inductive Packet where
  | out (id phase : Nat) (side : Side) (remaining : Nat)
  | reply (id phase : Nat) (side : Side)
  deriving DecidableEq, Repr

structure Local where
  phase : Nat
  leftAck : Bool
  rightAck : Bool
  elected : Bool
  announced : Bool
  deriving DecidableEq, Repr

def initial (k : Nat) : Local := ⟨k, false, false, false, false⟩
abbrev Outbox := List (Side × Packet)

def probes (id k : Nat) : Outbox :=
  [(.left, .out id k .left (2^k-1)), (.right, .out id k .right (2^k-1))]

/-- Process one receipt. The outbox contains sends for the next round. -/
def receive (own : Nat) (s : Local) (p : Packet) : Local × Outbox :=
  match p with
  | .out id k side remaining =>
    if id = own then
      ({ s with elected := true, announced := !s.elected || s.announced }, [])
    else if id < own then (s, [])
    else if remaining = 0 then (s, [(side.reverse, .reply id k side)])
    else (s, [(side, .out id k side (remaining - 1))])
  | .reply id k side =>
    if id = own then
      if k = s.phase then
        (match side with
         | .left => { s with leftAck := true }
         | .right => { s with rightAck := true }, [])
      else (s, [])
    else (s, [(side.reverse, .reply id k side)])

/-- Process all packets before testing the two acknowledgements. -/
def receiveAll (own : Nat) : Local → List Packet → Local × Outbox
  | s, [] => (s, [])
  | s, p :: ps =>
    let (s', out) := receive own s p
    let (s'', more) := receiveAll own s' ps
    (s'', out ++ more)

def finish (own : Nat) (s : Local) : Local × Outbox :=
  if s.leftAck && s.rightAck && !s.elected then
    let k := s.phase + 1
    ({ s with phase := k, leftAck := false, rightAck := false }, probes own k)
  else (s, [])

def localRound (own : Nat) (s : Local) (inbox : List Packet) : Local × Outbox :=
  let (s', out) := receiveAll own { s with announced := false } inbox
  let (s'', new) := finish own s'
  (s'', out ++ new)

/-- The network alone uses the ring size and node positions. -/
def route {n : Nat} [NeZero n] (i : Fin n) : Side → Fin n
  | .left => Ring.prev i
  | .right => Ring.advance i 1

structure Transit (n : Nat) where
  destination : Fin n
  packet : Packet
  deriving DecidableEq, Repr

def send {n : Nat} [NeZero n] (i : Fin n) (out : Outbox) : List (Transit n) :=
  out.map fun (side, packet) => ⟨route i side, packet⟩

structure Config (n : Nat) where
  nodes : Fin n → Local
  flight : List (Transit n)

def start {n : Nat} [NeZero n] (ids : Fin n → Nat) : Config n :=
  ⟨fun _ => initial 0, (List.finRange n).flatMap fun i => send i (probes (ids i) 0)⟩

def inbox {n : Nat} (flight : List (Transit n)) (i : Fin n) : List Packet :=
  (flight.filter fun t => t.destination == i).map (·.packet)

def step {n : Nat} [NeZero n] (ids : Fin n → Nat) (c : Config n) : Config n :=
  let run := fun i => localRound (ids i) (c.nodes i) (inbox c.flight i)
  ⟨fun i => (run i).1, (List.finRange n).flatMap fun i => send i (run i).2⟩

def execute {n : Nat} [NeZero n] (ids : Fin n → Nat) : Nat → Config n
  | 0 => start ids
  | t+1 => step ids (execute ids t)

theorem smaller_out_discarded (own id k rem : Nat) (s : Local) (side : Side)
    (h : id < own) : receive own s (.out id k side rem) = (s, []) := by
  simp [receive, Nat.ne_of_lt h, h]

theorem boundary_compares (own id k : Nat) (s : Local) (side : Side)
    (h : own < id) : receive own s (.out id k side 0) =
      (s, [(side.reverse, .reply id k side)]) := by
  simp [receive, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

theorem one_ack_does_not_start (own : Nat) (s : Local) (h : s.rightAck = false) :
    (finish own s).2 = [] := by
  simp [finish, h]

theorem elected_does_not_start (own : Nat) (s : Local) (h : s.elected = true) :
    (finish own s).2 = [] := by
  simp [finish, h]

private theorem receive_announce (own : Nat) (s : Local) (p : Packet)
    (h : (receive own s p).1.announced = true) :
    s.announced = true ∨ ∃ k side rem, p = .out own k side rem := by
  cases p with
  | out id k side rem =>
    simp only [receive] at h
    split at h
    · rename_i heq
      right
      subst id
      exact ⟨k, side, rem, rfl⟩
    · split at h
      · exact Or.inl h
      · split at h <;> exact Or.inl h
  | reply id k side =>
    cases side <;> simp only [receive] at h <;>
      split at h <;> try split at h <;> simp_all
    all_goals exact Or.inl h

private theorem receiveAll_announce (own : Nat) (s : Local) (ps : List Packet)
    (h : (receiveAll own s ps).1.announced = true) :
    s.announced = true ∨ ∃ k side rem, Packet.out own k side rem ∈ ps := by
  induction ps generalizing s with
  | nil => simp_all [receiveAll]
  | cons p ps ih =>
    simp only [receiveAll] at h
    have h' := ih (receive own s p).1 h
    rcases h' with h' | ⟨k, side, rem, hm⟩
    · rcases receive_announce own s p h' with hs | ⟨k, side, rem, hp⟩
      · exact Or.inl hs
      · exact Or.inr ⟨k, side, rem, by simp [hp]⟩
    · exact Or.inr ⟨k, side, rem, by simp [hm]⟩

private theorem localRound_announce (own : Nat) (s : Local) (ps : List Packet)
    (h : (localRound own s ps).1.announced = true) :
    ∃ k side rem, Packet.out own k side rem ∈ ps := by
  have hh : (receiveAll own {s with announced := false} ps).1.announced = true := by
    simp only [localRound, finish] at h
    split at h <;> exact h
  rcases receiveAll_announce own _ ps hh with hfalse | hmem
  · simp at hfalse
  · exact hmem

private def rank {n : Nat} (b x : Fin n) : Side → Nat
  | .right => if b.val ≤ x.val then x.val - b.val else n - b.val + x.val
  | .left => if x.val ≤ b.val then b.val - x.val else n - x.val + b.val

private theorem route_val_right {n : Nat} [NeZero n] (x : Fin n) :
    (route x .right).val = if x.val + 1 = n then 0 else x.val + 1 := by
  have hx := x.isLt
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [route, DistributedAlgorithms.Ring.advance]
  split <;> rename_i h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

private theorem route_val_left {n : Nat} [NeZero n] (x : Fin n) :
    (route x .left).val = if x.val = 0 then n - 1 else x.val - 1 := by
  have hx := x.isLt
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [route, DistributedAlgorithms.Ring.prev, DistributedAlgorithms.Ring.advance]
  split <;> rename_i h
  · simp [h, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  · rw [show x.val + (n - 1) = (x.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem rank_route {n : Nat} [NeZero n] (b x : Fin n) (side : Side) :
    rank b (route x side) side = if route x side = b then 0 else rank b x side + 1 := by
  have hx := x.isLt
  have hb := b.isLt
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have heq : route x side = b ↔ (route x side).val = b.val := Fin.ext_iff
  cases side with
  | right =>
    simp only [rank, heq, route_val_right]
    repeat
      first | split | omega
  | left =>
    simp only [rank, heq, route_val_left]
    repeat
      first | split | omega

private theorem receive_out_port (own : Nat) (s : Local) (p : Packet) (id k rem : Nat) (port side : Side)
    (h : (port, Packet.out id k side rem) ∈ (receive own s p).2) :
    port = side ∧ own < id ∧ ∃ r, p = .out id k side r := by
  cases p with
  | out id' k' side' rem' =>
    simp only [receive] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [List.mem_singleton, Prod.mk.injEq, Packet.out.injEq] at h
          rcases h with ⟨hp, hi, hk, hs, hr⟩
          subst id'
          subst k'
          subst port
          subst side'
          exact ⟨rfl, by omega, ⟨rem', rfl⟩⟩
  | reply id' k' side' =>
    simp only [receive] at h
    split at h
    · split at h
      · cases side' <;> simp_all
      · simp at h
    · simp at h

private theorem receiveAll_out_port (own : Nat) (s : Local) (ps : List Packet) (id k rem : Nat) (port side : Side)
    (h : (port, Packet.out id k side rem) ∈ (receiveAll own s ps).2) :
    port = side ∧ own < id ∧ ∃ r, Packet.out id k side r ∈ ps := by
  induction ps generalizing s with
  | nil => simp [receiveAll] at h
  | cons p ps ih =>
    simp only [receiveAll, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨hport, hlt, r, hp⟩ := receive_out_port own s p id k rem port side h
      exact ⟨hport, hlt, r, by simp [hp]⟩
    · obtain ⟨hport, hlt, r, hp⟩ := ih (receive own s p).1 h
      exact ⟨hport, hlt, r, by simp [hp]⟩

private theorem localRound_out (own : Nat) (s : Local) (ps : List Packet) (id k rem : Nat) (port side : Side)
    (h : (port, Packet.out id k side rem) ∈ (localRound own s ps).2) :
    port = side ∧ (id = own ∨ (own < id ∧ ∃ r, Packet.out id k side r ∈ ps)) := by
  simp only [localRound, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨hp, hl, r, hr⟩ := receiveAll_out_port own _ ps id k rem port side h
    exact ⟨hp, Or.inr ⟨hl, r, hr⟩⟩
  · simp only [finish] at h
    split at h
    · simp only [probes, List.mem_cons, Prod.mk.injEq, Packet.out.injEq] at h
      rcases h with h | h | h
      · rcases h with ⟨hp, hi, hk, hs, hr⟩
        subst side
        exact ⟨hp, Or.inl hi⟩
      · rcases h with ⟨hp, hi, hk, hs, hr⟩
        subst side
        exact ⟨hp, Or.inl hi⟩
      · simp at h
    · simp at h

private def FlightInv {n : Nat} (ids : Fin n → Nat) (i b : Fin n) (c : Config n) : Prop :=
  ∀ (d : Fin n) (k rem : Nat) (side : Side),
    Transit.mk d (.out (ids i) k side rem) ∈ c.flight →
    d = b ∨ rank b i side < rank b d side

private theorem inbox_mem {n : Nat} (flight : List (Transit n)) (d : Fin n) (p : Packet)
    (h : p ∈ inbox flight d) : Transit.mk d p ∈ flight := by
  simp only [inbox, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨⟨dest, packet⟩, ⟨hm, hd⟩, hp⟩ := h
  simp only at hd hp
  subst dest
  subst packet
  exact hm

private theorem send_mem {n : Nat} [NeZero n] (x d : Fin n) (out : Outbox) (p : Packet)
    (h : Transit.mk d p ∈ send x out) : ∃ side, (side, p) ∈ out ∧ route x side = d := by
  simp only [send, List.mem_map] at h
  obtain ⟨⟨side, packet⟩, hm, he⟩ := h
  cases he
  exact ⟨side, hm, rfl⟩

private theorem birth_rank {n : Nat} [NeZero n] (i b : Fin n) (side : Side) :
    route i side = b ∨ rank b i side < rank b (route i side) side := by
  by_cases h : route i side = b
  · exact Or.inl h
  · right
    rw [rank_route, ite_eq_right h]
    omega

private theorem start_inv {n : Nat} [NeZero n] (ids : Fin n → Nat) (inj : Function.Injective ids) (i b : Fin n) :
    FlightInv ids i b (start ids) := by
  intro d k rem side h
  simp only [start, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨port, hp, hd⟩ := send_mem x d _ _ hx
  simp only [probes, List.mem_cons, Prod.mk.injEq, Packet.out.injEq] at hp
  rcases hp with hp | hp | hp
  · rcases hp with ⟨hport, hid, hk, hs, hr⟩
    have hxi : x = i := inj hid.symm
    subst x
    subst side
    subst port
    subst d
    exact birth_rank i b .left
  · rcases hp with ⟨hport, hid, hk, hs, hr⟩
    have hxi : x = i := inj hid.symm
    subst x
    subst side
    subst port
    subst d
    exact birth_rank i b .right
  · simp at hp

private theorem step_inv {n : Nat} [NeZero n] (ids : Fin n → Nat) (inj : Function.Injective ids)
    (i b : Fin n) (hb : ids i < ids b) (c : Config n) (hc : FlightInv ids i b c) :
    FlightInv ids i b (step ids c) := by
  intro d k rem side h
  simp only [step, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨port, hp, hd⟩ := send_mem x d _ _ hx
  obtain ⟨hport, hborn | ⟨hlt, r, hin⟩⟩ := localRound_out (ids x) (c.nodes x) (inbox c.flight x) (ids i) k rem port side hp
  · have hxi : x = i := inj hborn.symm
    subst x
    subst port
    subst d
    exact birth_rank i b side
  · subst port
    subst d
    have hxmem := inbox_mem c.flight x _ hin
    rcases hc x k r side hxmem with hxb | hrank
    · subst x
      omega
    · by_cases hd : route x side = b
      · exact Or.inl hd
      · right
        rw [rank_route, ite_eq_right hd]
        omega

private theorem execute_inv {n : Nat} [NeZero n] (ids : Fin n → Nat) (inj : Function.Injective ids)
    (i b : Fin n) (hb : ids i < ids b) (t : Nat) : FlightInv ids i b (execute ids t) := by
  induction t with
  | zero => exact start_inv ids inj i b
  | succ t ih => exact step_inv ids inj i b hb _ ih

/-- Every announcement in the actual execution belongs to a maximum ID. -/
theorem announcement_only_maximum {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (t : Nat) (i : Fin n)
    (ha : ((execute ids t).nodes i).announced = true) : ∀ j, ids j ≤ ids i := by
  intro b
  by_cases h : ids b ≤ ids i
  · exact h
  have hb : ids i < ids b := by omega
  have hne : i ≠ b := by intro h; subst i; omega
  cases t with
  | zero => simp [execute, start, initial] at ha
  | succ t =>
    have hlocal : (localRound (ids i) ((execute ids t).nodes i) (inbox (execute ids t).flight i)).1.announced = true := by
      exact ha
    obtain ⟨k, side, rem, hm⟩ := localRound_announce (ids i) _ _ hlocal
    have hflight := inbox_mem (execute ids t).flight i _ hm
    rcases execute_inv ids inj i b hb t i k rem side hflight with heq | hlt
    · exact False.elim (hne heq)
    · omega

end DistributedAlgorithms.HS
