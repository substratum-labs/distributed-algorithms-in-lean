import DistributedAlgorithms.IOA.AsyncGHSOutboxOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

/-- A new Initiate is a relay, a lower-level absorption reply, or the
successor-level announcement from a processed Connect on a non-Basic port.
The last constructor records the actual guard; its interpretation as an
equal-level merge needs a separate invariant. -/
inductive InitiateOrigin (ports : List Port) (weight : Port → Nat) (s : State Port) :
    Port → Packet → Port → Nat → Nat → Mode → Prop
  | forward {p e l f m} (incident : e ∈ ports) (branch : s.status e = .branch)
      (different : e ≠ p) :
      InitiateOrigin ports weight s p (.initiate l f m) e l f m
  | absorb {p k f} (lower : k < (wake ports weight s).level)
      (core : (wake ports weight s).core = some f) :
      InitiateOrigin ports weight s p (.connect k) p (wake ports weight s).level f
        (if (wake ports weight s).phase = .searching then .searching else .settled)
  | announce {p k} (ready : (wake ports weight s).level ≤ k)
      (marked : (wake ports weight s).status p ≠ .basic) :
      InitiateOrigin ports weight s p (.connect k) p ((wake ports weight s).level + 1)
        (weight p) .searching

omit [DecidableEq Port] in
private theorem emit_initiate_cases {s : State Port} {p e : Port} {packet : Packet}
    {l f : Nat} {m : Mode} (mem : (e,.initiate l f m) ∈ (emit s p packet).outbox) :
    (e,.initiate l f m) ∈ s.outbox ∨ (e = p ∧ packet = .initiate l f m) := by
  change (e, Packet.initiate l f m) ∈ s.outbox ++ [(p,packet)] at mem
  rcases List.mem_append.mp mem with old | new
  · exact Or.inl old
  · obtain ⟨port, same⟩ := Prod.mk.inj (List.mem_singleton.mp new)
    exact Or.inr ⟨port,same.symm⟩

omit [DecidableEq Port] in
private theorem emit_no_initiate {s : State Port} {p e : Port} {packet : Packet}
    {l f : Nat} {m : Mode}
    (different : packet ≠ .initiate l f m)
    (mem : (e,.initiate l f m) ∈ (emit s p packet).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  rcases emit_initiate_cases mem with old | ⟨_,same⟩
  · exact old
  · exact False.elim (different same)

theorem wake_no_initiate {ports : List Port} {weight : Port → Nat} {s : State Port}
    {e : Port} {l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (wake ports weight s).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  unfold wake at mem
  split at mem
  · split at mem
    · exact mem
    · exact emit_no_initiate (by simp) mem
  · exact mem

omit [DecidableEq Port] in
private theorem relay_no_initiate {s : State Port} {e : Port} {l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (relayReport s).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  unfold relayReport at mem
  split at mem
  · split at mem
    · exact mem
    · exact emit_no_initiate (by simp) mem
  · exact mem

omit [DecidableEq Port] in
private theorem probe_no_initiate {ports : List Port} {weight : Port → Nat} {s : State Port}
    {e : Port} {l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (probe ports weight s).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  unfold probe at mem
  split at mem
  · exact relay_no_initiate (s := {s with testing := none}) mem
  · exact emit_no_initiate (by simp) mem

private theorem follow_no_initiate {s : State Port} {e : Port} {l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (followBest s).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  unfold followBest at mem
  split at mem
  · exact mem
  · split at mem <;> exact emit_no_initiate (by simp) mem

private theorem reject_no_initiate {s : State Port} {p e : Port} {l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (rejectBasic s p).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  unfold rejectBasic at mem
  split at mem <;> exact mem

omit [DecidableEq Port] in
private theorem best_no_initiate {s : State Port} {p e : Port} {l f : Nat} {m : Mode} {w : Option Nat}
    (mem : (e,.initiate l f m) ∈ (updateBest s p w).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  unfold updateBest at mem
  split at mem <;> exact mem

private theorem connect_initiate_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {k l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (receiveConnect ports w s p k).outbox) :
    (e,.initiate l f m) ∈ s.outbox ∨ InitiateOrigin ports w s p (.connect k) e l f m := by
  unfold receiveConnect at mem
  dsimp only at mem
  split at mem
  · rename_i lower
    split at mem
    · exact Or.inl (wake_no_initiate mem)
    · rename_i coreName core
      split at mem
      · rename_i searching
        rcases emit_initiate_cases mem with old | ⟨rfl,tag⟩
        · exact Or.inl (wake_no_initiate old)
        · obtain ⟨rfl,rfl,rfl⟩ := Packet.initiate.inj tag
          have made := InitiateOrigin.absorb (ports := ports) (weight := w) (s := s) (p := e) lower core
          apply Or.inr
          simpa only [ite_eq_left searching] using made
      · rename_i settled
        rcases emit_initiate_cases mem with old | ⟨rfl,tag⟩
        · exact Or.inl (wake_no_initiate old)
        · obtain ⟨rfl,rfl,rfl⟩ := Packet.initiate.inj tag
          have made := InitiateOrigin.absorb (ports := ports) (weight := w) (s := s) (p := e) lower core
          apply Or.inr
          simpa only [ite_eq_right settled] using made
  · rename_i ready
    split at mem
    · exact Or.inl (wake_no_initiate mem)
    · rename_i marked
      rcases emit_initiate_cases mem with old | ⟨rfl,tag⟩
      · exact Or.inl (wake_no_initiate old)
      · obtain ⟨rfl,rfl,rfl⟩ := Packet.initiate.inj tag
        exact Or.inr (.announce (Nat.le_of_not_gt ready) marked)

private theorem forwarded_initiate_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {l f l' f' : Nat} {m m' : Mode}
    (mem : (e,.initiate l' f' m') ∈ (receiveInitiate ports w s p l f m).outbox) :
    (e,.initiate l' f' m') ∈ s.outbox ∨ InitiateOrigin ports w s p (.initiate l f m) e l' f' m' := by
  have broadcast (found : (e,Packet.initiate l' f' m') ∈ s.outbox ++
      ((ports.filter fun d => d != p && s.status d == .branch).map
        fun d => (d,Packet.initiate l f m))) :
      (e,.initiate l' f' m') ∈ s.outbox ∨ InitiateOrigin ports w s p (.initiate l f m) e l' f' m' := by
    rcases List.mem_append.mp found with old | fresh
    · exact Or.inl old
    · obtain ⟨d, occurred, equal⟩ := List.mem_map.mp fresh
      obtain ⟨port, packet⟩ := Prod.mk.inj equal
      obtain ⟨rfl,rfl,rfl⟩ := Packet.initiate.inj packet
      subst d
      obtain ⟨incident, conditions⟩ := List.mem_filter.mp occurred
      have flags : e ≠ p ∧ s.status e = .branch := by simpa using conditions
      exact Or.inr (.forward incident flags.2 flags.1)
  unfold receiveInitiate at mem
  dsimp only at mem
  split at mem
  · exact broadcast (probe_no_initiate mem)
  · exact broadcast mem

private theorem test_no_initiate {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {l k f : Nat} {tag : Option Nat} {m : Mode}
    (mem : (e,.initiate k f m) ∈ (receiveTest ports w s p l tag).outbox) :
    (e,.initiate k f m) ∈ s.outbox := by
  apply wake_no_initiate (ports := ports) (weight := w)
  unfold receiveTest at mem
  dsimp only at mem
  split at mem
  · exact mem
  · split at mem
    · exact emit_no_initiate (by simp) mem
    · split at mem
      · exact reject_no_initiate (probe_no_initiate mem)
      · exact reject_no_initiate (emit_no_initiate (by simp) mem)

private theorem report_no_initiate {s : State Port} {p e : Port} {v : Option Nat} {l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (receiveReport s p v).outbox) :
    (e,.initiate l f m) ∈ s.outbox := by
  unfold receiveReport at mem
  split at mem
  · exact best_no_initiate (s := {s with reportsDue := s.reportsDue - 1}) (relay_no_initiate mem)
  · split at mem
    · exact mem
    · split at mem
      · exact follow_no_initiate mem
      · split at mem <;> exact mem

theorem dispatch_initiate_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {packet : Packet} {l f : Nat} {m : Mode}
    (mem : (e,.initiate l f m) ∈ (dispatch ports w s p packet).outbox) :
    (e,.initiate l f m) ∈ s.outbox ∨ InitiateOrigin ports w s p packet e l f m := by
  cases packet with
  | connect => exact connect_initiate_origin mem
  | initiate => exact forwarded_initiate_origin mem
  | test => exact Or.inl (test_no_initiate mem)
  | accept => exact Or.inl (best_no_initiate (s := {s with testing := none}) (relay_no_initiate mem))
  | reject => exact Or.inl (reject_no_initiate (probe_no_initiate mem))
  | report => exact Or.inl (report_no_initiate mem)
  | changeRoot => exact Or.inl (follow_no_initiate mem)

variable [DecidableEq Node] {G : Links Node Port}

theorem queued_initiate_has_origin {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i e l f m}
    (mem : (e,.initiate l f m) ∈ (r.stateAt n (.inl i)).outbox) :
    ∃ j < n, ∃ t p packet rest, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (p,packet) :: rest ∧
      InitiateOrigin (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := rest}
        p packet e l f m :=
  pending_outbox_has_origin run n (fun _ => wake_no_initiate)
    (fun _ _ _ => dispatch_initiate_origin) mem

theorem sent_initiate_has_origin {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e l f m t}
    (event : r.events.get? n = some (.send e (.initiate l f m),t)) :
    ∃ j < n, ∃ s p packet rest, r.events.get? j = some (.internal (G.source e) (),s) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,packet) :: rest ∧
      InitiateOrigin (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest} p packet e l f m :=
  queued_initiate_has_origin run n (sent_packet_in_outbox run event)


end DistributedAlgorithms.GHS.Protocol

