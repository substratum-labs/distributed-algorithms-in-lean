import DistributedAlgorithms.IOA.AsyncGHSOutboxOrigin
import DistributedAlgorithms.IOA.Invariants

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

/-- A locally generated Test selects a minimum-weight Basic port in the
handler's actual selection snapshot. -/
def LeastBasic (ports : List Port) (w : Port → Nat) (s : State Port) (e : Port) : Prop :=
  e ∈ ports ∧ s.status e = .basic ∧
    ∀ d ∈ ports, s.status d = .basic → w e ≤ w d

/-- The three handler branches that run the outgoing-edge probe procedure. -/
inductive ProbeOrigin (ports : List Port) (w : Port → Nat) (s : State Port) :
    Port → Packet → Port → Nat → Option Nat → Prop
  | initiate {p e l f} (selected : LeastBasic ports w s e) :
      ProbeOrigin ports w s p (.initiate l f .searching) e l (some f)
  | reject {p e} (selected : LeastBasic ports w (rejectBasic s p) e) :
      ProbeOrigin ports w s p .reject e s.level s.core
  | crossed {p e l f}
      (ready : l ≤ (wake ports w s).level)
      (same : f = (wake ports w s).core)
      (pending : (wake ports w s).testing = some p)
      (selected : LeastBasic ports w (rejectBasic (wake ports w s) p) e) :
      ProbeOrigin ports w s p (.test l f) e (wake ports w s).level (wake ports w s).core

omit [DecidableEq Port] in
private theorem emit_test_cases {s : State Port} {p e : Port} {m : Packet} {l : Nat}
    {f : Option Nat} (mem : (e, .test l f) ∈ (emit s p m).outbox) :
    (e, .test l f) ∈ s.outbox ∨ (e = p ∧ m = .test l f) := by
  change (e, Packet.test l f) ∈ s.outbox ++ [(p, m)] at mem
  rcases List.mem_append.mp mem with earlier | fresh
  · exact Or.inl earlier
  · obtain ⟨here, packet⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
    exact Or.inr ⟨here, packet.symm⟩

omit [DecidableEq Port] in
private theorem relay_no_test {s : State Port} {e : Port} {l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (relayReport s).outbox) :
    (e, .test l f) ∈ s.outbox := by
  unfold relayReport at mem
  split at mem
  · split at mem
    · exact mem
    · rcases emit_test_cases mem with previous | ⟨_, impossible⟩
      · exact previous
      · cases impossible
  · exact mem

theorem wake_no_test {ports : List Port} {w : Port → Nat} {s : State Port}
    {e : Port} {l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (wake ports w s).outbox) :
    (e, .test l f) ∈ s.outbox := by
  unfold wake at mem
  split at mem
  · split at mem
    · exact mem
    · rcases emit_test_cases mem with previous | ⟨_, impossible⟩
      · exact previous
      · cases impossible
  · exact mem

omit [DecidableEq Port] in
private theorem probe_test_cases {ports : List Port} {w : Port → Nat} {s : State Port}
    {e : Port} {l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (probe ports w s).outbox) :
    (e, .test l f) ∈ s.outbox ∨
      (LeastBasic ports w s e ∧ l = s.level ∧ f = s.core) := by
  unfold probe at mem
  split at mem
  · exact Or.inl (relay_no_test (s := {s with testing := none}) mem)
  · rename_i p picked
    rcases emit_test_cases mem with previous | ⟨rfl, packet⟩
    · exact Or.inl previous
    · obtain ⟨rfl, rfl⟩ := Packet.test.inj packet
      obtain ⟨member, min⟩ := least_spec w picked
      obtain ⟨incident, basic⟩ := List.mem_filter.mp member
      refine Or.inr ⟨⟨incident, by simpa using basic, ?_⟩, rfl, rfl⟩
      intro d hd hbasic
      exact min d (List.mem_filter.mpr ⟨hd, by simp [hbasic]⟩)

private theorem reject_outbox (s : State Port) (p : Port) :
    (rejectBasic s p).outbox = s.outbox := by
  unfold rejectBasic
  split <;> rfl

private theorem reject_tags (s : State Port) (p : Port) :
    (rejectBasic s p).level = s.level ∧ (rejectBasic s p).core = s.core := by
  unfold rejectBasic
  split <;> exact ⟨rfl, rfl⟩

private theorem follow_no_test {s : State Port} {e : Port} {l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (followBest s).outbox) :
    (e, .test l f) ∈ s.outbox := by
  unfold followBest at mem
  split at mem
  · exact mem
  · split at mem <;>
      rcases emit_test_cases mem with previous | ⟨_, impossible⟩ <;>
      first | exact previous | cases impossible

omit [DecidableEq Port] in
private theorem best_outbox (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).outbox = s.outbox := by
  unfold updateBest
  split <;> rfl

private theorem connect_no_test {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {level l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (receiveConnect ports w s p level).outbox) :
    (e, .test l f) ∈ s.outbox := by
  apply wake_no_test (ports := ports) (w := w)
  unfold receiveConnect at mem
  dsimp only at mem
  split at mem
  · split at mem
    · exact mem
    · split at mem <;>
        rcases emit_test_cases mem with previous | ⟨_, impossible⟩ <;>
        first | exact previous | cases impossible
  · split at mem
    · exact mem
    · rcases emit_test_cases mem with previous | ⟨_, impossible⟩
      · exact previous
      · cases impossible

private theorem initiate_test_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {level core l : Nat} {mode : Mode} {f : Option Nat}
    (mem : (e, .test l f) ∈ (receiveInitiate ports w s p level core mode).outbox) :
    (e, .test l f) ∈ s.outbox ∨ ProbeOrigin ports w s p (.initiate level core mode) e l f := by
  have broadcast {children : List Port}
      (found : (e, Packet.test l f) ∈ s.outbox ++
        children.map (fun d => (d, .initiate level core mode))) :
      (e, .test l f) ∈ s.outbox := by
    rcases List.mem_append.mp found with old | forwarded
    · exact old
    · obtain ⟨d, _, same⟩ := List.mem_map.mp forwarded
      have impossible := congrArg Prod.snd same
      cases impossible
  unfold receiveInitiate at mem
  dsimp only at mem
  split at mem
  · rename_i searching
    rcases probe_test_cases mem with previous | ⟨selected, sameLevel, sameCore⟩
    · exact Or.inl (broadcast previous)
    · subst mode
      cases sameLevel
      cases sameCore
      exact Or.inr (.initiate selected)
  · exact Or.inl (broadcast mem)

private theorem receive_test_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {level l : Nat} {core f : Option Nat}
    (mem : (e, .test l f) ∈ (receiveTest ports w s p level core).outbox) :
    (e, .test l f) ∈ s.outbox ∨ ProbeOrigin ports w s p (.test level core) e l f := by
  unfold receiveTest at mem
  dsimp only at mem
  split at mem
  · exact Or.inl (wake_no_test mem)
  · rename_i ready
    split at mem
    · rcases emit_test_cases mem with previous | ⟨_, impossible⟩
      · exact Or.inl (wake_no_test previous)
      · cases impossible
    · rename_i same
      split at mem
      · rename_i pending
        rcases probe_test_cases mem with previous | ⟨selected, sameLevel, sameCore⟩
        · exact Or.inl (wake_no_test ((reject_outbox (wake ports w s) p) ▸ previous))
        · rw [(reject_tags (wake ports w s) p).1] at sameLevel
          rw [(reject_tags (wake ports w s) p).2] at sameCore
          cases sameLevel
          cases sameCore
          exact Or.inr (.crossed (Nat.le_of_not_gt ready) (Classical.not_not.mp same)
            pending selected)
      · rcases emit_test_cases mem with previous | ⟨_, impossible⟩
        · exact Or.inl (wake_no_test ((reject_outbox (wake ports w s) p) ▸ previous))
        · cases impossible

private theorem report_no_test {s : State Port} {p e : Port} {w f : Option Nat} {l : Nat}
    (mem : (e, .test l f) ∈ (receiveReport s p w).outbox) :
    (e, .test l f) ∈ s.outbox := by
  unfold receiveReport at mem
  split at mem
  · simpa only [best_outbox] using relay_no_test mem
  · split at mem
    · exact mem
    · split at mem
      · exact follow_no_test mem
      · split at mem <;> exact mem

theorem dispatch_test_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {m : Packet} {l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (dispatch ports w s p m).outbox) :
    (e, .test l f) ∈ s.outbox ∨ ProbeOrigin ports w s p m e l f := by
  cases m with
  | connect => exact Or.inl (connect_no_test mem)
  | initiate => exact initiate_test_origin mem
  | test => exact receive_test_origin mem
  | accept => exact Or.inl (by simpa only [best_outbox] using relay_no_test mem)
  | reject =>
    rcases probe_test_cases mem with previous | ⟨selected, sameLevel, sameCore⟩
    · exact Or.inl (reject_outbox s p ▸ previous)
    · have level : l = s.level := by
        unfold rejectBasic at sameLevel
        split at sameLevel <;> exact sameLevel
      have core : f = s.core := by
        unfold rejectBasic at sameCore
        split at sameCore <;> exact sameCore
      cases level
      cases core
      exact Or.inr (.reject selected)
  | report => exact Or.inl (report_no_test mem)
  | changeRoot => exact Or.inl (follow_no_test mem)

variable {G : Links Node Port}

variable [DecidableEq Node]

/-- Trace a pending Test to an earlier actual handler event with the exact
input packet and the quantified least-Basic-edge certificate. -/
theorem pending_test_has_probe_origin {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i e l f}
    (mem : (e, .test l f) ∈ (r.stateAt n (.inl i)).outbox) :
    ∃ j < n, ∃ t p m rest, r.events.get? j = some (.internal i (), t) ∧
      (r.stateAt j (.inl i)).inbox = (p,m) :: rest ∧
      ProbeOrigin (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := rest}
        p m e l f := by
  exact pending_outbox_has_origin run n (fun _ => wake_no_test)
    (fun _ _ _ => dispatch_test_origin) mem

theorem sent_test_has_probe_origin {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e l f t}
    (event : r.events.get? n = some (.send e (.test l f), t)) :
    ∃ j < n, ∃ s p m rest, r.events.get? j = some (.internal (G.source e) (), s) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,m) :: rest ∧
      ProbeOrigin (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest} p m e l f := by
  exact pending_test_has_probe_origin run n (sent_packet_in_outbox run event)

private theorem wake_testing (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).testing = s.testing := by
  unfold wake
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem new_probe_sets_slot {ports : List Port} {w : Port → Nat} {s : State Port}
    {e : Port} {l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (probe ports w s).outbox)
    (fresh : (e, .test l f) ∉ s.outbox) :
    (probe ports w s).testing = some e := by
  unfold probe at mem ⊢
  split at mem
  · exact False.elim (fresh (relay_no_test (s := {s with testing := none}) mem))
  · rename_i p selection
    rcases emit_test_cases mem with old | ⟨rfl, _⟩
    · exact False.elim (fresh old)
    · rfl

/-- A freshly staged Test sets the single outstanding-test slot. -/
theorem dispatch_new_test_sets_slot {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {m : Packet} {l : Nat} {f : Option Nat}
    (mem : (e, .test l f) ∈ (dispatch ports w s p m).outbox)
    (fresh : (e, .test l f) ∉ s.outbox) :
    (dispatch ports w s p m).testing = some e := by
  rcases dispatch_test_origin mem with old | made
  · exact False.elim (fresh old)
  cases made with
  | initiate =>
    change (e, Packet.test _ _) ∈ (receiveInitiate ports w s _ _ _ .searching).outbox at mem
    change (receiveInitiate ports w s _ _ _ .searching).testing = some e
    simp only [receiveInitiate, ↓reduceIte] at mem ⊢
    refine new_probe_sets_slot mem ?_
    intro earlier
    rcases List.mem_append.mp earlier with old | forwarded
    · exact fresh old
    · obtain ⟨_, _, same⟩ := List.mem_map.mp forwarded
      cases congrArg Prod.snd same
  | reject =>
    exact new_probe_sets_slot mem (fun old => fresh (reject_outbox s p ▸ old))
  | crossed ready same pending _ =>
    simp only [dispatch, receiveTest, Nat.not_lt.mpr ready, same, ne_eq, not_true_eq_false,
      pending, ↓reduceIte] at mem ⊢
    refine new_probe_sets_slot mem ?_
    intro old
    exact fresh (wake_no_test (reject_outbox (wake ports w s) p ▸ old))

/-- Every Test waiting to be sent occupies the local test slot. This
invariant refers to the outbox, before the packet travels to its peer. -/
def QueuedTestSlot (s : State Port) : Prop :=
  ∀ e l f, (e, .test l f) ∈ s.outbox → s.testing = some e

omit [DecidableEq Node] in
private theorem local_queued_test_slot {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (prior : QueuedTestSlot s) : QueuedTestSlot t := by
  intro e l f mem
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_, rfl⟩ := step
    unfold wakeInput at mem ⊢
    split at mem
    · rename_i stopped
      rw [ite_eq_left stopped]
      exact prior e l f mem
    · rename_i running
      rw [ite_eq_right running, wake_testing]
      exact prior e l f (wake_no_test mem)
  | stop | receive =>
    obtain ⟨_, rfl⟩ := step
    exact prior e l f mem
  | send =>
    obtain ⟨_, _, _, front, rfl⟩ := step
    exact prior e l f (front ▸ List.mem_cons_of_mem _ mem)
  | internal j x =>
    cases x
    obtain ⟨rfl, _, _, nonempty, empty, rfl⟩ := step
    cases h : s.inbox with
    | nil => exact False.elim (nonempty h)
    | cons entry rest =>
      obtain ⟨p,m⟩ := entry
      simp only [handle, h] at mem ⊢
      exact dispatch_new_test_sets_slot mem (by simp [empty])

theorem queued_test_slot_invariant :
    (network G).IsInvariant (fun s => ∀ i, QueuedTestSlot (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have same : s (.inl i) = initial := init (.inl i)
    rw [same]
    simp [QueuedTestSlot, initial]
  · intro s a t _ before step i
    have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]
      exact before i
    · exact local_queued_test_slot part (before i)

/-- The actual physical Test leaves on the port in the originating process's
live slot at that send boundary. -/
theorem sent_test_matches_slot {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e l f t}
    (event : r.events.get? n = some (.send e (.test l f), t)) :
    (r.stateAt n (.inl (G.source e))).testing = some e :=
  (queued_test_slot_invariant.stateAt run n) (G.source e) e l f
    (sent_packet_in_outbox run event)

/-- Physical transmission, delivery, stop and spontaneous wake do not
reassign the outstanding test. Only local inbox service can change it. -/
theorem network_testing_unchanged {s t : Config Node Port} {a : Action Node Port} {i : Node}
    (step : (network G).step s a t) (different : a ≠ .internal i ()) :
    (t (.inl i)).testing = (s (.inl i)).testing := by
  have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
  · cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_, after⟩ := part
      rw [after]
      by_cases stopped : (s (.inl i)).stopped = true
      · simp [wakeInput, stopped]
      · simpa [wakeInput, stopped] using
          wake_testing (G.incident i) G.weight (s (.inl i))
    | stop | receive =>
      obtain ⟨_, after⟩ := part
      rw [after]
    | send =>
      obtain ⟨_, _, _, _, after⟩ := part
      rw [after]
    | internal j x =>
      cases x
      obtain ⟨rfl, _⟩ := part
      exact False.elim (different rfl)

theorem testing_preserved_without_service {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {i m n} (earlier : m ≤ n)
    (quiet : ∀ k, m ≤ k → k < n → ∀ t, r.events.get? k ≠ some (.internal i (),t)) :
    (r.stateAt n (.inl i)).testing = (r.stateAt m (.inl i)).testing := by
  induction earlier with
  | refl => rfl
  | @step k mk ih =>
    have prior := ih (fun j low high => quiet j low (high.trans (Nat.lt_succ_self _)))
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt, event] using prior
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have different : a ≠ .internal i () := by
        rintro rfl
        exact quiet k mk (Nat.lt_succ_self _) t event
      have unchanged := network_testing_unchanged (run k a t event) different
      simpa only [Path.stateAt, event] using unchanged.trans prior

theorem testing_change_between {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {i m n} (earlier : m ≤ n)
    (mismatch : (r.stateAt n (.inl i)).testing ≠ (r.stateAt m (.inl i)).testing) :
    ∃ k, m ≤ k ∧ k < n ∧ ∃ t, r.events.get? k = some (.internal i (),t) ∧
      (t (.inl i)).testing ≠ (r.stateAt k (.inl i)).testing := by
  induction earlier with
  | refl => exact False.elim (mismatch rfl)
  | @step k mk ih =>
    by_cases same : (r.stateAt (k+1) (.inl i)).testing = (r.stateAt k (.inl i)).testing
    · obtain ⟨j, low, high, witness⟩ := ih (fun eq => mismatch (same.trans eq))
      exact ⟨j, low, high.trans (Nat.lt_succ_self _), witness⟩
    · cases event : r.events.get? k with
      | none => exact False.elim (same (by simp only [Path.stateAt, event]))
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have changed : (t (.inl i)).testing ≠ (r.stateAt k (.inl i)).testing := by
          simpa only [Path.stateAt, event] using same
        have handler : a = .internal i () := by
          by_contra different
          exact changed (network_testing_unchanged (run k a t event) different)
        exact ⟨k, mk, Nat.lt_succ_self _, t, handler ▸ event, changed⟩


end DistributedAlgorithms.GHS.Protocol

