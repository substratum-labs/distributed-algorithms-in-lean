import DistributedAlgorithms.IOA.AsyncGHSWakeSafety
import DistributedAlgorithms.IOA.Invariants

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

def ConnectSound (s : State Port) : Prop :=
  ∀ p l, (p, .connect l) ∈ s.outbox → s.status p = .branch

omit [DecidableEq Port] in
private theorem emit_sound {s : State Port} {e : Port} {p : Packet}
    (sound : ConnectSound s) (new : ∀ l, p = .connect l → s.status e = .branch) :
    ConnectSound (emit s e p) := by
  intro d l mem
  change (d, Packet.connect l) ∈ s.outbox ++ [(e, p)] at mem
  rcases List.mem_append.mp mem with earlier | last
  · exact sound d l earlier
  · obtain ⟨rfl, same⟩ := Prod.mk.inj (List.mem_singleton.mp last)
    exact new l same.symm

private theorem select_sound {s : State Port} {p : Port} (sound : ConnectSound s) :
    ConnectSound (select s p) :=
  fun e l mem => select_keeps s p e (sound e l mem)

private theorem reject_sound {s : State Port} {p : Port} (sound : ConnectSound s) :
    ConnectSound (rejectBasic s p) := by
  unfold rejectBasic
  split
  · intro e l mem
    have old : s.status e = .branch := sound e l mem
    have different : e ≠ p := by
      rintro rfl
      simp_all
    simp [different, old]
  · exact sound

private theorem wake_sound {ports : List Port} {weight : Port → Nat} {s : State Port}
    (sound : ConnectSound s) : ConnectSound (wake ports weight s) := by
  unfold wake
  split
  · split
    · exact sound
    · exact emit_sound (select_sound (p := _) (show ConnectSound
        {s with phase := .settled, level := 0, reportsDue := 0} from sound))
          (fun _ _ => by simp [select])
  · exact sound

omit [DecidableEq Port] in
private theorem relay_sound {s : State Port} (sound : ConnectSound s) :
    ConnectSound (relayReport s) := by
  unfold relayReport
  split
  · split
    · exact sound
    · exact emit_sound sound (by simp)
  · exact sound

omit [DecidableEq Port] in
private theorem probe_sound {ports : List Port} {weight : Port → Nat} {s : State Port}
    (sound : ConnectSound s) : ConnectSound (probe ports weight s) := by
  unfold probe
  split
  · exact relay_sound sound
  · exact emit_sound sound (by simp)

omit [DecidableEq Port] in
private theorem best_sound {s : State Port} {p : Port} {w : Option Nat}
    (sound : ConnectSound s) : ConnectSound (updateBest s p w) := by
  unfold updateBest
  split <;> exact sound

private theorem follow_sound {s : State Port} (sound : ConnectSound s) :
    ConnectSound (followBest s) := by
  unfold followBest
  split
  · exact sound
  · split
    · exact emit_sound sound (by simp)
    · exact emit_sound (select_sound sound) (fun _ _ => by simp [select])

private theorem connect_sound {ports : List Port} {weight : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} (sound : ConnectSound s) :
    ConnectSound (receiveConnect ports weight s p l) := by
  have awake := wake_sound (ports := ports) (weight := weight) sound
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact select_sound awake
    · split
      · exact emit_sound (show ConnectSound {select (wake ports weight s) p with
          reportsDue := (wake ports weight s).reportsDue + 1} from select_sound awake) (by simp)
      · exact emit_sound (select_sound awake) (by simp)
  · split
    · exact awake
    · exact emit_sound awake (by simp)

private theorem initiate_sound {ports : List Port} {weight : Port → Nat} {s : State Port}
    {p : Port} {l f : Nat} {m : Mode} (sound : ConnectSound s) :
    ConnectSound (receiveInitiate ports weight s p l f m) := by
  have broadcast (p l f m) (extra : List Port) (phase : Phase) (n : Nat) :
      ConnectSound {s with
        parent := some p
        level := l
        core := some f
        phase := phase
        bestHop := none
        bestWeight := none
        reportsDue := n
        outbox := s.outbox ++ extra.map (fun e => (e, .initiate l f m))} := by
    intro e k mem
    change (e, Packet.connect k) ∈ s.outbox ++ extra.map (fun d => (d, .initiate l f m)) at mem
    rcases List.mem_append.mp mem with prior | added
    · exact sound e k prior
    · obtain ⟨d, _, eq⟩ := List.mem_map.mp added
      cases congrArg Prod.snd eq
  unfold receiveInitiate
  dsimp only
  split
  · exact probe_sound (broadcast _ _ _ _ _ _ _)
  · exact broadcast _ _ _ _ _ _ _

private theorem test_sound {ports : List Port} {weight : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} {f : Option Nat} (sound : ConnectSound s) :
    ConnectSound (receiveTest ports weight s p l f) := by
  have awake := wake_sound (ports := ports) (weight := weight) sound
  unfold receiveTest
  dsimp only
  split
  · exact awake
  · split
    · exact emit_sound awake (by simp)
    · split
      · exact probe_sound (reject_sound awake)
      · exact emit_sound (reject_sound awake) (by simp)

private theorem report_sound {s : State Port} {p : Port} {w : Option Nat}
    (sound : ConnectSound s) : ConnectSound (receiveReport s p w) := by
  unfold receiveReport
  split
  · exact relay_sound (best_sound (show ConnectSound {s with reportsDue := s.reportsDue - 1}
      from sound))
  · split
    · exact sound
    · split
      · exact follow_sound sound
      · split <;> exact sound

private theorem handle_sound {ports : List Port} {weight : Port → Nat} {s : State Port}
    (sound : ConnectSound s) : ConnectSound (handle ports weight s) := by
  unfold handle
  split
  · exact sound
  · rename_i p m rest empty
    have popped : ConnectSound {s with inbox := rest} := sound
    cases m
    · exact connect_sound popped
    · exact initiate_sound popped
    · exact test_sound popped
    · exact relay_sound (best_sound (show ConnectSound {s with inbox := rest, testing := none}
        from sound))
    · exact probe_sound (reject_sound popped)
    · exact report_sound popped
    · exact follow_sound popped

variable {G : Links Node Port}

theorem local_connect_sound {i : Node} {s t : State Port} {a : Action Node Port}
    (step : localStep G i s a t) (sound : ConnectSound s) : ConnectSound t := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_, rfl⟩ := step
    unfold wakeInput
    split
    · exact sound
    · exact wake_sound sound
  | stop | receive =>
    obtain ⟨_, rfl⟩ := step
    exact sound
  | internal j x =>
    cases x
    obtain ⟨_, _, _, _, _, rfl⟩ := step
    exact handle_sound sound
  | send =>
    obtain ⟨_, _, _, old, rfl⟩ := step
    intro e l mem
    exact sound e l (old ▸ List.mem_cons_of_mem _ mem)

variable [DecidableEq Node]

theorem network_connect_sound :
    (network G).IsInvariant (fun s => ∀ i, ConnectSound (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have eq : s (.inl i) = initial := init (.inl i)
    rw [eq]
    simp [ConnectSound, initial]
  · intro s a t _ before step i
    have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]
      exact before i
    · exact local_connect_sound part (before i)

/-- Every physical Connect send comes from a port already selected by its sender. -/
theorem sent_connect_has_branch {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n p l t}
    (actual : r.events.get? n = some (.send p (.connect l), t)) :
    (r.stateAt n (.inl (G.source p))).status p = .branch := by
  let i := G.source p
  have part : Participates (process G i) (r.stateAt n (.inl i))
      (.send p (.connect l)) (t (.inl i)) := (run.2 _ _ _ actual).2 (.inl i)
  have before : ConnectSound (r.stateAt n (.inl i)) :=
    (network_connect_sound.stateAt run n) i
  have localMove : localStep G i (r.stateAt n (.inl i))
      (.send p (.connect l)) (t (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control, i] using part
  obtain ⟨_, _, _, front, _⟩ := localMove
  exact before p l (front ▸ List.mem_cons_self ..)

/-- A Connect delivery witnesses a prior branch selection at the other
endpoint. The branch is still present at the delivery boundary. -/
theorem received_connect_has_remote_branch {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n p l t}
    (actual : r.events.get? n = some (.receive p (.connect l), t)) :
    HasBranch (r.stateAt n) (G.source p) p := by
  obtain ⟨k, earlier, u, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r p run actual
  exact branch_persists run.2 earlier.le (sent_connect_has_branch run sent)


end DistributedAlgorithms.GHS.Protocol

