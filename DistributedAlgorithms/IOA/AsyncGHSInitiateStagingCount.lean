import DistributedAlgorithms.IOA.AsyncGHSInstallationFiniteness
import DistributedAlgorithms.IOA.AsyncGHSInitiateLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]
variable {G : Links Node Port}

private def initiateAt (e : Port) (entry : Port × Packet) : Bool :=
  match entry.2 with
  | .initiate .. => entry.1 == e
  | _ => false

private def initiateCount (e : Port) (s : State Port) : Nat := s.outbox.countP (initiateAt e)

private theorem emit_initiate_count (s : State Port) (e p : Port) (m : Packet) :
    initiateCount e (emit s p m) = initiateCount e s + if initiateAt e (p,m) then 1 else 0 := by
  simp [initiateCount,emit]

private theorem relay_initiate_count (e : Port) (s : State Port) :
    initiateCount e (relayReport s) = initiateCount e s := by
  unfold relayReport
  split
  · split
    · rfl
    · rw [emit_initiate_count]
      rfl
  · rfl

private theorem probe_initiate_count (e : Port) (ports : List Port) (w : Port → Nat) (s : State Port) :
    initiateCount e (probe ports w s) = initiateCount e s := by
  unfold probe
  split
  · exact relay_initiate_count e _
  · rw [emit_initiate_count]
    rfl

private theorem wake_initiate_count (e : Port) (ports : List Port) (w : Port → Nat) (s : State Port) :
    initiateCount e (wake ports w s) = initiateCount e s := by
  unfold wake
  split
  · split
    · rfl
    · rw [emit_initiate_count]
      rfl
  · rfl

private theorem initiate_map_count_le_one (e : Port) {ports : List Port} (distinct : ports.Nodup)
    (l f : Nat) (mode : Mode) :
    (ports.map (fun q => (q,Packet.initiate l f mode))).countP (initiateAt e) ≤ 1 := by
  have count : (ports.map (fun q => (q,Packet.initiate l f mode))).countP (initiateAt e) =
      ports.count e := by
    induction ports with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.map_cons,List.countP_cons,initiateAt,List.count_cons]
      rw [ih distinct.of_cons]
      rfl
  rw [count]
  exact (List.nodup_iff_count_le_one.mp distinct) e

private theorem handle_initiate_count_bound {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} (packet : Packet) (distinct : ports.Nodup) (empty : s.outbox = []) :
    initiateCount e (dispatch ports w s p packet) ≤ 1 := by
  have noFresh (noOrigin : ∀ q l f mode, ¬ InitiateOrigin ports w s p packet q l f mode) :
      initiateCount e (dispatch ports w s p packet) = 0 := by
    apply List.countP_eq_zero.mpr
    intro entry mem
    obtain ⟨q,m⟩ := entry
    cases m with
    | initiate l f mode =>
      rcases dispatch_initiate_origin mem with old | fresh
      · simp [empty] at old
      · exact (noOrigin q l f mode fresh).elim
    | connect | test | accept | reject | report | changeRoot => simp [initiateAt]
  cases packet with
  | connect l =>
    change initiateCount e (receiveConnect ports w s p l) ≤ 1
    have awoken : initiateCount e (wake ports w s) = 0 := by
      rw [wake_initiate_count]
      simp [initiateCount,empty]
    have one (s' : State Port) (m : Packet) (zero : initiateCount e s' = 0) :
        initiateCount e (emit s' p m) ≤ 1 := by
      rw [emit_initiate_count,zero]
      split <;> simp
    unfold receiveConnect
    dsimp only
    split
    · split
      · rw [show initiateCount e (select (wake ports w s) p) = 0 from awoken]
        exact Nat.zero_le _
      · split <;> apply one <;> exact awoken
    · split
      · rw [show initiateCount e (defer (wake ports w s) p (.connect l)) = 0 from awoken]
        exact Nat.zero_le _
      · exact one _ _ awoken
  | initiate l f mode =>
    change initiateCount e (receiveInitiate ports w s p l f mode) ≤ 1
    have childDistinct : (ports.filter fun q => q != p && s.status q == .branch).Nodup :=
      distinct.filter _
    have counted := initiate_map_count_le_one e childDistinct l f mode
    unfold receiveInitiate
    dsimp only
    split
    · rw [probe_initiate_count]
      simpa [initiateCount,empty] using counted
    · simpa [initiateCount,empty] using counted
  | test | accept | reject | report | changeRoot =>
    rw [noFresh (by intro q l f mode impossible; cases impossible)]
    exact Nat.zero_le _

private theorem local_initiate_count_bound {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) {e : Port} (bound : initiateCount e s ≤ 1) :
    initiateCount e t ≤ 1 := by
  cases a with
  | respond _ impossible => exact impossible.elim
  | stop | receive => obtain ⟨_,rfl⟩ := step; exact bound
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact bound
    · rwa [wake_initiate_count]
  | send =>
    obtain ⟨_,_,tail,front,rfl⟩ := step
    change tail.countP (initiateAt e) ≤ 1
    simp only [initiateCount,front,List.countP_cons] at bound
    omega
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,empty,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,packet⟩ := entry
      simp only [handle,head]
      exact handle_initiate_count_bound (s := {s with inbox := tail}) packet (G.incident_nodup _) empty

variable [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}

private theorem initiate_count_at (run : r.IsExecution (network G)) (n : Nat) (i : Node) (e : Port) :
    initiateCount e (r.stateAt n (.inl i)) ≤ 1 := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initiateCount,initial]
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
        (run.2 _ _ _ event).2 (.inl i)
      rw [show r.stateAt (n+1) = t from by simp only [Path.stateAt,event]]
      unfold Participates at part
      split at part
      · rwa [part]
      · exact local_initiate_count_bound part ih

/-- A physical Initiate drains all staged Initiate occurrences for
its own port. Other ports can still have queued messages. -/
theorem initiate_send_drains_its_port (run : r.IsExecution (network G))
    {n p l f mode t} (sent : r.events.get? n = some (.send p (.initiate l f mode),t)) :
    ∀ k c m, (p,Packet.initiate k c m) ∉ (t (.inl (G.source p))).outbox := by
  intro k c m remains
  have part : Participates (process G (G.source p)) (r.stateAt n (.inl (G.source p)))
      (.send p (.initiate l f mode)) (t (.inl (G.source p))) :=
    (run.2 _ _ _ sent).2 (.inl (G.source p))
  have moved : localStep G (G.source p) (r.stateAt n (.inl (G.source p)))
      (.send p (.initiate l f mode)) (t (.inl (G.source p))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  obtain ⟨_,_,tail,front,after⟩ := moved
  have bound := initiate_count_at run n (G.source p) p
  simp only [initiateCount,front,List.countP_cons,initiateAt,beq_self_eq_true,ite_true] at bound
  rw [after] at remains
  have positive : 0 < tail.countP (initiateAt p) :=
    List.countP_pos_iff.mpr ⟨(p,.initiate k c m),remains,by simp [initiateAt]⟩
  omega

/-- No two physical Initiates on a port can share a staging step.
The later witness requires an Initiate still pending immediately
after the earlier send, contradicting the one-per-port queue bound. -/
theorem initiate_sends_with_common_staging_are_equal
    (run : r.IsExecution (network G)) {p j a b l f m l' f' m' t u}
    (beforeA : j < a) (beforeB : j < b)
    (sentA : r.events.get? a = some (.send p (.initiate l f m),t))
    (sentB : r.events.get? b = some (.send p (.initiate l' f' m'),u))
    (windowA : ∀ h, j < h → h ≤ a → (p,Packet.initiate l f m) ∈
      (r.stateAt h (.inl (G.source p))).outbox)
    (windowB : ∀ h, j < h → h ≤ b → (p,Packet.initiate l' f' m') ∈
      (r.stateAt h (.inl (G.source p))).outbox) : a = b := by
  rcases lt_trichotomy a b with earlier | equal | later
  · have next : r.stateAt (a+1) = t := by simp only [Path.stateAt,sentA]
    exact (initiate_send_drains_its_port run sentA _ _ _
      (next ▸ windowB (a+1) (beforeA.trans (Nat.lt_succ_self a)) earlier)).elim
  · exact equal
  · have next : r.stateAt (b+1) = u := by simp only [Path.stateAt,sentB]
    exact (initiate_send_drains_its_port run sentB _ _ _
      (next ▸ windowA (b+1) (beforeB.trans (Nat.lt_succ_self b)) later)).elim


end DistributedAlgorithms.GHS.Protocol

