import DistributedAlgorithms.IOA.AsyncHSTime
import Mathlib.Data.Nat.Log

/-! FIFO wire delivery deadline, phase-advance deadline, and tight `Nat.clog 2 n`
linear hop-count bound for asynchronous Hirschberg–Sinclair (§15.1.2). -/
namespace DistributedAlgorithms.AsyncHS

open IOA
open HS (Side Packet)
open scoped NNReal

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}
variable {r : Path (Config n) (Act n)} {time : Nat → ℝ≥0}
variable {bound : (tasks uid).Task → Option Duration}

private theorem hs_delivery_member_iff' (e : Edge n) (a : Act n) :
    (tasks uid).member (hsDeliveryTask uid e) a ↔ ∃ m, a = .receive e m := by
  constructor
  · intro member
    change ∃ m, PointToPoint.port e a = some (.receive,m) at member
    obtain ⟨m,decoded⟩ := member
    cases a <;> simp [PointToPoint.port] at decoded
    rename_i f msg
    by_cases eq : f = e
    · subst eq
      exact ⟨msg,rfl⟩
    · simp [eq] at decoded
  · rintro ⟨m,rfl⟩
    change ∃ m', PointToPoint.port e (.receive e m) = some (.receive,m')
    exact ⟨m,by simp [PointToPoint.port]⟩

private theorem hs_delivery_enabled' {s : Config n} {e : Edge n} (nonempty : queue s e ≠ []) :
    (tasks uid).Enabled (hsDeliveryTask uid e) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid))
    s (.inr e) ()).2
  exact (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port e) (.receive e)
    (fun m => by simp [PointToPoint.port]) _).2 nonempty

private theorem hs_wire_step_cases (run : r.IsExecution (network uid))
    {e : Edge n} {j : Nat} {a : Act n} {t : Config n}
    (event : r.events.get? j = some (a,t)) :
    (queue t e = queue (r.stateAt j) e) ∨
    (∃ m, a = .send e m ∧ queue t e = queue (r.stateAt j) e ++ [m]) ∨
    (∃ m tail, a = .receive e m ∧ queue (r.stateAt j) e = m :: tail ∧ queue t e = tail) := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act n))
      (r.stateAt j (.inr e)) a (t (.inr e)) := (run.2 j a t event).2 (.inr e)
  cases a with
  | send f m =>
    by_cases same : f = e
    · subst same
      have step : queue t f = queue (r.stateAt j) f ++ [m] := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel] using part
      exact Or.inr (Or.inl ⟨m,rfl,step⟩)
    · have keep : queue t e = queue (r.stateAt j) e := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
      exact Or.inl keep
  | receive f m =>
    by_cases same : f = e
    · subst same
      have step : queue (r.stateAt j) f = m :: queue t f := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel] using part
      exact Or.inr (Or.inr ⟨m,queue t f,rfl,step,rfl⟩)
    · have keep : queue t e = queue (r.stateAt j) e := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
      exact Or.inl keep
  | invoke _ x => exact x.elim
  | stop _ | internal _ _ | respond _ _ =>
    have keep : queue t e = queue (r.stateAt j) e := by
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port] using part
    exact Or.inl keep

private theorem hs_wire_prefix_until_receive (run : r.IsExecution (network uid))
    {e : Edge n} {first last : Nat} (ordered : first ≤ last)
    (quiet : ∀ j, first ≤ j → j < last → ¬ ∃ m t, r.events.get? j = some (.receive e m,t)) :
    ∃ extra, queue (r.stateAt last) e = queue (r.stateAt first) e ++ extra := by
  induction ordered with
  | refl => exact ⟨[],by simp⟩
  | @step j before ih =>
    obtain ⟨extra,hEq⟩ := ih (fun k fk kj => quiet k fk (Nat.lt_succ_of_lt kj))
    cases ev : r.events.get? j with
    | none => exact ⟨extra,by simpa only [Path.stateAt,ev] using hEq⟩
    | some pair =>
      obtain ⟨a,t⟩ := pair
      simp only [Path.stateAt,ev]
      rcases hs_wire_step_cases (e := e) run ev with keep | ⟨m,_,app⟩ | ⟨m,_,rfl,_,_⟩
      · exact ⟨extra,keep.trans hEq⟩
      · exact ⟨extra ++ [m],by rw [app,hEq,List.append_assoc]⟩
      · exact (quiet j before (Nat.lt_succ_self j) ⟨m,t,ev⟩).elim

/-- Under an admissible clock with wire delivery cap `d` on
`hsDeliveryTask uid e`, the head packet `m` of `queue (r.stateAt k) e`
is delivered at some `j ≥ k` with `time (j+1) ≤ time k + d.val`,
leaving `tail ++ extra` on the wire. -/
theorem hs_wire_head_delivery_deadline (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    {k : Nat} {e : Edge n} {m : Packet} {tail} {d : Duration}
    (cap : bound (hsDeliveryTask uid e) = some d)
    (head : queue (r.stateAt k) e = m :: tail) :
    ∃ j ≥ k, ∃ t extra, r.events.get? j = some (.receive e m,t) ∧
      time (j+1) ≤ time k + d.val ∧
      queue (r.stateAt (j+1)) e = tail ++ extra := by
  obtain ⟨j,kj,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (hs_delivery_enabled' (s := r.stateAt k) (by simp [head]))
  have noEarlier : ∀ h, k ≤ h → h < j → ¬ ∃ msg u, r.events.get? h = some (.receive e msg,u) := by
    rintro h kh hj ⟨msg,u,ev⟩
    exact first h kh hj ⟨.receive e msg,u,ev,Or.inl ((hs_delivery_member_iff' e _).2 ⟨msg,rfl⟩)⟩
  obtain ⟨extra,hPref⟩ := hs_wire_prefix_until_receive run kj noEarlier
  rw [head] at hPref
  have belongs : (tasks uid).member (hsDeliveryTask uid e) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra notRecv
      have nonEmptyPost : queue t e ≠ [] := by
        rcases hs_wire_step_cases (e := e) run hit with keep | ⟨msg,_,app⟩ | ⟨msg,_,rfl,_,_⟩
        · rw [keep,hPref]; simp
        · rw [app,hPref]; simp
        · exact (notRecv ((hs_delivery_member_iff' e _).2 ⟨msg,rfl⟩)).elim
      exact disabled (hs_delivery_enabled' nonEmptyPost)
  obtain ⟨msg,rfl⟩ := (hs_delivery_member_iff' e a).1 belongs
  have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act n))
      (r.stateAt j (.inr e)) (.receive e msg) (t (.inr e)) :=
    (run.2 j (.receive e msg) t hit).2 (.inr e)
  have step : queue (r.stateAt j) e = msg :: queue t e := by
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
      SerialFIFO.channel] using part
  rw [hPref] at step
  have parts := List.cons.inj step
  have eqM : msg = m := parts.1.symm
  subst eqM
  have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
  exact ⟨j,kj,t,extra,hit,due,by simpa [hPost] using parts.2.symm⟩

private theorem hs_advance_member_iff' (i : Fin n) (a : Act n) :
    (tasks uid).member (hsAdvanceTask uid i) a ↔ a = .internal i () := by
  constructor
  · intro member
    change (processTasks uid i).member .advancePhase a at member
    cases a with
    | internal j x =>
      cases x
      obtain ⟨rfl,_⟩ := member
      rfl
    | invoke _ x => exact x.elim
    | send _ _ | respond _ _ => exact nomatch member.2
    | receive _ _ | stop _ => cases member
  · rintro rfl
    change (processTasks uid i).member .advancePhase (.internal i ())
    exact ⟨rfl,rfl⟩

private theorem hs_advance_enabled' {s : Config n} {i : Fin n}
    (running : (node s i).stopped = false) (isReady : ready (node s i)) :
    (tasks uid).Enabled (hsAdvanceTask uid i) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid))
    s (.inl i) .advancePhase).2
  exact ⟨.internal i (),nextPhase (uid i) (node s i),⟨rfl,rfl⟩,rfl,running,isReady,rfl⟩

private theorem hs_ready_or_elected_step {s t : Config n} {a : Act n} {i : Fin n}
    (step : (network uid).step s a t) (neAdv : a ≠ .internal i ())
    (isReady : ready (node s i)) :
    ready (node t i) ∨ (node t i).search.elected = true := by
  have part := node_step step i
  unfold Participates at part
  split at part
  · exact Or.inl (by rw [part]; exact isReady)
  · cases a with
    | invoke _ x => exact x.elim
    | stop _ => obtain ⟨_,hPost⟩ := part; rw [hPost]; exact Or.inl isReady
    | send _ _ => obtain ⟨_,_,_,_,hPost⟩ := part; rw [hPost]; exact Or.inl isReady
    | respond _ _ => obtain ⟨_,_,_,_,hPost⟩ := part; rw [hPost]; exact Or.inl isReady
    | internal l x =>
      cases x
      obtain ⟨rfl,_⟩ := part
      exact (neAdv rfl).elim
    | receive _ msg =>
      obtain ⟨_,hPost⟩ := part
      rw [hPost]
      unfold incoming
      split
      · exact Or.inl isReady
      · obtain ⟨lAck,rAck,notEl⟩ := isReady
        cases msg with
        | out id phase dir rem =>
          dsimp [HS.receive]
          split
          · exact Or.inr rfl
          · split
            · exact Or.inl ⟨lAck,rAck,notEl⟩
            · split <;> exact Or.inl ⟨lAck,rAck,notEl⟩
        | reply id phase side =>
          dsimp [HS.receive]
          split
          · split
            · cases side <;> exact Or.inl ⟨by simp [lAck],by simp [rAck],notEl⟩
            · exact Or.inl ⟨lAck,rAck,notEl⟩
          · exact Or.inl ⟨lAck,rAck,notEl⟩

/-- Under an admissible clock with advance cap `ell` on `hsAdvanceTask uid i`,
a live ready node `i` either executes `.internal i ()` or becomes elected
at some `j ≥ k` with `time (j+1) ≤ time k + ell.val`. -/
theorem hs_advance_or_elected_deadline (run : r.IsExecution (network uid))
    (clock : r.Admissible (tasks uid) bound time)
    {k : Nat} {i : Fin n} {ell : Duration}
    (cap : bound (hsAdvanceTask uid i) = some ell)
    (live : ∀ h ≥ k, (node (r.stateAt h) i).stopped = false)
    (isReady : ready (node (r.stateAt k) i)) :
    ∃ j ≥ k, time (j+1) ≤ time k + ell.val ∧
      ((∃ t, r.events.get? j = some (.internal i (),t)) ∨
        (node (r.stateAt (j+1)) i).search.elected = true) := by
  obtain ⟨j,kj,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (hs_advance_enabled' (live k le_rfl) isReady)
  have noEarlier : ∀ h, k ≤ h → h < j → ¬ ∃ u, r.events.get? h = some (.internal i (),u) := by
    rintro h kh hj ⟨u,ev⟩
    exact first h kh hj ⟨.internal i (),u,ev,Or.inl ((hs_advance_member_iff' i _).2 rfl)⟩
  have persists : ∀ h, k ≤ h → h ≤ j →
      ready (node (r.stateAt h) i) ∨ ∃ m, k ≤ m ∧ m < h ∧ (node (r.stateAt (m+1)) i).search.elected = true := by
    intro h kh hj
    induction kh with
    | refl => exact Or.inl isReady
    | @step m km ih =>
      rcases ih (Nat.le_of_succ_le hj) with readyM | ⟨m0,km0,m0m,el0⟩
      · cases ev : r.events.get? m with
        | none => exact Or.inl (by simpa only [Path.stateAt,ev] using readyM)
        | some pair =>
          obtain ⟨act,u⟩ := pair
          have neAdv : act ≠ .internal i () := fun eq =>
            noEarlier m km (Nat.lt_of_succ_le hj) ⟨u,eq ▸ ev⟩
          rcases hs_ready_or_elected_step (run.2 m act u ev) neAdv readyM with rNext | elNext
          · exact Or.inl (by simpa only [Path.stateAt,ev] using rNext)
          · exact Or.inr ⟨m,km,Nat.lt_succ_self m,by simpa only [Path.stateAt,ev] using elNext⟩
      · exact Or.inr ⟨m0,km0,m0m.trans (Nat.lt_succ_self m),el0⟩
  rcases persists j kj le_rfl with readyJ | ⟨m0,km0,m0j,el0⟩
  · rcases closed with actual | disabled
    · have eqAdv : a = .internal i () := (hs_advance_member_iff' i a).1 actual
      subst eqAdv
      exact ⟨j,kj,due,Or.inl ⟨t,hit⟩⟩
    · by_cases isAdv : a = .internal i ()
      · subst isAdv
        exact ⟨j,kj,due,Or.inl ⟨t,hit⟩⟩
      · rcases hs_ready_or_elected_step (run.2 j a t hit) isAdv readyJ with rPost | elPost
        · have livePost : (node t i).stopped = false := by
            have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
            rw [← hPost]
            exact live (j+1) (kj.trans (Nat.le_succ j))
          exact (disabled (hs_advance_enabled' livePost rPost)).elim
        · have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
          exact ⟨j,kj,due,Or.inr (hPost ▸ elPost)⟩
  · refine ⟨m0,km0,?_,Or.inr el0⟩
    have hLe : m0 + 1 ≤ j + 1 := Nat.succ_le_succ m0j.le
    exact (clock.mono hLe).trans due

/-- Tight §15.1.2 hop-count bound along the maximum-UID node's trajectory:
across all short phases `k < Nat.clog 2 n` (outbound + return = `2 ^ (k + 1)`
hops per side) plus the final `n`-hop lap in phase `Nat.clog 2 n`, the
total per-side hop count is at most `5 * n` (specifically `< 5 * n`). -/
theorem hs_top_per_side_hops_le_five_n (n : Nat) :
    (Finset.range (Nat.clog 2 n)).sum (fun k => 2 ^ (k + 1)) + n ≤ 5 * n := by
  have geom : ∀ m : Nat, (Finset.range m).sum (fun k => 2 ^ (k + 1)) + 2 = 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
        rw [Finset.sum_range_succ]
        have hPow : 2 ^ (m' + 1 + 1) = 2 ^ (m' + 1) + 2 ^ (m' + 1) := by
          rw [pow_succ]; omega
        omega
  have hG := geom (Nat.clog 2 n)
  cases hn : n with
  | zero => simp
  | succ n' =>
      cases n' with
      | zero => simp
      | succ n'' =>
          have hLt : 1 < n'' + 1 + 1 := by omega
          have hClogPos : 0 < Nat.clog 2 (n'' + 1 + 1) := Nat.clog_pos (by omega) hLt
          have hPrevLt : 2 ^ (Nat.clog 2 (n'' + 1 + 1) - 1) < n'' + 1 + 1 :=
            Nat.pow_pred_clog_lt_self (by omega) hLt
          have hPow : 2 ^ (Nat.clog 2 (n'' + 1 + 1) + 1) =
              4 * 2 ^ (Nat.clog 2 (n'' + 1 + 1) - 1) := by
            have hSub : Nat.clog 2 (n'' + 1 + 1) + 1 = (Nat.clog 2 (n'' + 1 + 1) - 1) + 2 := by omega
            rw [hSub,pow_add]
            ring
          rw [hn] at hG
          omega


end DistributedAlgorithms.AsyncHS

