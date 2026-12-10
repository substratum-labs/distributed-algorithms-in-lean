import DistributedAlgorithms.IOA.AsyncGHSInheritedSettledReport

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private def NoChildSearch (s : State Port) : Prop :=
  s.phase ≠ .asleep ∧ s.phase ≠ .searching ∧ s.outbox.countP (childSearchAt s.level) = 0

omit [DecidableEq Port] in
private theorem no_search_emit {s : State Port} {p : Port} {m : Packet}
    (prior : NoChildSearch s) (notCounted : childSearchAt s.level (p,m) = false) :
    NoChildSearch (emit s p m) :=
  ⟨prior.1,prior.2.1,by simp [emit,List.countP_append,prior.2.2,notCounted]⟩

omit [DecidableEq Port] in
private theorem no_search_relay {s : State Port} (prior : NoChildSearch s) :
    NoChildSearch (relayReport s) := by
  unfold relayReport
  split
  · split
    · exact prior
    · exact no_search_emit ⟨Phase.noConfusion,Phase.noConfusion,prior.2.2⟩ rfl
  · exact prior

omit [DecidableEq Port] in
private theorem no_search_probe (ports : List Port) (w : Port → Nat) {s : State Port}
    (prior : NoChildSearch s) : NoChildSearch (probe ports w s) := by
  unfold probe
  split
  · exact no_search_relay prior
  · exact no_search_emit prior rfl

private theorem no_search_follow {s : State Port} (prior : NoChildSearch s) :
    NoChildSearch (followBest s) := by
  unfold followBest
  split
  · exact prior
  · split
    · exact no_search_emit prior rfl
    · exact no_search_emit (s := select s _) prior rfl

private theorem no_search_reject {s : State Port} {p : Port} (prior : NoChildSearch s) :
    NoChildSearch (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact prior

private theorem no_search_dispatch (ports : List Port) (w : Port → Nat)
    {s : State Port} {p : Port} {msg : Packet} (prior : NoChildSearch s)
    (notInstall : ∀ l f m, msg ≠ .initiate l f m) :
    NoChildSearch (dispatch ports w s p msg) := by
  cases msg with
  | initiate l f mode => exact (notInstall l f mode rfl).elim
  | connect l =>
    unfold dispatch receiveConnect
    simp only [wake,ite_eq_right prior.1]
    split
    · split
      · exact prior
      · rw [ite_eq_right prior.2.1]
        exact no_search_emit (s := select s p) prior rfl
    · split
      · exact prior
      · exact no_search_emit prior (by simp [childSearchAt])
  | test l f =>
    unfold dispatch receiveTest
    simp only [wake,ite_eq_right prior.1]
    split
    · exact prior
    · split
      · exact no_search_emit prior rfl
      · split
        · exact no_search_probe _ _ (no_search_reject prior)
        · exact no_search_emit (no_search_reject prior) rfl
  | accept =>
    apply no_search_relay
    unfold updateBest
    split <;> exact prior
  | reject => exact no_search_probe _ _ (no_search_reject prior)
  | report v =>
    unfold dispatch receiveReport
    dsimp only
    split
    · apply no_search_relay
      unfold updateBest
      split <;> exact prior
    · split
      · exact prior
      · split
        · exact no_search_follow prior
        · split
          · exact ⟨Phase.noConfusion,Phase.noConfusion,prior.2.2⟩
          · exact prior
  | changeRoot => exact no_search_follow prior

omit [DecidableEq Node] in
private theorem local_no_search_without_installation {i : Node}
    {s t : State Port} {action : Action Node Port}
    (move : localStep G i s action t) (prior : NoChildSearch s)
    (noInstall : ∀ p l f mode tail, action = .internal i () →
      s.inbox ≠ (p,.initiate l f mode) :: tail) : NoChildSearch t := by
  cases action with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact prior
    · simpa only [wake,ite_eq_right prior.1] using prior
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact prior
  | send p msg =>
    obtain ⟨_,_,tail,head,rfl⟩ := move
    have empty := prior.2.2
    rw [head,List.countP_cons] at empty
    exact ⟨prior.1,prior.2.1,by dsimp only; omega⟩
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := move
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      have notInstall : ∀ l f mode, m ≠ .initiate l f mode := by
        intro l f mode same
        exact noInstall p l f mode tail rfl (same ▸ head)
      simpa only [handle,head] using
        no_search_dispatch (G.incident j) G.weight
          (s := {s with inbox := tail}) (p := p) (msg := m) prior notInstall

private theorem no_search_preserved_from {i : Node} {a b : Nat}
    (run : r.IsExecution (network G)) (ordered : a ≤ b)
    (initial : NoChildSearch (r.stateAt a (.inl i))) (stable : NoInstallation r i a b) :
    NoChildSearch (r.stateAt b (.inl i)) := by
  induction ordered with
  | refl => exact initial
  | @step n earlier ih =>
    have prior := ih (fun k start last => stable k start (last.trans (Nat.lt_succ_self n)))
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using prior
    | some value =>
      obtain ⟨action,t⟩ := value
      have part : Participates (process G i) (r.stateAt n (.inl i)) action (t (.inl i)) :=
        (run.2 n action t event).2 (.inl i)
      have after : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [after]
      unfold Participates at part
      split at part
      · rw [part]
        exact prior
      · apply local_no_search_without_installation part prior
        intro p l f mode tail same
        subst action
        exact stable n earlier (Nat.lt_succ_self n) t p l f mode tail event

private theorem settled_handler_post_no_search
    (run : r.IsExecution (network G))
    {i j p level core t tail}
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.initiate level core .settled) :: tail) :
    NoChildSearch (r.stateAt (j+1) (.inl i)) ∧
      (r.stateAt (j+1) (.inl i)).reportsDue = (r.stateAt j (.inl i)).reportsDue := by
  have part : Participates (process G i) (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := (run.2 j _ _ event).2 (.inl i)
  have move : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have after : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have empty := move.2.2.2.2.1
  rw [after,service_head_effect run.2 event head]
  simp [NoChildSearch,dispatch,receiveInitiate,show (r.stateAt j (.inl i)).outbox = [] from empty,
    childSearchAt,Function.comp_def]

/-- A settled installation stages no counted searching work, and
an uninterrupted settled epoch sends no counted searching request. -/
theorem settled_epoch_has_no_counted_send
    (run : r.IsExecution (network G))
    {i j n a p level core t tail}
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.initiate level core .settled) :: tail)
    (stable : NoInstallation r i (j+1) n)
    (after : j ≤ a) (before : a < n) :
    ¬ CountedSearchSend (G := G) r i a := by
  rintro ⟨p',l,f,u,sent,owner,sameLevel⟩
  rcases after.eq_or_lt with same | later
  · subst a
    have conflict := congrArg Prod.fst (Option.some.inj (sent.symm.trans event))
    cases conflict
  · have initial := (settled_handler_post_no_search run event head).1
    have quiet := no_search_preserved_from run later initial
      (fun k start finish => stable k start (finish.trans before))
    have mem := sent_packet_in_outbox run sent
    rw [owner] at mem
    have counted : childSearchAt (r.stateAt a (.inl i)).level
        (p',Packet.initiate l f .searching) = true := by simp [childSearchAt,sameLevel]
    have nonempty := List.countP_pos_iff.mpr ⟨_,mem,counted⟩
    rw [quiet.2.2] at nonempty
    exact (Nat.lt_irrefl 0) nonempty

theorem DebitRequestEpoch.no_counted_send_after_settled_installation
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    {a : Nat} (after : epoch.installation ≤ a) (before : a < debit.sentAt) :
    ¬ CountedSearchSend (G := G) r (G.target debit.port) a := by
  have erased := inbox_occurrences_erase G run (G.target debit.port) epoch.installation
  rw [epoch.installationHead,List.map_cons,settled] at erased
  exact settled_epoch_has_no_counted_send run epoch.installationEvent erased.symm epoch.stable after before

noncomputable def childDebitsBetween (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (first last : Nat) : Finset Nat := by
  classical
  exact (Finset.Ico first last).filter (ChildReportDebit r i)

/-- An actual physical Report in a settled installation epoch has
spent its whole inherited count in nonparent Report services. The
conclusion applies even when this Report is consumed by its parent. -/
theorem settled_physical_report_spends_inherited_count
    (run : r.IsExecution (network G))
    {j n input l f t tail e value u}
    (installed : r.events.get? j = some (.internal (G.source e) (),t))
    (head : (r.stateAt j (.inl (G.source e))).inbox = (input,.initiate l f .settled) :: tail)
    (beforeReport : j < n)
    (stable : NoInstallation r (G.source e) (j+1) n)
    (sent : r.events.get? n = some (.send e (.report value),u))
    (positive : ∀ k < n, ChildReportDebit r (G.source e) k →
      0 < (r.stateAt k (.inl (G.source e))).reportsDue) :
    (childDebitsBetween r (G.source e) (j+1) n).card =
      (r.stateAt j (.inl (G.source e))).reportsDue := by
  classical
  let peer := G.source e
  let first := j+1
  let last := n
  obtain ⟨initial,retained⟩ := settled_handler_post_no_search run installed head
  have ordered : first ≤ last := beforeReport
  have noSearch (k : Nat) (after : first ≤ k) (before : k ≤ last) :
      NoChildSearch (r.stateAt k (.inl peer)) :=
    no_search_preserved_from run after initial (fun j left right =>
      stable j left (right.trans_le before))
  let sends (bound : Nat) := (Finset.range bound).filter (CountedSearchSend (G := G) r peer)
  let debits (bound : Nat) := (Finset.range bound).filter (ChildReportDebit r peer)
  have sameSends : sends first = sends last := by
    ext k
    simp only [sends,Finset.mem_filter,Finset.mem_range]
    constructor
    · exact fun ⟨earlier,counted⟩ => ⟨earlier.trans_le ordered,counted⟩
    · rintro ⟨earlier,counted⟩
      by_cases start : k < first
      · exact ⟨start,counted⟩
      · exact (settled_epoch_has_no_counted_send run installed head stable
          ((Nat.le_succ _).trans (Nat.le_of_not_gt start)) earlier counted).elim
  have subset : debits first ⊆ debits last := by
    intro k mem
    simp only [debits,Finset.mem_filter,Finset.mem_range] at mem ⊢
    exact ⟨mem.1.trans_le ordered,mem.2⟩
  have difference : debits last \ debits first = childDebitsBetween r peer first last := by
    ext k
    simp only [debits,childDebitsBetween,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    constructor
    · rintro ⟨⟨before,debit⟩,notEarlier⟩
      exact ⟨⟨Nat.le_of_not_gt (fun early => notEarlier ⟨early,debit⟩),before⟩,debit⟩
    · rintro ⟨⟨after,before⟩,debit⟩
      exact ⟨⟨before,debit⟩,fun ⟨early,_⟩ => (Nat.not_lt_of_ge after) early⟩
  have total := Finset.card_sdiff_add_card_eq_card subset
  rw [difference] at total
  have endEmpty : (r.stateAt last (.inl peer)).reportsDue = 0 :=
    (sent_report_has_ready_minimum run sent).2.1
  have startBalance := report_counter_balance_before_underflow run peer first
    (fun k earlier => positive k (earlier.trans_le ordered))
  have endBalance := report_counter_balance_before_underflow run peer last positive
  change (r.stateAt first (.inl peer)).reportsDue + (debits first).card =
    (sends first).card + (r.stateAt first (.inl peer)).outbox.countP (childSearchAt (r.stateAt first (.inl peer)).level)
    at startBalance
  change (r.stateAt last (.inl peer)).reportsDue + (debits last).card =
    (sends last).card + (r.stateAt last (.inl peer)).outbox.countP (childSearchAt (r.stateAt last (.inl peer)).level)
    at endBalance
  rw [sameSends,initial.2.2,retained] at startBalance
  rw [endEmpty,(noSearch last ordered le_rfl).2.2] at endBalance
  have cancel : (r.stateAt j (.inl peer)).reportsDue + (debits first).card =
      (sends last).card := by simpa only [Nat.add_zero] using startBalance
  have spent : (debits last).card = (sends last).card := by
    simpa only [Nat.zero_add,Nat.add_zero] using endBalance
  rw [spent] at total
  change (childDebitsBetween r peer first last).card =
    (r.stateAt j (.inl peer)).reportsDue

  exact Nat.add_right_cancel (total.trans cancel.symm)

theorem DebitRequestEpoch.settled_report_spends_inherited_count
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    (positive : ∀ k < debit.sentAt, ChildReportDebit r (G.target debit.port) k →
      0 < (r.stateAt k (.inl (G.target debit.port))).reportsDue) :
    (childDebitsBetween r (G.target debit.port) (epoch.installation+1) debit.sentAt).card =
      (r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue := by
  have erased := inbox_occurrences_erase G run (G.target debit.port) epoch.installation
  rw [epoch.installationHead,List.map_cons,settled] at erased
  have owner : G.source (G.reverse debit.port) = G.target debit.port := G.source_reverse debit.port
  have spent := settled_physical_report_spends_inherited_count run
    (by rw [owner]; exact epoch.installationEvent)
    (by rw [owner]; exact erased.symm)
    epoch.beforeReport (by rw [owner]; exact epoch.stable) debit.sendEvent (by rwa [owner])
  rwa [owner] at spent

/-- An inherited positive counter forces an actual nonparent Report
service at the peer strictly after the settled installation and before
its physical Report. That debit is strictly earlier than the original
nonparent debit. -/
theorem DebitRequestEpoch.inherited_positive_count_has_earlier_debit
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    (positive : ∀ k < n, ∀ x, ChildReportDebit r x k →
      0 < (r.stateAt k (.inl x)).reportsDue)
    (inherited : 0 < (r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue) :
    ∃ k, epoch.installation < k ∧ k < debit.sentAt ∧
      Nonempty (ReportDebitOccurrence G r (G.target debit.port) k) := by
  classical
  have sentBefore := debit.sendBeforeDelivery.trans debit.deliveryBeforeService
  have count := epoch.settled_report_spends_inherited_count run settled
    (fun k before => positive k (before.trans sentBefore) _)
  obtain ⟨k,member⟩ := Finset.card_pos.mp (count.symm ▸ inherited)
  simp only [childDebitsBetween,Finset.mem_filter,Finset.mem_Ico] at member
  obtain ⟨p,v,t,tail,event,head,parent⟩ := member.2
  exact ⟨k,member.1.1,member.1.2,nonparent_report_has_debit_occurrence run event head parent⟩


end DistributedAlgorithms.GHS.Protocol

