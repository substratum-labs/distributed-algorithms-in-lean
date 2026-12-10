import DistributedAlgorithms.IOA.AsyncGHSReportRequestOrigin
import DistributedAlgorithms.IOA.AsyncGHSReportedWeightOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

private def bestPair (s : State Port) : Option Port × Option Nat :=
  (s.bestHop,s.bestWeight)

omit [DecidableEq Port] in
private theorem relay_keeps_pair (s : State Port) : bestPair (relayReport s) = bestPair s := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem probe_keeps_pair (ports : List Port) (w : Port → Nat) (s : State Port) :
    bestPair (probe ports w s) = bestPair s := by
  unfold probe
  split
  · exact relay_keeps_pair _
  · rfl

private theorem wake_keeps_pair (ports : List Port) (w : Port → Nat) (s : State Port) :
    bestPair (wake ports w s) = bestPair s := by
  unfold wake
  split
  · split <;> rfl
  · rfl

private theorem reject_keeps_pair (s : State Port) (p : Port) :
    bestPair (rejectBasic s p) = bestPair s := by
  unfold rejectBasic
  split <;> rfl

private theorem follow_keeps_pair (s : State Port) : bestPair (followBest s) = bestPair s := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

/-- When a service replaces the saved hop, its new pair is selected by
an improving Accept or by a nonparent improving Report. -/
private theorem dispatch_best_hop_source (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (m : Packet) {e : Port}
    (best : (dispatch ports w s p m).bestHop = some e) :
    bestPair (dispatch ports w s p m) = bestPair s ∨
      (e = p ∧ m = .accept ∧ (dispatch ports w s p m).bestWeight = some (w p)) ∨
      ∃ v : Nat, e = p ∧ m = .report (some v) ∧ s.parent ≠ some p ∧
        (dispatch ports w s p m).bestWeight = some v := by
  have woke := wake_keeps_pair ports w s
  cases m with
  | connect l =>
    left
    unfold dispatch receiveConnect
    dsimp only
    split
    · split
      · exact woke
      · split <;> exact woke
    · split <;> exact woke
  | initiate l f mode =>
    unfold dispatch receiveInitiate at best
    dsimp only at best
    split at best
    · have kept (u : State Port) : (probe ports w u).bestHop = u.bestHop :=
        congrArg Prod.fst (probe_keeps_pair ports w u)
      rw [kept] at best
      cases best
    · cases best
  | test l f =>
    left
    unfold dispatch receiveTest
    dsimp only
    split
    · exact woke
    · split
      · exact woke
      · have kept := (reject_keeps_pair (wake ports w s) p).trans woke
        split
        · exact (probe_keeps_pair _ _ _).trans kept
        · exact kept
  | accept =>
    change (relayReport (updateBest {s with testing := none} p (some (w p)))).bestHop =
      some e at best
    have kept := relay_keeps_pair (updateBest {s with testing := none} p (some (w p)))
    have keptHop := congrArg Prod.fst kept
    have keptWeight := congrArg Prod.snd kept
    simp only [bestPair] at keptHop keptWeight
    rw [keptHop] at best
    simp only [dispatch]
    rw [kept,keptWeight]
    by_cases improved : improves (some (w p)) s.bestWeight = true
    · simp only [updateBest,ite_eq_left improved] at best ⊢
      exact Or.inr (Or.inl ⟨(Option.some.inj best).symm,True.intro,True.intro⟩)
    · simp only [updateBest,ite_eq_right improved] at best ⊢
      exact Or.inl rfl
  | reject =>
    exact Or.inl ((probe_keeps_pair _ _ _).trans (reject_keeps_pair s p))
  | report value =>
    unfold dispatch receiveReport at best ⊢
    dsimp only at best ⊢
    by_cases nonparent : s.parent ≠ some p
    · simp only [ite_eq_left nonparent] at best ⊢
      have kept := relay_keeps_pair (updateBest {s with reportsDue := s.reportsDue - 1} p value)
      have keptHop := congrArg Prod.fst kept
      have keptWeight := congrArg Prod.snd kept
      simp only [bestPair] at keptHop keptWeight
      rw [keptHop] at best
      rw [kept,keptWeight]
      by_cases improved : improves value s.bestWeight = true
      · simp only [updateBest,ite_eq_left improved] at best ⊢
        cases value with
        | none => simp [improves] at improved
        | some v => exact Or.inr (Or.inr ⟨v,(Option.some.inj best).symm,rfl,nonparent,rfl⟩)
      · simp only [updateBest,ite_eq_right improved] at best ⊢
        exact Or.inl rfl
    · rw [ite_eq_right nonparent]
      split
      · exact Or.inl rfl
      · split
        · exact Or.inl (follow_keeps_pair s)
        · split <;> exact Or.inl rfl
  | changeRoot =>
    exact Or.inl (follow_keeps_pair s)

private theorem local_best_hop_source {G : Links Node Port}
    {s t : State Port} {i : Node} {a : Action Node Port} {e : Port}
    (step : localStep G i s a t) (best : t.bestHop = some e) :
    bestPair t = bestPair s ∨
      ∃ p m tail, a = .internal i () ∧ s.inbox = (p,m) :: tail ∧
        ((e = p ∧ m = .accept ∧ t.bestWeight = some (G.weight p)) ∨
          ∃ v : Nat, e = p ∧ m = .report (some v) ∧ s.parent ≠ some p ∧ t.bestWeight = some v) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    left
    unfold wakeInput
    split
    · rfl
    · exact wake_keeps_pair _ _ _
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl rfl
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact Or.inl rfl
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,_,_,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact Or.inl (by simp [handle,head])
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      simp only [handle,head] at best ⊢
      rcases dispatch_best_hop_source (G.incident j) G.weight {s with inbox := tail} p m best with
        old | source
      · exact Or.inl old
      · exact Or.inr ⟨p,m,tail,True.intro,rfl,source⟩

variable [DecidableEq Node]

private theorem saved_best_excludes_installation {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j i t p l f mode tail e}
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.initiate l f mode) :: tail)
    (best : (t (.inl i)).bestHop = some e) : False := by
  rw [service_head_effect run.2 event head] at best
  change (receiveInitiate _ _ _ p l f mode).bestHop = some e at best
  unfold receiveInitiate at best
  dsimp only at best
  split at best
  · rw [show (probe _ _ _).bestHop = _ from congrArg Prod.fst (probe_keeps_pair _ _ _)] at best
    cases best
  · cases best

/-- The service that selected a saved best hop occurred in the
same uninterrupted installation epoch as the observation. -/
theorem best_hop_has_uninterrupted_origin {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p}
    (best : (r.stateAt n (.inl i)).bestHop = some p) :
    ∃ j < n, ∃ t tail, r.events.get? j = some (.internal i (),t) ∧ NoInstallation r i j n ∧
      (((r.stateAt j (.inl i)).inbox = (p,.accept) :: tail ∧
        (r.stateAt n (.inl i)).bestWeight = some (G.weight p)) ∨
      ∃ v : Nat, (r.stateAt j (.inl i)).inbox = (p,.report (some v)) :: tail ∧
        (r.stateAt j (.inl i)).parent ≠ some p ∧
        (r.stateAt n (.inl i)).bestWeight = some v) := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initial] at best
  | succ k ih =>
    have lastNonInstall : NoInstallation r i k (k+1) := by
      intro idx lower upper t q l f mode tail event head
      have atLast : idx = k := by omega
      subst idx
      have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      exact saved_best_excludes_installation run event head (post ▸ best)
    have keep (same : bestPair (r.stateAt (k+1) (.inl i)) = bestPair (r.stateAt k (.inl i))) :
        ∃ j < k+1, ∃ t tail, r.events.get? j = some (.internal i (),t) ∧ NoInstallation r i j (k+1) ∧
          (((r.stateAt j (.inl i)).inbox = (p,.accept) :: tail ∧
            (r.stateAt (k+1) (.inl i)).bestWeight = some (G.weight p)) ∨
          ∃ v : Nat, (r.stateAt j (.inl i)).inbox = (p,.report (some v)) :: tail ∧
            (r.stateAt j (.inl i)).parent ≠ some p ∧
            (r.stateAt (k+1) (.inl i)).bestWeight = some v) := by
      have hop := congrArg Prod.fst same
      have weight := congrArg Prod.snd same
      dsimp only [bestPair] at hop weight
      obtain ⟨j,earlier,t,tail,event,window,origin⟩ := ih (hop.symm.trans best)
      refine ⟨j,earlier.trans (Nat.lt_succ_self k),t,tail,event,?_,?_⟩
      · intro idx lower upper
        by_cases old : idx < k
        · exact window idx lower old
        · exact lastNonInstall idx (Nat.le_of_not_gt old) upper
      · simpa only [weight] using origin
    cases event : r.events.get? k with
    | none => exact keep (by simp only [Path.stateAt,event])
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 k a t event).2 (.inl i)
      unfold Participates at part
      split at part
      · exact keep (by rw [post,part])
      · rcases local_best_hop_source part (post ▸ best) with old | ⟨q,m,tail,rfl,head,origin⟩
        · exact keep (by rwa [post])
        · refine ⟨k,Nat.lt_succ_self k,t,tail,event,lastNonInstall,?_⟩
          rcases origin with ⟨rfl,rfl,weight⟩ | ⟨v,rfl,rfl,nonparent,weight⟩
          · exact Or.inl ⟨head,post.symm ▸ weight⟩
          · exact Or.inr ⟨v,head,nonparent,post.symm ▸ weight⟩

/-- Every saved best hop has a real activating service along that
same port. Its finite weight is either the port's own accepted weight
or the exact payload of an earlier nonparent Report on that port. -/
theorem best_hop_has_accept_or_report {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p}
    (best : (r.stateAt n (.inl i)).bestHop = some p) :
    ∃ j < n, ∃ t tail, r.events.get? j = some (.internal i (),t) ∧
      (((r.stateAt j (.inl i)).inbox = (p,.accept) :: tail ∧
        (r.stateAt n (.inl i)).bestWeight = some (G.weight p)) ∨
      ∃ v : Nat, (r.stateAt j (.inl i)).inbox = (p,.report (some v)) :: tail ∧
        (r.stateAt j (.inl i)).parent ≠ some p ∧
        (r.stateAt n (.inl i)).bestWeight = some v) := by
  obtain ⟨j,before,t,tail,event,_,origin⟩ := best_hop_has_uninterrupted_origin run best
  exact ⟨j,before,t,tail,event,origin⟩

/-- A saved hop that is still Basic cannot come from a Report: actual
Report inputs already use a non-Basic port, and that mark persists. -/
theorem basic_best_hop_has_exact_port_weight {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p}
    (best : (r.stateAt n (.inl i)).bestHop = some p)
    (basic : (r.stateAt n (.inl i)).status p = .basic) :
    (r.stateAt n (.inl i)).bestWeight = some (G.weight p) := by
  obtain ⟨j,earlier,t,tail,event,⟨head,weight⟩ | ⟨v,head,nonparent,weight⟩⟩ :=
    best_hop_has_accept_or_report run best
  · exact weight
  · have marked := inbox_report_uses_nonbasic_port run (head ▸ List.mem_cons_self ..)
    exact (nonbasic_persists run.2 earlier.le marked basic).elim


/-- A saved route either uses its own port weight from an actual
Accept exchange, or carries the exact weight of the peer at its
historical Report send. -/
theorem best_hop_has_exact_probe_or_peer_snapshot {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p}
    (best : (r.stateAt n (.inl i)).bestHop = some p) :
    (∃ j < n, Nonempty (AcceptExchange G r j i p) ∧
      (r.stateAt n (.inl i)).bestWeight = some (G.weight p)) ∨
      (∃ a < n, ∃ v t, r.events.get? a = some (.send (G.reverse p) (.report (some v)),t) ∧
        (r.stateAt a (.inl (G.target p))).bestWeight = some v ∧
        (r.stateAt n (.inl i)).bestWeight = some v) := by
  obtain ⟨j,earlier,t,tail,event,⟨head,weight⟩ | ⟨v,head,nonparent,weight⟩⟩ :=
    best_hop_has_accept_or_report run best
  · exact Or.inl ⟨j,earlier,buffered_accept_has_exchange run j (head ▸ List.mem_cons_self ..),weight⟩
  · obtain ⟨_,a,d,after,_,sentFirst,receivedFirst,sent,_,peer,_,_,_,_⟩ :=
      buffered_report_has_sender_snapshot run (head ▸ List.mem_cons_self ..)
    exact Or.inr ⟨a,sentFirst.trans (receivedFirst.trans earlier),v,after,sent,peer,weight⟩

/-- A Report can select a currently saved hop only if the receiving
port remains different from the installed parent at observation. -/
theorem best_hop_has_probe_or_nonparent_report {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p}
    (best : (r.stateAt n (.inl i)).bestHop = some p) :
    (∃ j < n, Nonempty (AcceptExchange G r j i p) ∧
      (r.stateAt n (.inl i)).bestWeight = some (G.weight p)) ∨
      (∃ a < n, ∃ v t,
        r.events.get? a = some (.send (G.reverse p) (.report (some v)),t) ∧
        (r.stateAt n (.inl i)).parent ≠ some p ∧
        (r.stateAt n (.inl i)).bestWeight = some v) := by
  obtain ⟨j,before,t,tail,event,window,⟨head,weight⟩ | ⟨v,head,nonparent,weight⟩⟩ :=
    best_hop_has_uninterrupted_origin run best
  · exact Or.inl ⟨j,before,buffered_accept_has_exchange run j (head ▸ List.mem_cons_self ..),weight⟩
  · have parent := (metadata_preserved_without_installation run before.le window).2.2
    obtain ⟨_,a,d,t,_,sentFirst,receivedFirst,sent,_⟩ :=
      buffered_report_has_sender_snapshot run (head ▸ List.mem_cons_self ..)
    exact Or.inr ⟨a,sentFirst.trans (receivedFirst.trans before),v,t,sent,parent ▸ nonparent,weight⟩

/-- A finite Report sent along a port whose sender has a different
parent at observation is separated from observation by an actual
Initiate service at that sender. -/
theorem report_with_changed_parent_has_installation {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {a n e v t}
    (sent : r.events.get? a = some (.send e (.report (some v)),t)) (prior : a ≤ n)
    (different : (r.stateAt n (.inl (G.source e))).parent ≠ some e) :
    ∃ k, a ≤ k ∧ k < n ∧ ∃ u q l f mode tail,
      r.events.get? k = some (.internal (G.source e) (),u) ∧
      (r.stateAt k (.inl (G.source e))).inbox = (q,.initiate l f mode) :: tail := by
  by_contra! none
  exact different ((metadata_preserved_without_installation run prior none).2.2.trans
    (sent_report_uses_parent run sent))

/-- If two endpoints save the edge toward each other, then either
one route comes from a direct Accept, or both routes come from
Reports that predate an actual installation at each Report sender. -/
theorem mutual_best_origins {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n p}
    (left : (r.stateAt n (.inl (G.source p))).bestHop = some p)
    (right : (r.stateAt n (.inl (G.source (G.reverse p)))).bestHop = some (G.reverse p)) :
    let route (e : Port) :=
      (∃ j < n, Nonempty (AcceptExchange G r j (G.source e) e) ∧
        (r.stateAt n (.inl (G.source e))).bestWeight = some (G.weight e))
    let staleReport (e : Port) :=
      ∃ a v t, r.events.get? a = some (.send e (.report (some v)),t) ∧
        (r.stateAt n (.inl (G.source (G.reverse e)))).bestWeight = some v ∧
        ∃ k, a ≤ k ∧ k < n ∧ ∃ u q l f mode tail,
          r.events.get? k = some (.internal (G.source e) (),u) ∧
          (r.stateAt k (.inl (G.source e))).inbox = (q,.initiate l f mode) :: tail
    route p ∨ route (G.reverse p) ∨ (staleReport p ∧ staleReport (G.reverse p)) := by
  dsimp only
  rcases best_hop_has_probe_or_nonparent_report run left with direct |
    ⟨a,earlier,v,t,sendRight,parentLeft,weightLeft⟩
  · exact Or.inl direct
  rcases best_hop_has_probe_or_nonparent_report run right with direct |
    ⟨b,prior,w,u,sendLeft,parentRight,weightRight⟩
  · exact Or.inr (Or.inl direct)
  rw [G.reverse_reverse] at sendLeft
  exact Or.inr (Or.inr
    ⟨⟨b,w,u,sendLeft,weightRight,report_with_changed_parent_has_installation run sendLeft prior.le parentLeft⟩,
      ⟨a,v,t,sendRight,by rw [G.reverse_reverse]; exact weightLeft,
        report_with_changed_parent_has_installation run sendRight earlier.le parentRight⟩⟩)

omit [DecidableEq Port] in
private theorem updateBest_pair_or_strict (s : State Port) (p : Port) (v : Option Nat) :
    bestPair (updateBest s p v) = bestPair s ∨
      candidateWeight (updateBest s p v).bestWeight < candidateWeight s.bestWeight := by
  unfold updateBest
  split
  · rename_i improved
    exact Or.inr ((improves_iff_lt ..).mp improved)
  · exact Or.inl rfl

private theorem dispatch_pair_preservation_or_strict (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (m : Packet)
    (notInstall : ∀ l f mode, m ≠ .initiate l f mode) :
    bestPair (dispatch ports w s p m) = bestPair s ∨
      candidateWeight (dispatch ports w s p m).bestWeight < candidateWeight s.bestWeight := by
  have woke := wake_keeps_pair ports w s
  cases m with
  | initiate l f mode => exact (notInstall l f mode rfl).elim
  | connect l =>
    left
    unfold dispatch receiveConnect
    dsimp only
    split
    · split
      · exact woke
      · split <;> exact woke
    · split <;> exact woke
  | test l f =>
    left
    unfold dispatch receiveTest
    dsimp only
    split
    · exact woke
    · split
      · exact woke
      · have kept := (reject_keeps_pair (wake ports w s) p).trans woke
        split
        · exact (probe_keeps_pair _ _ _).trans kept
        · exact kept
  | accept =>
    have kept := relay_keeps_pair (updateBest {s with testing := none} p (some (w p)))
    change bestPair (relayReport (updateBest {s with testing := none} p (some (w p)))) = _ ∨ _
    have weight := congrArg Prod.snd kept
    simp only [bestPair] at weight
    rw [kept]
    change _ ∨ candidateWeight (relayReport (updateBest {s with testing := none} p (some (w p)))).bestWeight < _
    rw [weight]
    exact updateBest_pair_or_strict {s with testing := none} p (some (w p))
  | reject =>
    exact Or.inl ((probe_keeps_pair _ _ _).trans (reject_keeps_pair s p))
  | report v =>
    simp only [dispatch,receiveReport]
    split
    · have kept := relay_keeps_pair (updateBest {s with reportsDue := s.reportsDue - 1} p v)
      have weight := congrArg Prod.snd kept
      simp only [bestPair] at weight
      rw [kept,weight]
      exact updateBest_pair_or_strict {s with reportsDue := s.reportsDue - 1} p v
    · left
      split
      · rfl
      · split
        · exact follow_keeps_pair s
        · split <;> rfl
  | changeRoot => exact Or.inl (follow_keeps_pair s)

omit [DecidableEq Node] in
private theorem local_pair_preservation_or_strict {G : Links Node Port} {i : Node}
    {s t : State Port} {a : Action Node Port} (move : localStep G i s a t)
    (notInstall : ∀ p l f mode tail, a = .internal i () →
      s.inbox ≠ (p,.initiate l f mode) :: tail) :
    bestPair t = bestPair s ∨ candidateWeight t.bestWeight < candidateWeight s.bestWeight := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact Or.inl rfl
    · exact Or.inl (wake_keeps_pair _ _ _)
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact Or.inl rfl
  | send p m =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact Or.inl rfl
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := move
    obtain ⟨⟨p,m⟩,tail,head⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [handle,head]
    exact dispatch_pair_preservation_or_strict _ _ _ _ _
      (fun l f mode equal => notInstall p l f mode tail rfl (equal ▸ head))

/-- At equal candidate weights, neither the value nor the saved
route can change outside an Initiate installation. -/
theorem best_pair_preserved_at_equal_weight {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {i a b} (ordered : a ≤ b) (noInstall : NoInstallation r i a b)
    (equal : candidateWeight (r.stateAt b (.inl i)).bestWeight =
      candidateWeight (r.stateAt a (.inl i)).bestWeight) :
    (r.stateAt b (.inl i)).bestHop = (r.stateAt a (.inl i)).bestHop ∧
    (r.stateAt b (.inl i)).bestWeight = (r.stateAt a (.inl i)).bestWeight := by
  have pair : bestPair (r.stateAt b (.inl i)) = bestPair (r.stateAt a (.inl i)) := by
    induction ordered with
    | refl => rfl
    | @step k earlier ih =>
      have before : NoInstallation r i a k :=
        fun j lo hi => noInstall j lo (hi.trans (Nat.lt_succ_self k))
      cases hit : r.events.get? k with
      | none =>
        have same : r.stateAt (k+1) = r.stateAt k := by simp only [Path.stateAt,hit]
        rw [same] at equal ⊢
        exact ih before equal
      | some entry =>
        obtain ⟨act,t⟩ := entry
        have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,hit]
        rw [post] at equal ⊢
        have part : Participates (process G i) (r.stateAt k (.inl i)) act (t (.inl i)) :=
          (run.2 k act t hit).2 (.inl i)
        have keep : bestPair (t (.inl i)) = bestPair (r.stateAt k (.inl i)) := by
          unfold Participates at part
          split at part
          · rw [part]
          · obtain carry | strict := local_pair_preservation_or_strict part
              (fun p l f mode tail label =>
                noInstall k earlier (Nat.lt_succ_self k) t p l f mode tail (label ▸ hit))
            · exact carry
            · have lower := local_minimum_persists_without_installation run.2 earlier before
              exact (lt_irrefl _ (equal ▸ strict.trans_le lower)).elim
        exact keep.trans (ih before ((congrArg (candidateWeight ∘ Prod.snd) keep).symm.trans equal))
  exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩



end DistributedAlgorithms.GHS.Protocol

