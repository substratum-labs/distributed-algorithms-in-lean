import DistributedAlgorithms.IOA.AsyncGHSSearchingCoreBoundary

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A sender still below the transmitted level can only have staged
that packet at the actual successor announcement on its port. -/
theorem sent_higher_initiate_has_core_announcement
    (run : r.IsExecution (network G))
    {a k e l f m t} (before : a < k)
    (sent : r.events.get? a = some (.send e (.initiate l f m),t))
    (below : (r.stateAt k (.inl (G.source e))).level < l)
    (noDrop : ∀ n < k, (r.stateAt n (.inl (G.source e))).level ≤
      (r.stateAt (n+1) (.inl (G.source e))).level) :
    ∃ b < a, CoreAnnouncementAt G r e b l := by
  have ordered {n : Nat} : ∀ m, n ≤ m → m ≤ k →
      (r.stateAt n (.inl (G.source e))).level ≤
        (r.stateAt m (.inl (G.source e))).level := by
    intro m relation
    induction relation with
    | refl => exact fun _ => le_rfl
    | @step m _ ih =>
      intro limit
      exact (ih (Nat.le_of_succ_le limit)).trans (noDrop m (Nat.lt_of_succ_le limit))
  obtain ⟨b,staged,u,p,packet,tail,event,head,origin⟩ := sent_initiate_has_origin run sent
  cases origin with
  | forward _ _ _ =>
    have effect := service_head_effect run.2 event head
    have installed : (u (.inl (G.source e))).level = l := by
      rw [effect]
      exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have post : r.stateAt (b+1) = u := by simp only [Path.stateAt,event]
    have later := ordered k (show b+1 ≤ k from staged.trans before) le_rfl
    rw [post,installed] at later
    exact (Nat.not_lt_of_ge later below).elim
  | absorb _ _ =>
    have same := wake_keeps_level_of_sleep_zero
      (ports := G.incident (G.source e)) (w := G.weight)
      (s := {r.stateAt b (.inl (G.source e)) with inbox := tail}) (fun asleep =>
        coreless_level_invariant.stateAt run b (G.source e)
          (sleeping_core_invariant.stateAt run b (G.source e) asleep))
    exact (Nat.not_lt_of_ge (same.trans_le (ordered k (staged.trans before).le le_rfl)) below).elim
  | announce ready marked =>
    exact ⟨b,staged,_,tail,u,event,head,marked,ready,rfl⟩

/-- No installation of the announced level before the reciprocal Connect
can have arrived on the return port while the other endpoint is still
below that level. -/
theorem ReciprocalCoreCompletion.prior_installation_port_ne
    (run : r.IsExecution (network G)) {e b a h l f remote}
    (reply : ReciprocalCoreCompletion G r e b a h l f remote)
    (announcement : CoreAnnouncementAt G r e b l)
    (below : (r.stateAt h (.inl (G.source e))).level < l)
    (noDrop : ∀ n < h, (r.stateAt n (.inl (G.source e))).level ≤
      (r.stateAt (n+1) (.inl (G.source e))).level)
    {n p seed mode rest} (earlier : n < reply.connectSend)
    (head : (r.stateAt n (.inl (G.target e))).inbox = (p,.initiate l seed mode) :: rest) :
    p ≠ G.reverse e := by
  intro port
  subst p
  obtain ⟨_,d,deliveryBefore,u,received⟩ := inbox_packet_has_receive run n
    (head ▸ List.mem_cons_self ..)
  rw [G.reverse_reverse] at received
  obtain ⟨s,physicalBefore,v,sent,_⟩ := receive_has_wire_residence run received
  have beforeConnect := physicalBefore.trans (deliveryBefore.trans earlier)
  have beforeStage := beforeConnect.trans reply.connectBeforeStage
  have beforeDeferral := beforeStage.trans (reply.stageBeforeSend.trans
    (reply.sendBeforeDelivery.trans (reply.deliveryBeforeService.trans reply.serviceBeforeObservation)))
  obtain ⟨other,staged,priorAnnouncement⟩ :=
    sent_higher_initiate_has_core_announcement run beforeDeferral sent below noDrop
  have sameStage := (priorAnnouncement.unique run announcement).1
  rw [sameStage] at staged
  exact (Nat.lt_asymm staged beforeStage)

/-- If the reverse Connect already advertises the new level, the remote
endpoint must have reached it earlier through a different local port. -/
theorem ReciprocalCoreCompletion.earlier_installation_on_other_port
    (run : r.IsExecution (network G)) {e b a h l f remote}
    (reply : ReciprocalCoreCompletion G r e b a h l f remote)
    (announcement : CoreAnnouncementAt G r e b l)
    (same : remote = l)
    (below : (r.stateAt h (.inl (G.source e))).level < l)
    (noDrop : ∀ n < h, (r.stateAt n (.inl (G.source e))).level ≤
      (r.stateAt (n+1) (.inl (G.source e))).level) :
    ∃ n < reply.connectSend, ∃ t p seed mode rest,
      r.events.get? n = some (.internal (G.target e) (),t) ∧
      (r.stateAt n (.inl (G.target e))).inbox = (p,.initiate l seed mode) :: rest ∧
      p ≠ G.reverse e := by
  obtain ⟨n,earlier,t,p,seed,mode,rest,event,head⟩ := reply.earlierInstallation same
  refine ⟨n,earlier,t,p,seed,mode,rest,event,head,?_⟩
  exact reply.prior_installation_port_ne run announcement below noDrop earlier head


end DistributedAlgorithms.GHS.Protocol

