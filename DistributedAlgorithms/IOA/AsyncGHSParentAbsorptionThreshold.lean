import DistributedAlgorithms.IOA.AsyncGHSParentBoundRequest
import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem connect_wake_level (run : r.IsExecution (network G)) {i n tail} :
    (wake (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail}).level =
      (r.stateAt n (.inl i)).level := by
  exact wake_keeps_level_of_sleep_zero (s := {r.stateAt n (.inl i) with inbox := tail})
    (fun asleep => coreless_level_invariant.stateAt run n i
      (sleeping_core_invariant.stateAt run n i asleep))

/-- An absorption on a parent installed by an ordinary Initiate requires
both endpoints to have crossed the exact Connect's level in actual
installations. The sender crosses before the parent send and the
receiver crosses after the matched parent delivery. -/
theorem ordinary_parent_absorption_requires_two_threshold_installations
    (run : r.IsExecution (network G)) {j p c d k u v z tail}
    (installed : ParentInstallation G r j p)
    (ordinary : (r.stateAt j (.inl (G.source p))).level =
      (r.stateAt installed.sentAt (.inl (G.source (G.reverse p)))).level)
    (sent : r.events.get? c = some (.send (G.reverse p) (.connect k),u))
    (received : r.events.get? d = some (.receive (G.reverse p) (.connect k),v))
    (matchConnect : WireOccurrenceMatch r (G.reverse p) c d)
    (absorption : r.events.get? j = some (.internal (G.source p) (),z))
    (atHead : (r.stateAt j (.inl (G.source p))).inbox = (p,.connect k) :: tail)
    (lower : k < (wake (G.incident (G.source p)) G.weight
      {r.stateAt j (.inl (G.source p)) with inbox := tail}).level) :
    (∃ a, c < a ∧ a < installed.sentAt ∧
      (r.stateAt a (.inl (G.source (G.reverse p)))).level ≤ k ∧
      k < (r.stateAt (a+1) (.inl (G.source (G.reverse p)))).level ∧
      ∃ q, InstallsOn r (G.source (G.reverse p)) a q) ∧
    (∃ h b, installed.delivery < h ∧ h < b ∧ b ≤ installed.installation ∧
      (r.stateAt b (.inl (G.source p))).level ≤ k ∧
      k < (r.stateAt (b+1) (.inl (G.source p))).level ∧
      (∃ w rest, r.events.get? h = some (.internal (G.source p) (),w) ∧
        (r.stateAt h (.inl (G.source p))).inbox = (p,.connect k) :: rest ∧
        ¬ CompletedConnect (G.incident (G.source p)) G.weight
          {r.stateAt h (.inl (G.source p)) with inbox := rest} p k) ∧
      ∃ q, InstallsOn r (G.source p) b q) := by
  have atAbsorption : k < (r.stateAt j (.inl (G.source p))).level := by
    rwa [connect_wake_level run] at lower
  have order := ordinary_initiate_requires_earlier_connect run installed.sent ordinary sent
  have connectLevel := sent_connect_advertises_level run sent
  have senderAfter : k+1 ≤ (r.stateAt installed.sentAt (.inl (G.source (G.reverse p)))).level := by
    rw [← ordinary]
    exact atAbsorption
  obtain ⟨a,ca,aa,pre,t,q,l,f,mode,rest,event,head,post,above⟩ :=
    level_threshold_crossing_has_initiate run order.le (by rw [← connectLevel]; omega) senderAfter
  have caStrict : c < a := lt_of_le_of_ne ca (fun same => by
    subst a
    have different := congrArg Prod.fst (Option.some.inj (sent.symm.trans event))
    cases different)
  have sentPost : r.stateAt (a+1) = t := by simp only [Path.stateAt,event]
  refine ⟨⟨a,caStrict,aa,by omega,by rw [sentPost,post]; omega,
    q,t,l,f,mode,rest,event,head⟩,?_⟩
  obtain ⟨h,hAfter,hBefore,w,inbox,handler,headAtH,deferred⟩ :=
    parent_port_absorption_requires_earlier_deferral_of_connect run installed ordinary sent
      received matchConnect absorption atHead lower
  have low : (r.stateAt h (.inl (G.source p))).level < k+1 := by
    apply Nat.lt_succ_of_le
    by_contra! above
    exact deferred (Or.inl (by rwa [connect_wake_level run]))
  have kept := (metadata_preserved_without_installation run installed.installedBeforeObservation
    installed.epoch).2.1
  have receiverAfter : k+1 ≤
      (r.stateAt (installed.installation+1) (.inl (G.source p))).level := by
    rw [← kept]
    exact atAbsorption
  obtain ⟨b,hb,bBefore,pre,t,q,l,f,mode,rest,event,head,post,above⟩ :=
    level_threshold_crossing_has_initiate run (hBefore.trans (Nat.lt_succ_self _)).le low receiverAfter
  have hbStrict : h < b := lt_of_le_of_ne hb (fun same => by
    subst b
    have different := (Prod.mk.inj (List.cons.inj (headAtH.symm.trans head)).1).2
    cases different)
  have installedPost : r.stateAt (b+1) = t := by simp only [Path.stateAt,event]
  exact ⟨h,b,hAfter,hbStrict,Nat.le_of_lt_succ bBefore,by omega,by rw [installedPost,post]; omega,
    ⟨w,inbox,handler,headAtH,deferred⟩,q,t,l,f,mode,rest,event,head⟩


end DistributedAlgorithms.GHS.Protocol

