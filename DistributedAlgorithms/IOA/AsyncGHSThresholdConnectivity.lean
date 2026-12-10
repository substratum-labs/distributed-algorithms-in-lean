import DistributedAlgorithms.IOA.AsyncGHSSettledAncestry
import DistributedAlgorithms.IOA.AsyncGHSCoreConnectivity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

theorem SettledInitiateChain.connected_root (run : r.IsExecution (network G))
    {l f e n} (chain : SettledInitiateChain G r l f e n) {k : Nat} (before : n < k) :
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption G r root stage l f) ∧
      InitiatedConnected G r k (G.source root) (G.target e) := by
  induction chain with
  | absorb earlier source sent =>
    exact ⟨_,_,earlier,⟨source⟩,.rel _ _ ⟨_,rfl,rfl,_,before,_,_,_,_,sent⟩⟩
  | @relay e p n b d prior tail u v t previous sentBefore receiveBefore serviceBefore
      different branch received service head sent ih =>
    have priorBefore := sentBefore.trans (receiveBefore.trans serviceBefore)
    obtain ⟨root,stage,earlier,absorption,previousPath⟩ := ih (priorBefore.trans before)
    have owner := (inbox_packet_has_receive run b (head ▸ List.mem_cons_self ..)).1
    have target : G.target (G.reverse p) = G.source e := (G.target_reverse p).trans owner
    rw [target] at previousPath
    exact ⟨root,stage,earlier.trans priorBefore,absorption,
      .trans _ _ _ previousPath (.rel _ _ ⟨e,rfl,rfl,n,before,l,f,.settled,t,sent⟩)⟩

/-- Before the installation, physical-send connectivity can already
relate a lower recipient to the established root of its settled wave. -/
theorem settled_installation_root_connected_before_service (run : r.IsExecution (network G))
    {k i p l f t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail) :
    ∃ root stage, stage < k ∧ Nonempty (SettledAbsorption G r root stage l f) ∧
      InitiatedConnected G r k (G.source root) i := by
  obtain ⟨owner,send,delivery,sendBefore,deliveryBefore,chain,_⟩ :=
    settled_installation_has_chain run event head
  have before := sendBefore.trans deliveryBefore
  obtain ⟨root,stage,earlier,absorption,path⟩ := chain.connected_root run before
  rw [G.target_reverse,owner] at path
  exact ⟨root,stage,earlier.trans before,absorption,path⟩

/-- A physical-send component spanning a settled wave can already
relate a root at the new level to a recipient still below the threshold. -/
theorem settled_crossing_history_has_split_levels (run : r.IsExecution (network G))
    {k i p l f t tail threshold}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (below : (r.stateAt k (.inl i)).level < threshold) (atLeast : threshold ≤ l)
    (nondecreasing : ∀ j < k, ∀ u : Node,
      (r.stateAt j (.inl u)).level ≤ (r.stateAt (j+1) (.inl u)).level) :
    ∃ u, InitiatedConnected G r k u i ∧
      (r.stateAt k (.inl i)).level < threshold ∧ threshold ≤ (r.stateAt k (.inl u)).level := by
  obtain ⟨root,stage,earlier,⟨absorption⟩,path⟩ :=
    settled_installation_root_connected_before_service run event head
  have ordered : ∀ n, stage ≤ n → n ≤ k →
      (r.stateAt stage (.inl (G.source root))).level ≤
        (r.stateAt n (.inl (G.source root))).level := by
    intro n forward
    induction forward with
    | refl => exact fun _ => le_rfl
    | @step n _ ih =>
      intro finish
      exact (ih (Nat.le_of_succ_le finish)).trans
        (nondecreasing n (Nat.lt_of_succ_le finish) (G.source root))
  have rootHigh := (atLeast.trans_eq (absorption.root_level run).symm).trans
    (ordered k earlier.le le_rfl)
  exact ⟨_,path,below,rootHigh⟩

/-- A directed Initiate hop has an actual send, receive, and recipient
service with the same tag, completed strictly before the observation. -/
def CompletedHopOfMode (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (k level core : Nat) (mode : Mode) (sender receiver : Node) : Prop :=
  ∃ e, G.source e = sender ∧ G.target e = receiver ∧
    ∃ a d b, a < d ∧ d < b ∧ b < k ∧ ∃ u v t tail,
      r.events.get? a = some (.send e (.initiate level core mode),u) ∧
      r.events.get? d = some (.receive e (.initiate level core mode),v) ∧
      r.events.get? b = some (.internal receiver (),t) ∧
      (r.stateAt b (.inl receiver)).inbox = (G.reverse e,.initiate level core mode) :: tail

abbrev CompletedSettledHop (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (k level core : Nat) (sender receiver : Node) : Prop :=
  CompletedHopOfMode G r k level core .settled sender receiver

omit [DecidableEq Node] in
theorem SettledInitiateChain.final_send {l f e n}
    (chain : SettledInitiateChain G r l f e n) :
    ∃ t, r.events.get? n = some (.send e (.initiate l f .settled),t) := by
  cases chain with
  | absorb _ _ sent => exact ⟨_,sent⟩
  | relay _ _ _ _ _ _ _ _ _ sent => exact ⟨_,sent⟩

/-- Every relay before the last physical send already completed its input
hop; the final edge out of that sender is outside this prefix. -/
theorem SettledInitiateChain.completed_prefix (run : r.IsExecution (network G))
    {l f e n} (chain : SettledInitiateChain G r l f e n) {k : Nat} (before : n ≤ k) :
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption G r root stage l f) ∧
      Relation.ReflTransGen (CompletedSettledHop G r k l f) (G.source root) (G.source e) := by
  induction chain with
  | absorb earlier source _ => exact ⟨_,_,earlier,⟨source⟩,.refl⟩
  | @relay e p n b d prior tail u v t previous sentBefore receiveBefore serviceBefore
      different branch received service head sent ih =>
    have priorBefore := sentBefore.trans (receiveBefore.trans serviceBefore)
    obtain ⟨root,stage,earlier,absorption,path⟩ := ih (priorBefore.le.trans before)
    have owner := (inbox_packet_has_receive run b (head ▸ List.mem_cons_self ..)).1
    have target : G.target (G.reverse p) = G.source e := (G.target_reverse p).trans owner
    have head' : (r.stateAt b (.inl (G.source e))).inbox =
        (G.reverse (G.reverse p),.initiate l f .settled) :: tail := by
      rw [G.reverse_reverse]
      exact head
    obtain ⟨_,previousSend⟩ := previous.final_send
    exact ⟨root,stage,earlier.trans priorBefore,absorption,
      path.tail ⟨_,rfl,target,_,_,_,sentBefore,receiveBefore,serviceBefore.trans_le before,
        _,_,_,_,previousSend,received,service,head'⟩⟩

/-- At a lower level, a process has completed no incoming settled hop
advertising the higher level, provided its prefix levels never drop. -/
theorem no_completed_settled_hop_at_lower_level (run : r.IsExecution (network G))
    {k i l f u} (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level) :
    ¬ CompletedSettledHop G r k l f u i := by
  rintro ⟨e,_,_,a,d,b,_,_,before,v,w,t,tail,sent,received,service,head⟩
  have sets : (t (.inl i)).level = l := by
    rw [service_head_effect run.2 service head]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have post : r.stateAt (b+1) = t := by simp only [Path.stateAt,service]
  have ordered : ∀ m, b+1 ≤ m → m ≤ k →
      (r.stateAt (b+1) (.inl i)).level ≤ (r.stateAt m (.inl i)).level := by
    intro m forward
    induction forward with
    | refl => exact fun _ => le_rfl
    | @step n _ ih =>
      intro finish
      exact (ih (Nat.le_of_succ_le finish)).trans (noDrop n (Nat.lt_of_succ_le finish))
  have later := ordered k before le_rfl
  rw [post,sets] at later
  exact (Nat.not_lt_of_ge later) below

/-- At the threshold crossing, the settled wave's completed path reaches
the last sender but cannot yet reach the lower recipient by completed hops. -/
theorem settled_crossing_has_completed_prefix_frontier (run : r.IsExecution (network G))
    {k i p l f t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (below : (r.stateAt k (.inl i)).level < l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level) :
    ∃ root stage, stage < k ∧ Nonempty (SettledAbsorption G r root stage l f) ∧
      Relation.ReflTransGen (CompletedSettledHop G r k l f) (G.source root) (G.source (G.reverse p)) ∧
      (¬ Relation.ReflTransGen (CompletedSettledHop G r k l f) (G.source root) i) ∧
      Relation.ReflTransGen (CompletedSettledHop G r (k+1) l f) (G.source root) i := by
  obtain ⟨owner,send,delivery,sendBefore,deliveryBefore,chain,v,received⟩ :=
    settled_installation_has_chain run event head
  have before := sendBefore.trans deliveryBefore
  obtain ⟨root,stage,earlier,⟨absorption⟩,path⟩ := chain.completed_prefix run before.le
  obtain ⟨u,sent⟩ := chain.final_send
  have target : G.target (G.reverse p) = i := (G.target_reverse p).trans owner
  have head' : (r.stateAt k (.inl i)).inbox =
      (G.reverse (G.reverse p),.initiate l f .settled) :: tail := by
    rw [G.reverse_reverse]
    exact head
  have added : CompletedSettledHop G r (k+1) l f (G.source (G.reverse p)) i :=
    ⟨_,rfl,target,send,delivery,k,sendBefore,deliveryBefore,Nat.lt_succ_self k,
      u,v,t,tail,sent,received,event,head'⟩
  have widened : Relation.ReflTransGen (CompletedSettledHop G r (k+1) l f)
      (G.source root) (G.source (G.reverse p)) := by
    refine Relation.ReflTransGen.mono ?_ _ _ path
    rintro a b ⟨e,src,dst,j,d,c,early,middle,late,after⟩
    exact ⟨e,src,dst,j,d,c,early,middle,late.trans (Nat.lt_succ_self k),after⟩
  have stageBefore := earlier.trans before
  have ordered : ∀ j, stage ≤ j → j ≤ k →
      (r.stateAt stage (.inl i)).level ≤ (r.stateAt j (.inl i)).level := by
    intro j forward
    induction forward with
    | refl => exact fun _ => le_rfl
    | @step n _ ih =>
      intro finish
      exact (ih (Nat.le_of_succ_le finish)).trans (noDrop n (Nat.lt_of_succ_le finish))
  have rootOther : G.source root ≠ i := by
    intro same
    have level := absorption.root_level run
    rw [same] at level
    exact (Nat.not_lt_of_ge (level.symm.trans_le (ordered k stageBefore.le le_rfl))) below
  refine ⟨root,stage,stageBefore,⟨absorption⟩,path,?_,widened.tail added⟩
  intro reaches
  cases reaches with
  | refl => exact rootOther rfl
  | tail _ hop => exact no_completed_settled_hop_at_lower_level run below noDrop hop


end DistributedAlgorithms.GHS.Protocol

