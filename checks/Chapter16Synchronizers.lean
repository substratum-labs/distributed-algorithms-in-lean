import DistributedAlgorithms.IOA.AsyncSessionProtocolBound
import DistributedAlgorithms.IOA.AsyncSyncMIS
import Mathlib.Tactic.FinCases

open DistributedAlgorithms
open scoped NNReal
namespace Chapter16SessionChecks
open DistributedAlgorithms.Synchronizers.SessionLowerBound
open scoped NNReal

def edge (u v : Fin 2) : Bool := decide (u ≠ v)

theorem distance_one : ∀ k < 1, ¬ Walk edge k 0 1 := by
  intro k small walk
  have hk : k = 0 := by omega
  subst k
  cases walk

abbrev earlySpecials : AsyncTimedExec edge 1 where
  m := 5
  loc i := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  isSpecial i := decide (i.val < 4)
  time i := if i.val < 4 then 0 else 5
  msgEdge _ _ := False
  msg_graph _ _ h := h.elim
  msg_order _ _ h := h.elim
  local_time i j order _ := by
    split_ifs with hi hj hj
    · exact le_rfl
    · exact zero_le
    · omega
    · exact le_rfl
  msg_delay _ _ h := h.elim

/-- The order in which the two nodes alternate really does have two sessions. -/
theorem alternating_has_two : HasSessions earlySpecials.loc earlySpecials.isSpecial 2
    (List.finRange earlySpecials.m) := by
  change HasSessions earlySpecials.loc earlySpecials.isSpecial 2 [0, 1, 2, 3, 4]
  refine ⟨[0, 1], [2, 3, 4], rfl, ?_, [2, 3], [4], rfl, ?_, trivial⟩
  · intro v
    fin_cases v
    · exact ⟨0, by simp, rfl, rfl⟩
    · exact ⟨1, by simp, rfl, rfl⟩
  · intro v
    fin_cases v
    · exact ⟨2, by simp, rfl, rfl⟩
    · exact ⟨3, by simp, rfl, rfl⟩

/-- A late nonspecial event still permits a causal replay with too few sessions. -/
theorem late_nonspecial_does_not_help :
    1 ≤ earlySpecials.time (4 : Fin 5) ∧
      ∃ perm, IsCausalReordering earlySpecials perm ∧
        ¬ HasSessions earlySpecials.loc earlySpecials.isSpecial 2 perm := by
  constructor
  · change (1 : ℝ≥0) ≤ 5
    norm_num
  · apply afl83_reordering_of_early_special_events
      (fun u v => by simp [edge, ne_comm]) 0 1 1 (by decide) distance_one
      (by norm_num) 2 (by decide)
    intro i hi
    have special : i.val < 4 := of_decide_eq_true hi
    simp [special]

end Chapter16SessionChecks

open NNReal

/-! ## Nonvacuity Witness & Negative Controls -/

namespace Chapter16FIFOCases
open DistributedAlgorithms.Synchronizers.SessionProtocolBound
open DistributedAlgorithms.Synchronizers.SessionLowerBound

def k2Edge (u v : Fin 2) : Bool := decide (u ≠ v)

inductive TwoNodeState where
  | init | mid | done
  deriving DecidableEq

inductive TwoNodeStep : Fin 2 → TwoNodeState → LocalAction 2 Unit Unit → TwoNodeState → Prop where
  | n0_spec : TwoNodeStep ⟨0, by decide⟩ .init (.special ()) .mid
  | n0_send : TwoNodeStep ⟨0, by decide⟩ .mid (.send ⟨1, by decide⟩ ()) .done
  | n1_recv : TwoNodeStep ⟨1, by decide⟩ .init (.recv ⟨0, by decide⟩ ()) .mid
  | n1_spec : TwoNodeStep ⟨1, by decide⟩ .mid (.special ()) .done

def twoNodeAlg : LocalAlgorithm 2 k2Edge TwoNodeState Unit Unit where
  init _ := .init
  step := TwoNodeStep
  halted _ st := st = .done
  send_edge _ _ _ _ _ h := by cases h; decide
  recv_edge _ _ _ _ _ h := by cases h; decide

def twoNodeWord : List (NetEvent 2 Unit Unit) :=
  [ ⟨⟨0, by decide⟩, .special ()⟩,
    ⟨⟨0, by decide⟩, .send ⟨1, by decide⟩ ()⟩,
    ⟨⟨1, by decide⟩, .recv ⟨0, by decide⟩ ()⟩,
    ⟨⟨1, by decide⟩, .special ()⟩ ]

def twoNodePairs : List (Fin twoNodeWord.length × Fin twoNodeWord.length) :=
  [(⟨1, by decide⟩, ⟨2, by decide⟩)]

theorem twoNode_localComplete (v : Fin 2) :
    LocalComplete twoNodeAlg v (nodeProj v twoNodeWord) := by
  match v with
  | ⟨0, _⟩ => exact ⟨.done, .cons .n0_spec (.cons .n0_send (.nil _)), rfl⟩
  | ⟨1, _⟩ => exact ⟨.done, .cons .n1_recv (.cons .n1_spec (.nil _)), rfl⟩
  | ⟨_ + 2, hlt⟩ => omega

theorem twoNode_fifo : FIFOMatching twoNodeWord twoNodePairs where
  valid p hp := by
    rcases List.mem_singleton.mp hp with rfl
    exact ⟨by decide, (), rfl, rfl⟩
  nodup_send := List.nodup_singleton _
  nodup_recv := List.nodup_singleton _
  complete_send s dst msg hs := by
    match s with
    | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => cases hs
    | ⟨1, _⟩ => exact List.mem_singleton.mpr rfl
    | ⟨_ + 4, hlt⟩ => change _ < 4 at hlt; omega
  complete_recv r src msg hr := by
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => cases hr
    | ⟨2, _⟩ => exact List.mem_singleton.mpr rfl
    | ⟨_ + 4, hlt⟩ => change _ < 4 at hlt; omega
  fifo p₁ hp₁ p₂ hp₂ _ _ hlt := by
    rcases List.mem_singleton.mp hp₁ with rfl
    rcases List.mem_singleton.mp hp₂ with rfl
    omega

/-- Nonvacuity: `ExactDelayRun twoNodeAlg d` is inhabited for every `d : ℝ≥0`. -/
def twoNodeExactDelayRun (d : ℝ≥0) : ExactDelayRun twoNodeAlg d where
  word := twoNodeWord
  pairs := twoNodePairs
  time i := if i.val < 2 then 0 else d
  local_complete := twoNode_localComplete
  fifo := twoNode_fifo
  clock_mono i j hij := by
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · simp [hi, hj]
    · simp [hi, hj]
    · omega
    · simp [hi, hj]
  delay_le p hp := by
    rcases List.mem_singleton.mp hp with rfl
    simp
  exact_delay p hp := by
    rcases List.mem_singleton.mp hp with rfl
    simp

/-- Nonvacuity: `twoNodeWord` realizes `1` session. -/
theorem twoNode_hasOneSession :
    HasSessions NetEvent.node NetEvent.isSpecial 1 twoNodeWord := by
  refine ⟨twoNodeWord, [], (List.append_nil _).symm, fun v => ?_, trivial⟩
  match v with
  | ⟨0, _⟩ => exact ⟨⟨⟨0, by decide⟩, .special ()⟩, by simp [twoNodeWord], rfl, rfl⟩
  | ⟨1, _⟩ => exact ⟨⟨⟨1, by decide⟩, .special ()⟩, by simp [twoNodeWord], rfl, rfl⟩
  | ⟨_ + 2, hlt⟩ => omega

private theorem completed_node_has_special {v : Fin 2} {acts : List (LocalAction 2 Unit Unit)}
    (run : LocalRun twoNodeAlg v .init acts .done) : .special () ∈ acts := by
  cases run with
  | cons first rest =>
    change TwoNodeStep _ _ _ _ at first
    cases first with
    | n0_spec => exact List.mem_cons_self
    | n1_recv =>
      cases rest with
      | cons next _ =>
        change TwoNodeStep _ _ _ _ at next
        cases next
        exact List.mem_cons_of_mem _ List.mem_cons_self

/-- This exact-delay example is a solution on every complete schedule for one session. -/
theorem twoNodeSolvesOne (d : ℝ≥0) : SolvesSessionsTimed twoNodeAlg d 1 := by
  intro run
  refine ⟨run.word, [], (List.append_nil _).symm, fun v => ?_, trivial⟩
  obtain ⟨st, localRun, finished⟩ := run.local_complete v
  change st = TwoNodeState.done at finished
  subst st
  have special := completed_node_has_special localRun
  unfold nodeProj at special
  obtain ⟨event, mem, action⟩ := List.mem_filterMap.mp special
  split at action
  next node =>
    exact ⟨event, mem, by cases event; simp_all [NetEvent.isSpecial], node⟩
  next => contradiction

/-- Negative control 1: an orphan receive has no valid `FIFOMatching`. -/
def orphanRecvWord : List (NetEvent 2 Unit Unit) :=
  [⟨⟨1, by decide⟩, .recv ⟨0, by decide⟩ ()⟩]

theorem orphanRecv_not_fifo : ¬ ∃ pairs, FIFOMatching orphanRecvWord pairs := by
  rintro ⟨pairs, h⟩
  have hmem := h.complete_recv ⟨0, by decide⟩ ⟨0, by decide⟩ () rfl
  rcases List.mem_map.mp hmem with ⟨⟨s, r⟩, hp, hr⟩
  have hlt := (h.valid (s, r) hp).1
  have hr0 : r.val = 0 := congrArg Fin.val hr
  change s.val < r.val at hlt
  omega

/-- Negative control 2: out-of-order channel delivery violates `FIFOMatching`. -/
def fifoInversionWord : List (NetEvent 2 Bool Unit) :=
  [ ⟨⟨0, by decide⟩, .send ⟨1, by decide⟩ true⟩,
    ⟨⟨0, by decide⟩, .send ⟨1, by decide⟩ false⟩,
    ⟨⟨1, by decide⟩, .recv ⟨0, by decide⟩ false⟩,
    ⟨⟨1, by decide⟩, .recv ⟨0, by decide⟩ true⟩ ]

theorem fifoInversion_not_fifo : ¬ ∃ pairs, FIFOMatching fifoInversionWord pairs := by
  rintro ⟨pairs, h⟩
  have hs0 := h.complete_send ⟨0, by decide⟩ ⟨1, by decide⟩ true rfl
  rcases List.mem_map.mp hs0 with ⟨⟨s₀, r₀⟩, hp₀, hs₀_eq⟩
  have hs1 := h.complete_send ⟨1, by decide⟩ ⟨1, by decide⟩ false rfl
  rcases List.mem_map.mp hs1 with ⟨⟨s₁, r₁⟩, hp₁, hs₁_eq⟩
  dsimp only at hs₀_eq hs₁_eq
  subst hs₀_eq; subst hs₁_eq
  obtain ⟨_, m₀, hms₀, hmr₀⟩ := h.valid _ hp₀
  obtain ⟨_, m₁, hms₁, hmr₁⟩ := h.valid _ hp₁
  have hr₀_eq : r₀ = ⟨3, by decide⟩ := by
    match r₀ with
    | ⟨0, _⟩ | ⟨1, _⟩ => cases hmr₀
    | ⟨2, _⟩ => cases hms₀; cases hmr₀
    | ⟨3, _⟩ => rfl
    | ⟨_ + 4, hlt⟩ => change _ < 4 at hlt; omega
  have hr₁_eq : r₁ = ⟨2, by decide⟩ := by
    match r₁ with
    | ⟨0, _⟩ | ⟨1, _⟩ => cases hmr₁
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => cases hms₁; cases hmr₁
    | ⟨_ + 4, hlt⟩ => change _ < 4 at hlt; omega
  subst hr₀_eq; subst hr₁_eq
  have hbad := h.fifo _ hp₀ _ hp₁ rfl rfl (by decide)
  change (3 : Nat) < 2 at hbad
  omega

/-- Negative control 3: the bridge refutes `3`-session solvability of `twoNodeAlg` directly
from its `d = 1` reference run completing by time `1 < (3 - 1) * 1 * 1`. -/
theorem twoNodeAlg_not_solves_3_sessions : ¬ SolvesSessionsTimed twoNodeAlg 1 3 := by
  intro hSolves
  have hSymm : ∀ u v : Fin 2, k2Edge u v = k2Edge v u := by
    intro u v
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨_ + 2, h⟩, _ | _, ⟨_ + 2, h⟩ => omega
  have hDist : ∀ k < 1, ¬ Walk k2Edge k ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    intro k hk hw
    have hk0 : k = 0 := by omega
    subst hk0
    cases hw
  obtain ⟨i, _, hi⟩ := afl83_protocol_s_session_lower_bound hSymm
    ⟨0, by decide⟩ ⟨1, by decide⟩ 1 le_rfl hDist zero_lt_one 3 (by omega)
    twoNodeAlg hSolves (twoNodeExactDelayRun 1)
  have hle : (twoNodeExactDelayRun 1).time i ≤ 1 := by
    dsimp only [twoNodeExactDelayRun]
    by_cases h : i.val < 2 <;> simp [h]
  have hge : ((2 : Nat) : ℝ≥0) ≤ ((1 : Nat) : ℝ≥0) := by
    simpa using le_trans hi hle
  have hnat : (2 : Nat) ≤ 1 := Nat.cast_le.mp hge
  omega

end Chapter16FIFOCases

namespace Chapter16MISChecks
open DistributedAlgorithms.Synchronizers DistributedAlgorithms.IOA
open AsyncSyncMIS

def edge (u v : Fin 2) : Bool := decide (u ≠ v)

theorem graph : SyncLubyMIS.UndirectedLoopless edge where
  symm u v := by simp [edge, ne_comm]
  loopless v := by simp [edge]

def priorities : SyncLubyMIS.Tape 2 := fun _ v => ⟨v.val, by omega⟩

theorem sync_selects_one : SyncLubyMIS.decision edge priorities 3 0 = some false ∧
    SyncLubyMIS.decision edge priorities 3 1 = some true := by decide

theorem two_node_fair_mis :
    ∃ r : AsyncPath edge, r.IsFairExecution (asyncTasks edge priorities) ∧
      LocalSync.NoStops r ∧ (∀ v, asyncDecision (r.stateAt 0) v = none) ∧
      ∃ K, ∀ k ≥ K, asyncDecision (r.stateAt k) 0 = some false ∧
        asyncDecision (r.stateAt k) 1 = some true ∧
        SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) := by
  obtain ⟨r, fair, running⟩ := LocalSync.exists_stop_free_fair (lubySyncProtocol edge)
    (privateTape priorities)
  have atStart : ∀ v, asyncDecision (r.stateAt 0) v = none := by
    intro v
    have hsim := LocalSync.localSync_simulates_synchronous fair running
    have zero : localRound (r.stateAt 0) v = 0 := hsim.startZero v
    rw [asyncDecision_eq_sync fair.1 0 v, zero]
    rfl
  have complete : ∀ v, SyncLubyMIS.decision edge priorities 3 v ≠ none := by
    intro v
    fin_cases v <;> decide
  obtain ⟨K, output⟩ := async_mis_of_sync_success graph fair running 3 complete
  refine ⟨r, fair, running, atStart, K, fun k hk => ?_⟩
  obtain ⟨same, _, maximal⟩ := output k hk
  exact ⟨(same 0).trans sync_selects_one.1, (same 1).trans sync_selects_one.2, maximal⟩

/-- Equal priorities give neither participant a decision at the first phase boundary. -/
theorem equal_priorities_still_undecided :
    ∀ v : Fin 2, SyncLubyMIS.decision edge (fun _ _ => ⟨0, by decide⟩) 3 v = none := by decide

end Chapter16MISChecks

#print axioms Synchronizers.LocalSync.exists_stop_free_fair
#print axioms Synchronizers.LocalSync.common_timed_round
#print axioms Synchronizers.AsyncSyncMIS.lubySyncProtocol_run_eq
#print axioms Synchronizers.AsyncSyncMIS.localLubyState_eq_exec
#print axioms Synchronizers.AsyncSyncMIS.asyncDecision_eq_sync
#print axioms Synchronizers.AsyncSyncMIS.asyncDecision_persistent
#print axioms Synchronizers.AsyncSyncMIS.asyncDecision_independent
#print axioms Synchronizers.AsyncSyncMIS.asyncDecision_rejected_dominated_at_maxRound
#print axioms Synchronizers.AsyncSyncMIS.asyncDecision_rejected_dominated_of_all_decided
#print axioms Synchronizers.AsyncSyncMIS.asyncDecision_maximal_independent_of_all_decided
#print axioms Synchronizers.AsyncSyncMIS.exists_common_cut
#print axioms Synchronizers.AsyncSyncMIS.async_mis_of_sync_success
#print axioms Synchronizers.AsyncSyncMIS.almost_sure_async_maximal_independent_set
#print axioms Synchronizers.AsyncSyncMIS.async_mis_by_round_deadline
#print axioms Synchronizers.SessionLowerBound.hasSessions_special_bucket_lower_bound
#print axioms Synchronizers.SessionLowerBound.afl83_reordering_of_early_special_events
#print axioms Synchronizers.SessionLowerBound.afl83_special_event_lower_bound
#print axioms Synchronizers.SessionProtocolBound.nodeProj_map_eq_of_preserves_local
#print axioms Synchronizers.SessionProtocolBound.fifoMatching_causal_reordering
#print axioms Synchronizers.SessionProtocolBound.hasSessions_map
#print axioms Synchronizers.SessionProtocolBound.TimedBoundedExec.reorderedZeroDelay
#print axioms Synchronizers.SessionProtocolBound.solvesSessionsTimed_iff_untimed
#print axioms Synchronizers.SessionProtocolBound.ExactDelayRun.toAsyncTimedExec
#print axioms Synchronizers.SessionProtocolBound.afl83_protocol_s_session_lower_bound
#print axioms Synchronizers.SessionProtocolBound.afl83_protocol_s_session_lower_bound_of_untimed
#print axioms Chapter16MISChecks.two_node_fair_mis
#print axioms Chapter16MISChecks.equal_priorities_still_undecided
#print axioms Chapter16SessionChecks.late_nonspecial_does_not_help
#print axioms Chapter16FIFOCases.twoNodeExactDelayRun
#print axioms Chapter16FIFOCases.twoNode_hasOneSession
#print axioms Chapter16FIFOCases.twoNodeSolvesOne
#print axioms Chapter16FIFOCases.orphanRecv_not_fifo
#print axioms Chapter16FIFOCases.fifoInversion_not_fifo
#print axioms Chapter16FIFOCases.twoNodeAlg_not_solves_3_sessions
