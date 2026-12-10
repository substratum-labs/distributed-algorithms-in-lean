import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedReport

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def isWorkSend : HybridBFS.Act Node Edge → Bool
  | .send _ _ => true
  | _ => false

def isSearchSend (a : Act Node Edge) : Bool :=
  (searchAction a).elim false isWorkSend

omit [DecidableEq Node] [DecidableEq Edge] in
def searchSendCount (r : Path (Config Node Edge) (Act Node Edge)) (n : Nat) : Nat :=
  Word.rank (fun k => (r.events.get? k).elim false (fun event => isSearchSend event.1)) n

theorem actual_prefix_projects_with_send_count
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    ∃ labels, Execution (HybridBFS.network G b old parents)
      (projectConfig G b old r.start) labels (projectConfig G b old (r.stateAt n)) ∧
        labels.countP isWorkSend = searchSendCount r n ∧ ∀ i, .stop i ∉ labels := by
  induction n with
  | zero => exact ⟨[],.nil _,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨labels,prefixRun,counts,clean⟩ := ih
    cases hit : r.events.get? n with
    | none =>
      refine ⟨labels,?_,?_,clean⟩
      · simpa [Path.stateAt,hit] using prefixRun
      · simpa [searchSendCount,Word.rank,hit] using counts
    | some event =>
      obtain ⟨a,t⟩ := event
      have projected := step_projects (run.2 _ _ _ hit) (actual_frontier_invariant run n)
      rw [Path.poststate hit]
      cases kept : searchAction a with
      | none =>
        simp only [kept] at projected
        refine ⟨labels,projected.symm ▸ prefixRun,?_,clean⟩
        simpa [searchSendCount,Word.rank,hit,isSearchSend,kept] using counts
      | some search =>
        simp only [kept] at projected
        refine ⟨labels++[search],prefixRun.snoc projected,?_,?_⟩
        · simpa [List.countP_append,searchSendCount,Word.rank,hit,isSearchSend,kept] using counts
        · intro i member
          rw [List.mem_append,List.mem_singleton] at member
          rcases member with earlier | stop
          · exact clean i earlier
          · subst search
            have physical : a = .stop i := by
              cases a with
              | stop j => cases Option.some.inj kept; rfl
              | send e frame | receive e frame =>
                cases frame with
                | acknowledgment => contradiction
                | work job => cases job <;> simp [searchAction] at kept
              | respond | internal => contradiction
              | invoke _ impossible => exact impossible.elim
            exact live n i t (physical ▸ hit)

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem send_count_list {start : HybridBFS.Config Node Edge}
    (events : List (HybridBFS.Act Node Edge × HybridBFS.Config Node Edge))
    {n : Nat} (inside : n ≤ events.length) :
    PointToPoint.sendCount (Path.ofList start events) n = ((events.take n).map Prod.fst).countP isWorkSend := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have present : n < events.length := inside
    have hit : (Path.ofList start events).events.get? n = some events[n] := by
      change events[n]? = some events[n]
      rw [List.getElem?_eq_getElem present]
    rw [List.take_succ_eq_append_getElem present,List.map_append,List.countP_append]
    unfold PointToPoint.sendCount at *
    rw [Word.count_succ,ih present.le,hit]
    cases which : events[n].1 <;> simp [isWorkSend,which]

variable [Fintype Edge]

/-- The actual controller's search transmissions retain the width-times-
edges bound. Wake, registration and acknowledgment frames are erased from this count. -/
theorem controller_search_message_bound (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (n : Nat) :
    searchSendCount r n ≤ Fintype.card Edge*b.width := by
  obtain ⟨labels,exec,counts,exec_stop_free⟩ := actual_prefix_projects_with_send_count run live n
  -- Work stops only appear as projections of actual stop events. Make
  -- the stop-free witness part of the counted induction.
  obtain ⟨events,kept,legal,_⟩ := exec.exists_path
  let q := Path.ofList (projectConfig G b old r.start) events
  have workRun : q.IsExecution (HybridBFS.network G b old parents) := ⟨initial_projects run.1,legal⟩
  have good : HybridBFS.NoStops q := by
    intro k i s hit
    have member : .stop i ∈ labels := by
      change events[k]? = some (.stop i,s) at hit
      exact kept ▸ List.mem_map.mpr ⟨(.stop i,s),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩
    exact exec_stop_free i member
  have bound := work_message_bound workRun good oldWithin events.length
  have total := send_count_list (start := projectConfig G b old r.start) events le_rfl
  rw [List.take_length,kept,counts] at total
  exact total ▸ bound



end DistributedAlgorithms.HybridBFS.Integrated

