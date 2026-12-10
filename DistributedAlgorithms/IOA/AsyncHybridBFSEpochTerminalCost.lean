import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalOutput

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem terminal_pending_stays_empty {frozen s t : Config Node Edge} {a : Act Node Edge}
    (terminal : Terminal G root frozen s) (step : (network G root width).step s a t)
    (live : ∀ j, a ≠ .stop j) (e : Edge)
    (done : (node s (G.source e)).finished = true) (empty : (node s (G.source e)).finishPending e = false) :
    (node t (G.source e)).finishPending e = false := by
  have legal := terminal_step_kind terminal step live
  by_cases here : actor G a = G.source e
  · cases legal with
    | send d tag post =>
      change G.source d = G.source e at here
      rw [here] at post
      rw [post]
      by_cases same : d = e
      · subst d
        simp
      · change Function.update (node s (G.source e)).finishPending d false e = false
        rwa [Function.update_of_ne (Ne.symm same)]
    | receive d tag _ =>
      change G.target d = G.source e at here
      have physical : localStep G root width (G.target d) (node s (G.target d))
          (.receive d ⟨tag,.finish⟩) (node t (G.target d)) := actor_step step
      have post := physical.2
      rw [here] at post
      rw [post]
      simpa [receivePacket,done] using empty
    | respond i d known fresh post =>
      change i = G.source e at here
      rw [here] at post
      rw [post]
      exact empty
  · rwa [other_endpoint step here]

/-- The finish send clears its port and that port is never re-queued
once its source has finished. -/
theorem terminal_send_at_most_once (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n)) {e : Edge} {j k : Nat}
    (after : n < j) (later : j < k) {tag tag' : Nat} {s u : Config Node Edge}
    (first : r.events.get? j = some (.send e ⟨tag,.finish⟩,s))
    (second : r.events.get? k = some (.send e ⟨tag',.finish⟩,u)) : False := by
  have initial : localStep G root width (G.source e) (node (r.stateAt j) (G.source e))
      (.send e ⟨tag,.finish⟩) (node s (G.source e)) := actor_step (run.2 _ _ _ first)
  have done : (node (r.stateAt j) (G.source e)).finished = true := initial.2.2.2.1
  have cleared : (node (r.stateAt (j+1)) (G.source e)).finishPending e = false := by
    rw [Path.poststate first,initial.2.2.2.2.2]
    simp
  have permanent : (node (r.stateAt k) (G.source e)).finishPending e = false := by
    have interval : j+1 ≤ k := later
    clear later second
    induction k, interval using Nat.le_induction with
    | base => exact cleared
    | succ k before ih =>
      cases event : r.events.get? k with
      | none => simpa [Path.stateAt,event] using ih
      | some event₀ =>
        obtain ⟨a,v⟩ := event₀
        rw [Path.poststate event]
        have past : n < k := by omega
        exact terminal_pending_stays_empty (terminal_from_root_finish run noStops finish cut k past)
          (run.2 _ _ _ event) (fun i same => noStops k i v (same ▸ event)) e
          (finished_persists run (by omega) done) ih
  have final : localStep G root width (G.source e) (node (r.stateAt k) (G.source e))
      (.send e ⟨tag',.finish⟩) (node u (G.source e)) := actor_step (run.2 _ _ _ second)
  have pending : (node (r.stateAt k) (G.source e)).finishPending e = true := final.2.2.2.2.1
  rw [permanent] at pending
  contradiction

omit [DecidableEq Node] in
def terminalSendsOn (r : Path (Config Node Edge) (Act Node Edge)) (first : Nat) (e : Edge) : Nat → Nat :=
  Word.rank fun k =>
    match r.events.get? (first+k) with
    | some (.send d _,_) => decide (d = e)
    | _ => false

theorem terminal_sends_on_bound (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n)) (e : Edge) (length : Nat) :
    terminalSendsOn r (n+1) e length ≤ 1 := by
  induction length with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let charged := fun l =>
      match r.events.get? (n+1+l) with
      | some (.send d _,_) => decide (d = e)
      | _ => false
    change Word.rank charged (k+1) ≤ 1
    rw [Word.rank]
    cases billed : charged k with
    | false => simpa [terminalSendsOn,charged,billed] using ih
    | true =>
      have actual (l : Nat) (selected : charged l = true) :
          ∃ tag s, r.events.get? (n+1+l) = some (.send e ⟨tag,.finish⟩,s) := by
        cases hit : r.events.get? (n+1+l) with
        | none => simp [charged,hit] at selected
        | some event =>
          obtain ⟨a,s⟩ := event
          have move := run.2 _ _ _ hit
          have terminal := terminal_from_root_finish run noStops finish cut (n+1+l) (by omega)
          have kind := terminal_step_kind terminal move (fun i same => noStops _ i s (same ▸ hit))
          cases kind with
          | receive | respond => simp [charged,hit] at selected
          | send d tag _ =>
            have here : d = e := by simpa [charged,hit] using selected
            subst d
            exact ⟨tag,s,rfl⟩
      obtain ⟨tag,s,now⟩ := actual k billed
      have noPrevious (l : Nat) (before : l < k) : charged l = false := by
        cases prior : charged l
        · rfl
        · obtain ⟨tag',u,sent⟩ := actual l prior
          exact (terminal_send_at_most_once run noStops finish cut (by omega) (by omega) sent now).elim
      have zero : Word.rank charged k = 0 := by
        have below (l : Nat) (bound : l ≤ k) : Word.rank charged l = 0 := by
          induction l with
          | zero => rfl
          | succ l ih =>
            rw [Word.rank,ih (Nat.le_of_succ_le bound),noPrevious l bound]
            rfl
        exact below k le_rfl
      simp [zero]

variable [Fintype Edge]

/-- All physical sends after root finish are terminal sends. There is
at most one on each port, even when counting an arbitrary finite prefix. -/
theorem terminal_total_sends_bound (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n)) (length : Nat) :
    (∑ e : Edge, terminalSendsOn r (n+1) e length) ≤ Fintype.card Edge := by
  calc
    _ ≤ ∑ _ : Edge, (1 : Nat) := Finset.sum_le_sum (fun e _ => terminal_sends_on_bound run noStops finish cut e length)
    _ = _ := by simp


end DistributedAlgorithms.HybridBFS.Epochs

