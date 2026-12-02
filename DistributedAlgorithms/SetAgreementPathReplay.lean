import DistributedAlgorithms.IteratedCrashOverlap
import DistributedAlgorithms.SetAgreementDecisions

/-! # Replaying a whole crash path at its chronological boundaries

A one-round image specifies which rows remain and which old rows each receiver
heard. Append that outcome to a physical execution at its current boundary.
Keeping old stops and earlier fragments fixes every named history in the prefix.
-/

namespace DistributedAlgorithms.SetAgreementLowerBound

open SetAgreementRounds IteratedCrashOverlap
open SetAgreementDecisions (histories histories_domain)
open GraphStopping (Execution)
open StoppingConsensus (live emitted)
open StoppingRounds (stopped)

universe u
variable {n : Nat} {V L : Type u}

/-- Stop a previously permanent sender at this boundary if it disappears.
At that boundary its final sends are read from the receiver-indexed views. -/
def appendOutcome (e : Execution n V) (t : Nat) (Q : Output n L) : Execution n V where
  input := e.input
  stop p := match e.stop p with
    | some d => some d
    | none => if (Q p).isSome then none else some t
  fragment j := if j = t then viewFragment Q t else e.fragment j

private theorem live_prefix (e : Execution n V) (Q : Output n L) {j t : Nat} (h : j ≤ t) (p) :
    live (appendOutcome e t Q).stop j p = live e.stop j p := by
  cases hs : e.stop p <;> cases hr : Q p <;> simp [appendOutcome, live, hs, hr, h]

private theorem emitted_prefix (e : Execution n V) (Q : Output n L) {j t : Nat} (h : j < t) (u p) :
    emitted (appendOutcome e t Q).stop (appendOutcome e t Q).fragment j u p =
      emitted e.stop e.fragment j u p := by
  cases hs : e.stop u <;> cases hr : Q u <;> simp [appendOutcome, emitted, hs, hr, h, h.ne]

/-- Every named history at every earlier boundary is preserved. -/
theorem histories_append_prefix (e : Execution n V) (Q : Output n L) (t j : Nat) (h : j ≤ t) :
    histories (appendOutcome e t Q) j = histories e j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have earlier : j < t := by omega
    have inbox (p) : received (histories e j) (appendOutcome e t Q).stop
        (appendOutcome e t Q).fragment j p = received (histories e j) e.stop e.fragment j p := by
      funext u
      simp only [received, emitted_prefix e Q earlier]
    funext p
    simp only [histories, step, ih earlier.le, live_prefix e Q h, inbox]
    rfl

/-- A finite prefix has assigned stop times only for rows already lost. -/
private def PastStops (e : Execution n V) (t : Nat) := ∀ p d, e.stop p = some d → d < t

private theorem past_append (e : Execution n V) {t : Nat} (past : PastStops e t) (Q : Output n L) :
    PastStops (appendOutcome e t Q) (t+1) := by
  intro p d hd
  cases hs : e.stop p with
  | some i =>
    have eq : i = d := by simpa [appendOutcome, hs] using hd
    exact eq ▸ Nat.lt_succ_of_lt (past p i hs)
  | none =>
    cases hr : Q p <;> simp_all [appendOutcome]

private theorem stop_none_of_row (e : Execution n V) {t : Nat} (past : PastStops e t)
    {p a} (row : histories e t p = some a) : e.stop p = none := by
  have alive := histories_domain e t p
  cases hs : e.stop p with
  | none => rfl
  | some d => simp [row, live, hs, Nat.not_le.mpr (past p d hs)] at alive

private theorem replay_step (e : Execution n V) {t b : Nat} (past : PastStops e t)
    {Q : Output n (SetAgreementDecisions.History n V t)} (img : Image b (histories e t) Q) :
    histories (appendOutcome e t Q) (t+1) = Q := by
  let e' := appendOutcome e t Q
  have alive (p) : live e'.stop (t+1) p = (Q p).isSome := by
    cases hp : Q p with
    | some row =>
      have own := img.face p row.1 (by simp [survivors, hp])
      simp [e', appendOutcome, live, stop_none_of_row e past own, hp]
    | none =>
      cases hs : e.stop p with
      | none => simp [e', appendOutcome, live, hs, hp]
      | some d =>
        have := past p d hs
        simp [e', appendOutcome, live, hs, show ¬t+1 ≤ d by omega]
  change step (histories e' t) e'.stop e'.fragment t = Q
  rw [histories_append_prefix e Q t t le_rfl]
  funext p
  cases hp : Q p with
  | none => simp [step, alive, hp]
  | some row =>
    obtain ⟨a, W⟩ := row
    have own : survivors Q p = some a := by simp [survivors, hp]
    have label := img.face p a own
    obtain ⟨lower, upper⟩ := img.views p a W hp
    suffices view : received (histories e t) e'.stop e'.fragment t p = W by
      simp [step, alive, hp, label, view]
    funext u
    by_cases self : u = p
    · subst u
      simp [received, label, lower p a own]
    · cases hu : Q u with
      | some row =>
        have member : survivors Q u = some row.1 := by simp [survivors, hu]
        have old := img.face u _ member
        simp [received, emitted, e', appendOutcome, stop_none_of_row e past old, hu, self,
          old, lower u _ member]
      | none =>
        cases hw : W u with
        | some v =>
          have old := upper u v hw
          simp [received, emitted, e', appendOutcome, stop_none_of_row e past old, hu, self,
            viewFragment, hp, hw, old]
        | none =>
          cases hs : e.stop u with
          | none => simp [received, emitted, e', appendOutcome, hs, hu, self, viewFragment, hp, hw]
          | some d =>
            have late := past u d hs
            simp [received, emitted, e', appendOutcome, hs, self, Nat.not_lt.mpr late.le, late.ne']

private theorem stopped_add_present (e : Execution n V) {t : Nat} (past : PastStops e t) :
    (stopped e.stop).length + (ids (histories e t)).card = n := by
  have missing : (stopped e.stop).toFinset = (ids (histories e t))ᶜ := by
    ext p
    cases hs : e.stop p with
    | none => simp [stopped, ids, histories_domain, live, hs]
    | some d => simp [stopped, ids, histories_domain, live, hs, Nat.not_le.mpr (past p d hs)]
  have nodup : (stopped e.stop).Nodup := (List.nodup_finRange n).filter (fun p => (e.stop p).isSome)
  rw [← List.toFinset_card_of_nodup nodup, missing, Finset.card_compl, Fintype.card_fin]
  have bound := (ids (histories e t)).card_le_univ
  simp only [Fintype.card_fin] at bound
  omega

private theorem append_budget (e : Execution n V) {t b : Nat} (past : PastStops e t)
    {Q : Output n (SetAgreementDecisions.History n V t)} (img : Image b (histories e t) Q) :
    (stopped (appendOutcome e t Q).stop).length ≤ (stopped e.stop).length + b := by
  have before := stopped_add_present e past
  have after := stopped_add_present _ (past_append e past Q)
  rw [replay_step e past img] at after
  have dom : ids (survivors Q) = ids Q := by
    ext p
    simp [ids, survivors]
  have budget := img.budget
  rw [dom] at budget
  apply Nat.le_of_add_le_add_right (b := (ids Q).card)
  calc
    _ = (stopped e.stop).length + (ids (histories e t)).card := after.trans before.symm
    _ ≤ _ := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (by omega) _

-- The label type at the current boundary can itself be the seed of the
-- fold. Advancing one round preserves the type definitionally.
private theorem history_type (n : Nat) (V : Type u) (bs : List Nat) (t j : Nat)
    (time : j = bs.length + t) :
    History n bs (SetAgreementDecisions.History n V t) = SetAgreementDecisions.History n V j := by
  induction bs generalizing t with
  | nil =>
    have eq : j = t := by simpa using time
    cases eq
    rfl
  | cons b bs ih =>
    exact ih (t+1) (by simp only [List.length_cons] at time; omega)

/-- The conversion depends only on the two indices of a history, so any
shared named vertex has the same decision-protocol observation in every cell. -/
def timedHistory (bs : List Nat) {r : Nat} (len : bs.length = r) (a : History n bs V) :
    SetAgreementDecisions.History n V r := cast (history_type n V bs 0 r (by omega)) a

private theorem replay_from (bs : List Nat) (e : Execution n V) (t j : Nat)
    (time : j = bs.length+t) (past : PastStops e t) {T}
    (path : Path bs (histories e t) T) : ∃ run : Execution n V,
      run.input = e.input ∧ PastStops run j ∧
      (stopped run.stop).length ≤ (stopped e.stop).length + bs.sum ∧
      (∀ i ≤ t, histories run i = histories e i) ∧
      ∀ p, histories run j p = (T p).map (cast (history_type n V bs t j time)) := by
  induction bs generalizing e t with
  | nil =>
    have eq : j = t := by simpa using time
    cases eq
    obtain rfl : T = histories e j := path
    refine ⟨e, rfl, past, by simp, fun _ _ => rfl, fun p => ?_⟩
    change histories e j p = (histories e j p).map id
    simp
  | cons b bs ih =>
    obtain ⟨Q, stepQ, rest⟩ := path
    have img := image_of_reachable stepQ
    let e' := appendOutcome e t Q
    have next : histories e' (t+1) = Q := replay_step e past img
    have endTime : j = bs.length + (t+1) := by simp only [List.length_cons] at time; omega
    obtain ⟨run, inputs, finalStops, budget, kept, endpoint⟩ :=
      ih e' (t+1) endTime (past_append e past Q) (next.symm ▸ rest)
    refine ⟨run, inputs, finalStops, ?_, ?_, endpoint⟩
    · have first := append_budget e past img
      change (stopped e'.stop).length ≤ _ at first
      simp only [List.sum_cons]
      omega
    · intro i hi
      exact (kept i (by omega)).trans (histories_append_prefix e Q t i hi)

/-- Realize the *entire* endpoint on the original input assignment. Every
stop lies in one of the rounds traversed, so every final row stays permanent. -/
theorem realize_path (x : Fin n → V) (bs : List Nat) {r : Nat} (len : bs.length = r) {T}
    (path : Path bs (fun p => some (x p)) T) : ∃ e : Execution n V,
      e.input = x ∧ (stopped e.stop).length ≤ bs.sum ∧
      (∀ p, e.stop p = none ↔ (T p).isSome) ∧
      ∀ p, histories e r p = (T p).map (timedHistory bs len) := by
  obtain ⟨e, inputs, past, budget, _, endpoint⟩ :=
    replay_from bs (faultFree x) 0 r (by omega) (by simp [PastStops, faultFree]) path
  change ∀ p, histories e r p = (T p).map (timedHistory bs len) at endpoint
  refine ⟨e, inputs, by simpa [stopped, faultFree] using budget, ?_, endpoint⟩
  intro p
  have dom := histories_domain e r p
  rw [endpoint] at dom
  rw [Option.isSome_map] at dom
  cases hs : e.stop p with
  | none => simpa [live, hs] using dom.symm
  | some d => simpa [live, hs, Nat.not_le.mpr (past p d hs)] using dom.symm

end DistributedAlgorithms.SetAgreementLowerBound
