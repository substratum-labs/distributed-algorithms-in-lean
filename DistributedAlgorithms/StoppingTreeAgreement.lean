import DistributedAlgorithms.StoppingTreeLookup

namespace DistributedAlgorithms.StoppingTree
open StoppingConsensus
variable {n : Nat} {V : Type}

/-- One report history includes actual remote transmissions and surviving local copies. -/
inductive Report (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (a : V) :
    Fin n → List (Fin n) → Prop where
  | root (q) : x q = a → Report x s g a q []
  | extend {p q l} : Report x s g a p l → p ∉ l → live s (l.length+1) q = true →
      (p=q ∨ emitted s g l.length p q = true) → Report x s g a q (l++[p])

theorem Report.origin {x : Fin n → V} {s : Schedule n} {g : PartialSends n} {a : V}
    {q l} (hist : Report x s g a q l) : x (l.head?.getD q) = a := by
  induction hist with
  | root p own => exact own
  | @extend p q l _ _ _ _ ih =>
    cases l <;> simpa using ih

/-- A nonempty slot has the corresponding first input and the real, time-indexed history. -/
theorem report_history (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f t : Nat)
    (q : Fin n) (l : List (Fin n)) (a : V) (seen : treeRun x s g f t q l = some a) :
    Report x s g a q l ∧ l ∈ paths n l.length ∧ l.length ≤ t := by
  induction t generalizing q l with
  | zero =>
    cases l with
    | nil => exact ⟨.root q (by simpa [treeRun] using seen),by simp [paths],by simp⟩
    | cons b u => simp [treeRun] at seen
  | succ h ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
    · exact ⟨.root q (Option.some.inj ((lookup_root x s g f _ q).symm.trans seen)),
        by simp [paths],by simp⟩
    · simp only [List.concat_eq_append] at *
      rw [lookup_received] at seen
      split at seen
      · rename_i hit
        obtain ⟨_,alive,gate,mem,fresh⟩ := hit
        have len := path_length mem
        obtain ⟨hist,_,_⟩ := ih _ _ seen
        exact ⟨.extend hist fresh (len ▸ alive) (len ▸ gate),by simpa [len] using path_extend mem fresh,
          by simp [len]⟩
      · obtain ⟨hist,mem,le⟩ := ih _ _ seen
        exact ⟨hist,mem,by omega⟩

/-- A first-arrival certificate in the full-set execution materializes in this actual tree. -/
theorem route_in_tree [DecidableEq V] {x : Fin n → V} {s : Schedule n} {g : PartialSends n}
    {a : V} {t q l} (route : Route x s g a t q l) (f : Nat) (time : t ≤ f+1) :
    l ∈ paths n t ∧ treeRun x s g f t q l = some a := by
  induction route with
  | start p own => exact ⟨by simp [paths],by simp [treeRun,own]⟩
  | @step h p q l _ sent alive fresh ih =>
    obtain ⟨mem,seen⟩ := ih (by omega)
    exact ⟨path_extend mem fresh,by rw [lookup_received]; simp [show h<f+1 by omega,alive,sent,mem,fresh,seen]⟩

private theorem report_in_full [DecidableEq V] {x : Fin n → V} {s : Schedule n} {g : PartialSends n}
    {a : V} {q l} (hist : Report x s g a q l) : a ∈ run x s g l.length q := by
  induction hist with
  | root p own => simp [run,own]
  | @extend p q l _ _ alive gate ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    apply (received_iff _ _ _ _ _ alive _).mpr
    rcases gate with rfl | remote
    · exact .inl ih
    · exact .inr ⟨p,remote,ih⟩

/-- Root and every installed level through this boundary, ignoring bottom slots. -/
def learnedValues (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f t : Nat)
    (q : Fin n) : List V :=
  ((List.range (min t (f+1)+1)).flatMap (paths n)).filterMap (treeRun x s g f t q)

private theorem tree_of_full [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f t : Nat) (q : Fin n) (a : V) (time : t ≤ f+1) (mem : a ∈ run x s g t q) :
    ∃ l, l ∈ paths n l.length ∧ l.length ≤ t ∧ treeRun x s g f t q l = some a := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j < t, a ∈ run x s g j q
    · obtain ⟨j,lt,m⟩ := earlier
      obtain ⟨l,hl,le,seen⟩ := ih j lt (by omega) m
      have keep (k) (after : j ≤ k) : treeRun x s g f k q l = some a := by
        induction after with
        | refl => exact seen
        | step hk step => rw [lookup_retained _ _ _ _ _ _ _ (Nat.le_trans le hk),step]
      exact ⟨l,hl,by omega,keep t (by omega)⟩
    · have alive : live s t q = true := by
        cases t with
        | zero => cases eq : s q <;> simp [live,eq]
        | succ h =>
          cases eq : live s (h+1) q
          · rw [stopped_state_frozen _ _ _ _ _ eq] at mem
            exact False.elim (earlier ⟨h,by omega,mem⟩)
          · rfl
      obtain ⟨l,route,len,_,_,_⟩ := first_route x s g a t q alive
        ⟨mem,fun j lt m => earlier ⟨j,lt,m⟩⟩
      obtain ⟨hl,seen⟩ := route_in_tree route f time
      exact ⟨l,len ▸ hl,by omega,seen⟩

theorem learned_values_match_full [DecidableEq V] (x : Fin n → V) (s : Schedule n)
    (g : PartialSends n) (f t : Nat) (q : Fin n) (a : V) (time : t ≤ f+1) :
    a ∈ learnedValues x s g f t q ↔ a ∈ run x s g t q := by
  simp only [learnedValues,List.mem_filterMap,List.mem_flatMap,List.mem_range,Nat.min_eq_left time]
  constructor
  · rintro ⟨l,_,seen⟩
    obtain ⟨hist,_,le⟩ := report_history _ _ _ _ _ _ _ _ seen
    have member := report_in_full hist
    have persist (u) (later : l.length ≤ u) : a ∈ run x s g u q := by
      induction later with
      | refl => exact member
      | step _ ih => exact retains _ _ _ _ _ _ ih
    exact persist t le
  · intro mem
    obtain ⟨l,hl,le,seen⟩ := tree_of_full _ _ _ _ _ _ _ time mem
    exact ⟨l,⟨l.length,by omega,hl⟩,seen⟩

def treeDecision [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f : Nat) (q : Fin n) : Option V :=
  if live s (f+1) q then some (decideValue d (learnedValues x s g f (f+1) q)) else none

theorem decision_matches_full [DecidableEq V] (x : Fin n → V) (s : Schedule n)
    (g : PartialSends n) (d : V) (f : Nat) (q : Fin n) :
    treeDecision x s g d f q = decision x s g d f q := by
  simp only [treeDecision,decision]
  congr 2
  exact decideValue_ext d (fun a => learned_values_match_full _ _ _ _ _ _ a (by omega))

theorem agreement [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f : Nat) (budget : (events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : treeDecision x s g d f u = some a) (dv : treeDecision x s g d f v = some b) : a = b := by
  rw [decision_matches_full] at du dv
  exact StoppingConsensus.agreement _ _ _ _ _ budget _ _ _ _ du dv

theorem unanimous_validity [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d a : V) (all : ∀ i, x i = a) (f : Nat) (q : Fin n) (alive : live s (f+1) q = true) :
    treeDecision x s g d f q = some a := by
  rw [decision_matches_full]
  exact StoppingConsensus.unanimous_validity _ _ _ _ _ all _ _ alive

def treeObserve [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f t : Nat) (q : Fin n) : Option V :=
  if f+1 ≤ t then treeDecision x s g d f q else none

theorem observation_matches_full [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f t : Nat) (q : Fin n) : treeObserve x s g d f t q = observe x s g d f t q := by
  simp [treeObserve,observe,decision_matches_full]

theorem termination [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f : Nat) (q : Fin n) (never : s q = none) :
    ∃ a, ∀ t ≥ f+1, treeObserve x s g d f t q = some a := by
  simpa only [observation_matches_full] using StoppingConsensus.termination x s g d f q never

end DistributedAlgorithms.StoppingTree
