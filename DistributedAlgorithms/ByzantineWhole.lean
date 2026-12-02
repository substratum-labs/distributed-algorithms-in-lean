import DistributedAlgorithms.ByzantineCover
namespace DistributedAlgorithms.ByzantineTree

def mapExecution {n : Nat} {A B : Type} (g : A → B) (e : Execution n A) : Execution n B where
  input p := g (e.input p)
  good := e.good
  fallback := g e.fallback
  faultyWire t q p l := (e.faultyWire t q p l).map (Option.map g)
private theorem slot_map {A B : Type} (g : A → B) (d : A) (ls : List (Option A)) :
    (normalizeSlot (ls.map (Option.map g))).getD (g d) = g ((normalizeSlot ls).getD d) := by
  cases ls with
  | nil => rfl
  | cons v vs =>
    cases vs with
    | nil => cases v <;> rfl
    | cons w ws => cases v <;> rfl
theorem history_map {n : Nat} {A B : Type} (g : A → B) (e : Execution n A)
    (t : Nat) (q : Fin n) (l : List (Fin n)) :
    history (mapExecution g e) t q l = g (history e t q l) := by
  induction t generalizing q l with
  | zero =>
    by_cases empty : l=[]
    · simp [empty,history,mapExecution]
    · simp [empty,history,mapExecution]
  | succ t ih =>
    by_cases active : l.length=t+1 ∧ l.Nodup
    · obtain ⟨len,nd⟩ := active
      rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
      · simp at len
      · simp only [List.concat_eq_append,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at *
        have parts := List.nodup_append.mp nd
        have fresh : p ∉ u := fun m => parts.2.2 p m p (by simp) rfl
        rw [history_fresh _ _ _ _ _ len parts.1 fresh,history_fresh _ _ _ _ _ len parts.1 fresh]
        cases hg : e.good p
        · simpa only [mapExecution,hg,Bool.false_eq_true,↓reduceIte] using slot_map g e.fallback (e.faultyWire t q p u)
        · simpa only [mapExecution,hg,↓reduceIte] using ih p u
    · simpa only [history,active,↓reduceIte] using ih q l

/-- Canonical wire grammar: one entry for each distinct-name path of length `h`
    excluding `sender`, in any order; each payload may be null. Omission,
    duplicate, extra, missing, and wrong-depth keys reject the entire packet.
    Rejection remains distinct from a valid packet containing a null slot.
    Other wire encodings are not specified. -/
def parsePacket {n : Nat} {V : Type} (h : Nat) (sender : Fin n)
    (msg : Option (List (List (Fin n) × Option V))) : Option (List (List (Fin n) × Option V)) :=
  let expected := (StoppingTree.paths n h).filter (fun u => sender ∉ u)
  match msg with
  | none => none
  | some entries => if (entries.map Prod.fst).isPerm expected then some entries else none

def wholeLookup {n : Nat} {V : Type} (h : Nat) (sender : Fin n)
    (msg : Option (List (List (Fin n) × Option V))) (l : List (Fin n)) : Option V :=
  (parsePacket h sender msg).bind fun entries => (entries.lookup l).join

def rawExecution {n : Nat} {V : Type} (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) : Execution n (Option V) where
  input i := some (x i)
  good := good
  fallback := none
  faultyWire t q p l := [some (wholeLookup t p (wire t q p) l)]

theorem whole_honest {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → Option V) (l : List (Fin n)) (ok : l.length=h ∧ l.Nodup ∧ p∉l) :
    wholeLookup h p (some (honestBundle h p tree)) l = tree l := by
  have keys : (honestBundle h p tree).map Prod.fst = (StoppingTree.paths n h).filter (fun u => p ∉ u) := by
    unfold honestBundle
    rw [List.map_map]
    exact List.map_id _
  have same (xs : List (List (Fin n))) : xs.isPerm xs = true := List.isPerm_iff.mpr (List.Perm.refl _)
  simp [wholeLookup,parsePacket,keys,same,honestBundle_lookup,ok]

/-- Self is a local copy. Every remote transmission passes through whole-packet
    validation, including honest bundles. -/
def wholeHistory {n : Nat} {V : Type} (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) :
    Nat → Fin n → List (Fin n) → Option V
  | 0,q,l => if l=[] then some (x q) else none
  | h+1,q,l =>
    if l.length=h+1 ∧ l.Nodup then
      match l.getLast? with
      | none => none
      | some p =>
        if good p && p == q then wholeHistory x good wire h q l.dropLast
        else
          let msg := if good p then some (honestBundle h p (wholeHistory x good wire h p)) else wire h q p
          wholeLookup h p msg l.dropLast
    else wholeHistory x good wire h q l

theorem whole_history_eq {n : Nat} {V : Type} (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V)))
    (t : Nat) (q : Fin n) (l : List (Fin n)) :
    wholeHistory x good wire t q l = history (rawExecution x good wire) t q l := by
  induction t generalizing q l with
  | zero => rfl
  | succ h ih =>
    by_cases active : l.length=h+1 ∧ l.Nodup
    · obtain ⟨len,nd⟩ := active
      rcases List.eq_nil_or_concat l with rfl | ⟨u,p,rfl⟩
      · simp at len
      · simp only [List.concat_eq_append,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at *
        have a := List.nodup_append.mp nd
        have fresh : p∉u := fun m => a.2.2 p m p (by simp) rfl
        rw [history_fresh _ _ _ _ _ len a.1 fresh]
        cases gp : good p
        · simp [wholeHistory,nd,len,gp,rawExecution,normalizeSlot]
        · by_cases same : p = q
          · subst q
            simpa [wholeHistory,nd,len,gp,rawExecution] using ih p u
          · simpa [wholeHistory,nd,len,gp,same,rawExecution,whole_honest _ _ _ u ⟨len,a.1,fresh⟩] using ih p u
    · simpa only [wholeHistory,history,active,↓reduceIte] using ih q l

def wholeDecision {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) (q : Fin n) : V :=
  resolve (fun l => (wholeHistory x good wire (f+1) q l).getD d) d (f+1) []
theorem whole_decision_alignment {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) (q : Fin n) :
    wholeDecision d f x good wire q = decision (mapExecution (fun a => a.getD d) (rawExecution x good wire)) f q := by
  unfold wholeDecision decision
  have eq := funext (history_map (fun a => a.getD d) (rawExecution x good wire) (f+1) q)
  simp only [whole_history_eq]
  rw [eq]
  rfl

theorem whole_agreement {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V)))
    (size : 3*f<n) (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (q r : Fin n) (_hq : good q=true) (_hr : good r=true) :
    wholeDecision d f x good wire q = wholeDecision d f x good wire r := by
  rw [whole_decision_alignment,whole_decision_alignment]
  exact agreement_via_honest_cover _ f size budget q r

theorem whole_unanimity {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V)))
    (size : 3*f<n) (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (v : V) (inputs : ∀ p, good p=true → x p=v) (q : Fin n) (hq : good q=true) :
    wholeDecision d f x good wire q = v := by
  rw [whole_decision_alignment]
  exact honest_unanimity _ f size budget v inputs q hq

def wholeObserve {n : Nat} {V : Type} [DecidableEq V] (d : V) (f t : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) (q : Fin n) : Option V :=
  if f+1 ≤ t then some (wholeDecision d f x good wire q) else none

theorem whole_termination {n : Nat} {V : Type} [DecidableEq V] (d : V) (f : Nat)
    (x : Fin n → V) (good : Fin n → Bool)
    (wire : Nat → Fin n → Fin n → Option (List (List (Fin n) × Option V))) (q : Fin n) :
    (∀ t < f+1, wholeObserve d f t x good wire q = none) ∧
    (∀ t ≥ f+1, wholeObserve d f t x good wire q = some (wholeDecision d f x good wire q)) := by
  exact ⟨fun _ h => by simp [wholeObserve,Nat.not_le_of_gt h], fun _ h => by simp [wholeObserve,h]⟩
end DistributedAlgorithms.ByzantineTree
