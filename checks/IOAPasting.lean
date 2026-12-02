import DistributedAlgorithms.IOA.Pasting

open DistributedAlgorithms.IOA

namespace IOAPastingChecks

inductive Label where
  | pulse
  | tick (owner : Bool)
  | ghost
  deriving DecidableEq

open Label

def role (i : Bool) : Label → Role
  | pulse => if i then .input else .output
  | tick j => if i = j then .internal else .absent
  | ghost => .absent

def start (i : Bool) : Nat := if i then 10 else 0

/-- A participant may advance its counter by any positive amount. -/
def component (i : Bool) : Automaton Nat Label where
  role := role i
  initial s := s = start i
  step s a t := role i a ≠ .absent ∧ s < t
  initialized := ⟨_, rfl⟩
  step_labeled := And.left
  input_enabled := fun s _ ha => ⟨s+1, by simp [ha]⟩

theorem compatible : FamilyCompatible component where
  pairwise := by
    intro i j ne a
    cases a with
    | pulse | ghost => cases i <;> cases j <;> simp_all [component, role]
    | tick k => cases i <;> cases j <;> cases k <;> simp_all [component, role]
  finite_participation := by
    intro a
    exact ⟨[false, true].filter (fun i => signature (component i) a), by
      intro i
      cases i <;> simp [signature]⟩

noncomputable abbrev network := familyProduct component compatible

private theorem pulse_visible : external network pulse = true := by
  have hr := familyRole_of_participant component compatible false pulse
  change familyRole component pulse = .output at hr
  simp [external, network, familyProduct, hr]

private theorem pulses_over (xs : List Label) (onlyPulse : ∀ a ∈ xs, a = pulse) :
    (Word.ofList xs).Over (external network) := by
  intro n a he
  have hm : a ∈ xs := List.mem_of_getElem? he
  rw [onlyPulse a hm]
  exact pulse_visible

def supplied : Bool → Path Nat Label
  | false => Path.ofList 0 [(pulse, 3), (tick false, 8), (pulse, 9)]
  | true => Path.ofList 10 [(tick true, 11), (pulse, 14), (pulse, 29)]

private theorem supplied_execution (i : Bool) : (supplied i).IsExecution (component i) := by
  cases i <;> refine ⟨rfl, ?_⟩ <;> intro n a t he <;>
    match n with
    | 0 | 1 | 2 => cases Option.some.inj he; dsimp [component]; decide
    | n+3 => contradiction

private theorem supplied_agree (i : Bool) :
    (supplied i).observable (component i) = (Word.ofList [pulse, pulse]).filter (signature (component i)) := by
  cases i <;> rw [Path.observable_of_finite _ _ rfl, Word.filter_ofList] <;> rfl

/-- Two occurrences of the same shared label have different poststates in
both coordinates. Each private occurrence retains its place in its own path. -/
example : ∃ p : Path (Bool → Nat) Label, p.IsExecution network ∧
    p.observable network = Word.ofList [pulse, pulse] ∧
    p.project (component false) (fun s => s false) = supplied false ∧
    p.project (component true) (fun s => s true) = supplied true := by
  obtain ⟨p, hp, obs, proj⟩ := family_execution_pasting compatible
    (pulses_over [pulse, pulse] (by simp)) supplied supplied_execution supplied_agree
  exact ⟨p, hp, obs, proj false, proj true⟩

example : IsTrace network (Word.ofList [pulse, pulse]) :=
  family_trace_pasting compatible (pulses_over _ (by simp))
    (fun i => ⟨_, supplied_execution i, supplied_agree i⟩)

/-- Both components keep taking private steps after the last pulse. -/
def ticking (i : Bool) : Path Nat Label :=
  ⟨start i, Word.cons (pulse, start i + 1) (Word.ofStream (fun n => (tick i, start i + n + 2)))⟩

private theorem ticking_execution (i : Bool) : (ticking i).IsExecution (component i) := by
  refine ⟨rfl, ?_⟩
  intro n a t he
  match n with
  | 0 =>
    cases Option.some.inj he
    cases i <;> dsimp [component] <;> decide
  | n+1 =>
    cases Option.some.inj he
    cases n <;> simp [component, role, Path.stateAt, ticking, Word.cons, Word.ofStream]

private theorem ticking_agree (i : Bool) :
    (ticking i).observable (component i) = (Word.ofList [pulse]).filter (signature (component i)) := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap, Word.filterMap_ofList]
  let keep (e : Label × Nat) := Option.guard (external (component i)) e.1
  change (Word.cons _ (Word.ofStream _)).filterMap keep = _
  rw [Word.filterMap_cons]
  have tail : (Word.ofStream (fun n : Nat => (tick i, start i + n + 2))).filterMap keep =
      Word.ofList [] := Word.filterMap_eq_nil _ _ (by simp [keep, Word.ofStream, Option.guard,
        external, component, role])
  rw [tail]
  cases i <;> exact (Word.ofList_cons pulse []).symm

/-- Every witness pasting these paths has an event at each natural position. -/
example : ∃ p : Path (Bool → Nat) Label, p.IsExecution network ∧
    p.observable network = Word.ofList [pulse] ∧
    (∀ i, p.project (component i) (fun s => s i) = ticking i) ∧
    ∀ n, (p.events.get? n).isSome := by
  obtain ⟨p, hp, obs, proj⟩ := family_execution_pasting compatible
    (pulses_over [pulse] (by simp)) ticking ticking_execution ticking_agree
  refine ⟨p, hp, obs, proj, fun n => ?_⟩
  cases hn : p.events.get? n with
  | some e => rfl
  | none =>
    let f := Path.localEvent (component false) (fun s : Bool → Nat => s false)
    obtain ⟨xs, _, finite⟩ := Word.filterMap_finite_of_tail p.events f n
      (fun m hm => by simp [p.events.none_of_le hn hm])
    change (p.project (component false) (fun s => s false)).events = Word.ofList xs at finite
    rw [proj] at finite
    have stop : (ticking false).events.get? xs.length = none := by rw [finite]; simp [Word.ofList]
    cases len : xs.length <;> simp [len, ticking, Word.cons, Word.ofStream] at stop

/-- The ghost disappears from every local restriction. The product-external
alphabet condition rules it out even though those restrictions are traces. -/
example : (∀ i, IsTrace (component i) ((Word.ofList [ghost]).filter (signature (component i)))) ∧
    ¬ (Word.ofList [ghost]).Over (external network) ∧ ¬ IsTrace network (Word.ofList [ghost]) := by
  have absent : network.role ghost = .absent := (familyRole_absent_iff component ghost).2 (fun _ => rfl)
  have hidden : external network ghost = false := by simp [external, absent]
  refine ⟨?_, fun hw => by simpa [hidden] using hw 0 ghost rfl, ?_⟩
  · intro i
    let p := Path.ofList (start i) ([] : List (Label × Nat))
    refine ⟨p, ⟨rfl, fun _ _ _ he => by contradiction⟩, ?_⟩
    rw [Path.observable_of_finite _ _ (xs := []) rfl, Word.filter_ofList]
    rfl
  · rintro ⟨p, _, hp⟩
    have he : (p.observable network).get? 0 = some ghost := hp ▸ rfl
    obtain ⟨_, _, hs⟩ := (Word.filterMap_get?_iff ..).1 he
    obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp hs
    simp only [Option.guard] at hb
    split at hb <;> simp_all

/-- Countability includes the empty family, whose empty word is a trace. -/
example (A : Empty → Automaton Unit Label) (h : FamilyCompatible A) :
    IsTrace (familyProduct A h) (Word.ofList []) :=
  family_trace_pasting h (by simp [Word.Over, Word.ofList]) (fun i => nomatch i)

#print axioms family_external_word_filter
#print axioms family_action_interleaving
#print axioms family_execution_pasting
#print axioms family_trace_pasting

end IOAPastingChecks
