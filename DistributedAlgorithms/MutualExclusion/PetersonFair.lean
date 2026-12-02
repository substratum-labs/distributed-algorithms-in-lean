import DistributedAlgorithms.MutualExclusion.PetersonMachine
import DistributedAlgorithms.MutualExclusion.BoundedBypass

namespace DistributedAlgorithms.MutualExclusion.Peterson
open IOA
open SharedMemory.LocalReplay (Op)

def PC.passed : PC → Bool
  | .leaveTry | .critical | .reset => true
  | _ => false

def PC.competing : PC → Bool
  | .checkFlag | .checkTurn => true
  | p => p.passed

def View.safe (v : View) : Bool := !(v.own.passed && v.other.competing && v.mine)

/-- Preservation is a local instruction check in both orientations. -/
private theorem safe_advance (v : View) (h : v.safe) (g : v.swap.safe) :
    v.advance.safe ∧ v.advance.swap.safe := by
  revert h g
  obtain ⟨p,q,b⟩ := v
  cases p <;> cases q <;> cases b <;> decide

variable {U : Collection signature}

theorem prefix_invariant {s : Config U} (reach : Reachable machine U s) :
    Aligned s ∧ ∀ i, (view s i).safe = true := by
  obtain ⟨z,as,init,run⟩ := reach
  have start (i) : z.1.proc i = PC.rem := init.1.1 i
  have base : Aligned z ∧ ∀ i, (view z i).safe = true := by
    constructor
    · intro i
      rw [start]
      exact ⟨init.1.2 (.flag i), U.remainder (init.2 i)⟩
    · intro i
      simp [view,start,View.safe,PC.passed]
  clear init start
  induction run with
  | nil => exact base
  | @cons x y _ a _ st _ ih =>
    apply ih
    obtain ⟨i,op⟩ := a
    obtain ⟨desc,aligned⟩ := simulate_step base.1 st
    refine ⟨aligned,?_⟩
    have here := base.2 i
    have there := base.2 (peer i)
    rw [view_peer] at there
    have both : (view y i).safe ∧ (view y i).swap.safe := by
      rcases desc with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [eq]
      · exact ⟨here,there⟩
      · exact safe_advance _ here there
    intro j
    by_cases eq : j = i
    · exact eq ▸ both.1
    · rw [eq_peer eq,view_peer]; exact both.2

theorem assertion_10_5_1 {s : Config U} (reach : Reachable machine U s) (i : Id)
    (low : s.1.heap (.flag i) = false) :
    s.1.proc i = PC.leaveExit ∨ s.1.proc i = PC.rem ∨ s.1.proc i = PC.setFlag := by
  rw [((prefix_invariant reach).1 i).1] at low
  cases h : s.1.proc i <;> simp_all [PC.flag] <;> rfl

theorem assertion_10_5_2 {s : Config U} (reach : Reachable machine U s) (i : Id)
    (passed : (s.1.proc i).passed) (competes : (s.1.proc (peer i)).competing) :
    s.1.heap Register.turn ≠ i := by
  have safe := (prefix_invariant reach).2 i
  intro eq
  simp [view,View.safe,passed,competes,isMine,eq] at safe

theorem reachable_mutex {s : Config U} (reach : Reachable machine U s) {i j}
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  by_contra ne
  have pc (a) (h : regionAt U s a = .critical) : s.1.proc a = PC.critical := by
    rw [((prefix_invariant reach).1 a).2] at h
    cases hp : s.1.proc a <;> simp_all [PC.region]
    rfl
  have diff (a b : Id) (hab : b ≠ a) (ha : s.1.proc a = PC.critical)
      (hb : s.1.proc b = PC.critical) : s.1.heap Register.turn ≠ a :=
    assertion_10_5_2 reach a (by rw [ha]; rfl) (by rw [← eq_peer hab,hb]; rfl)
  exact diff j i ne (pc j hj) (pc i hi) ((eq_peer (diff i j (Ne.symm ne) (pc i hi) (pc j hj))).trans
    (eq_peer (Ne.symm ne)).symm)

theorem wellFormed {s t : Config U} (reach : Reachable machine U s) {i b}
    (st : (closed machine U).step s ⟨i,.port .output b⟩ t) : regionAt U s i = b.source := by
  rw [((prefix_invariant reach).1 i).2]
  cases b <;> rw [st.1.1.1.1] <;> rfl

/-- Every reachable interface step follows the user cycle. Register accesses
and private actions preserve the actor's region, and the product frames all
nonacting users. -/
theorem reachable_cyclic {s t : Config U} (reach : Reachable machine U s) {i op}
    (st : (closed machine U).step s ⟨i,op⟩ t) :
    (match op with
     | .port .input b => regionAt U s i = b.source ∧ regionAt U t i = b.target
     | .port .output b => regionAt U s i = b.source ∧ regionAt U t i = b.target
     | _ => regionAt U t i = regionAt U s i) ∧
    ∀ j, j ≠ i → regionAt U t j = regionAt U s j := by
  refine ⟨?_, fun j ne => congrArg U.region (st.2.2 j ne)⟩
  cases op with
  | port d b => cases d with
    | input => exact U.sends st.2.1
    | output => exact ⟨wellFormed reach st, U.receives st.2.1⟩
  | user _ => exact U.silent st.2.1
  | access _ _ => exact congrArg U.region st.2.1
  | internal a => exact nomatch a

theorem active_iff_enabled {s : Config U} (reach : Reachable machine U s) (i : Id) :
    Active (regionAt U s i) ↔ Enabled machine U s i := by
  have reg := ((prefix_invariant reach).1 i).2
  constructor
  · rw [reg,enabled_iff_local]
    intro h
    refine ⟨(s.1.proc i).op i,?_⟩
    cases hp : s.1.proc i <;> first
      | exact rfl
      | exact ⟨_,rfl,rfl⟩
      | simp [hp,PC.region,Active] at h
  · rintro ⟨⟨j,op⟩,t,⟨rfl,own⟩,st⟩
    rcases (simulate_step (prefix_invariant reach).1 st).1 with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · cases own
    · rw [reg]
      change processOp ((s.1.proc j).op j) = true at own
      cases hp : s.1.proc j <;> simp_all [PC.op,PC.region,processOp,Active]

abbrev Run (U : Collection signature) := Path (Config U) (Label signature)
abbrev now (r : Run U) (k i) := view (r.stateAt k) i

variable {r : Run U}

theorem region_now (run : r.IsExecution (closed machine U)) (k i) :
    At r k i = (now r k i).own.region := ((prefix_invariant (reachable_at run k)).1 i).2

/-- A vacant position or private action leaves the view alone. Every other
position exposes the real label and executes one instruction on one side. -/
def InstructionAt (r : Run U) (k : Nat) (i : Id) :=
  ∃ t, r.events.get? k = some (⟨i,(now r k i).own.op i⟩,t) ∧
    now r (k+1) i = (now r k i).advance

theorem clock_step (run : r.IsExecution (closed machine U)) (k i) :
    now r (k+1) i = now r k i ∨ InstructionAt r k i ∨ InstructionAt r k (peer i) := by
  cases he : r.events.get? k with
  | none => exact .inl (by simp [now,Path.stateAt,he])
  | some e =>
    obtain ⟨⟨j,op⟩,t⟩ := e
    have desc := (simulate_step (prefix_invariant (reachable_at run k)).1 (run.2 _ _ _ he)).1
    have next : r.stateAt (k+1) = t := by simp [Path.stateAt,he]
    rcases desc with ⟨_,same⟩ | ⟨label,post⟩
    · left
      by_cases eq : i = j
      · subst j; exact (congrArg (fun s => view s i) next).trans same
      · simp only [now,next,eq_peer eq,view_peer,same]
    · have ins : InstructionAt r k j := ⟨t,label ▸ he,(congrArg (fun s => view s j) next).trans post⟩
      by_cases eq : j = i
      · exact .inr (.inl (eq ▸ ins))
      · exact .inr (.inr (eq_peer eq ▸ ins))

theorem InstructionAt.post {k i} (h : InstructionAt r k i) :
    now r (k+1) i = (now r k i).advance := h.choose_spec.2

theorem InstructionAt.peer_post {k i} (h : InstructionAt r k (peer i)) :
    now r (k+1) i = (now r k i).swap.advance.swap := by
  have eq := h.post
  simp only [now,view_peer] at eq
  simpa using congrArg View.swap eq

theorem InstructionAt.grant {k i} (h : InstructionAt r k i) (p : (now r k i).own = .leaveTry) :
    ReplyAt r k i .grant := by
  obtain ⟨t,he,_⟩ := h
  exact ⟨t,by simpa only [p,PC.op] using he⟩

theorem InstructionAt.done {k i} (h : InstructionAt r k i) (p : (now r k i).own = .leaveExit) :
    ReplyAt r k i .done := by
  obtain ⟨t,he,_⟩ := h
  exact ⟨t,by simpa only [p,PC.op] using he⟩

theorem instruction_of_owned (run : r.IsExecution (closed machine U)) {k i a t}
    (he : r.events.get? k = some (a,t)) (own : Owned i a) : InstructionAt r k i := by
  obtain ⟨j,op⟩ := a
  obtain ⟨rfl,owned⟩ := own
  rcases (simulate_step (prefix_invariant (reachable_at run k)).1 (run.2 _ _ _ he)).1 with
    ⟨rfl,_⟩ | ⟨rfl,post⟩
  · cases owned
  · exact ⟨t,he,by simpa only [now,Path.stateAt,he] using post⟩

variable {P : TaskPartition (closed machine U)}

theorem scheduled (classes : ProcessTasks P) (fair : r.IsFairExecution P) {k i}
    (active : ∀ l ≥ k, Active (now r l i).own.region) : ∃ l ≥ k, InstructionAt r l i := by
  obtain ⟨c,mem⟩ := classes.process i
  rcases fair.2 c with acts | off
  · obtain ⟨l,hl,a,t,he,member⟩ := acts k
    exact ⟨l,hl,instruction_of_owned fair.1 he ((mem _).1 member)⟩
  · obtain ⟨l,hl,disabled⟩ := off k
    have on := (active_iff_enabled (reachable_at fair.1 l) i).1
      (by change Active (At r l i); rw [region_now fair.1]; exact active l hl)
    obtain ⟨a,t,owned,st⟩ := on
    exact (disabled ⟨a,t,(mem _).2 owned,st⟩).elim

end DistributedAlgorithms.MutualExclusion.Peterson
