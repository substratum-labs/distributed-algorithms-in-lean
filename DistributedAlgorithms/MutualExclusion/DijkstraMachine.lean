import DistributedAlgorithms.MutualExclusion.Dijkstra

/-! The Chapter 9 machine has a typed turn register and one typed flag register
per participant. Every ready access receives exactly the named register's
value. The simulation below connects this heap to the encoded protocol state. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
open IOA
open SharedMemory.LocalReplay (Signature SystemState Op Direction)
variable {n : Nat}

inductive Register (n : Nat) | turn | flag (i : Fin n) deriving DecidableEq

abbrev Register.Value : Register n → Type
  | .turn => Fin n
  | .flag _ => Flag

inductive Access (i : Fin n) : Register n → Type
  | readTurn : Access i .turn
  | writeTurn : Access i .turn
  | set1 : Access i (.flag i)
  | set2 : Access i (.flag i)
  | reset : Access i (.flag i)
  | cached (j : Fin n) : Access i (.flag j)
  | scan (j : Fin n) : Access i (.flag j)

def signature (n : Nat) : Signature n where
  Var := Register n
  Value := Register.Value
  Proc _ := PC n
  User _ := Region
  Port _ d := match d with | .input => Request | .output => Reply
  Local _ := Empty
  Access := Access
  Private _ := Unit

def Access.ready {i : Fin n} {x} : Access i x → PC n → Prop
  | .readTurn,p => p = .testTurn
  | .writeTurn,p => p = .setTurn
  | .set1,p => ∃ b, p = .set1 b
  | .set2,p => p = .set2
  | .reset,p => p = .reset
  | .cached j,p => p = .testFlag j
  | .scan j,p => ∃ S, p = .check S ∧ j ∉ S

def Access.result (c : Convention) {i : Fin n} {x} (a : Access i x) (p : PC n) :
    Register.Value x → PC n × Register.Value x :=
  match a with
  | .readTurn => fun (o : Fin n) => (if o = i then .set2 else .testFlag o,o)
  | .writeTurn => fun _ => (.set2,i)
  | .set1 => fun _ => (.testTurn,.one)
  | .set2 => fun _ => (beginScan c i,.two)
  | .reset => fun _ => (.leaveExit,.zero)
  | .cached _ => fun (f : Flag) => (if f = .zero then .setTurn else .testTurn,f)
  | .scan j => fun (f : Flag) =>
    (if f = .two then .set1 true
     else if insert j p.seen = Finset.univ then .leaveTry else .check (insert j p.seen),f)

def inputPC : Request → PC n | .tryEntry => .set1 false | .release => .reset

def portRule {d : Direction} : (ports (signature n)).Port i d → PC n → PC n → Prop :=
  match d with
  | .input => fun b _ q => q = inputPC b
  | .output => fun b p q => match b with
    | .grant => p = .leaveTry ∧ q = .critical
    | .done => p = .leaveExit ∧ q = .remainder

/-- Input receptiveness belongs to the open machine. A Collection restricts
when its user can request or release. The initialization witness for turn
requires a participant, but every initial turn value is allowed. -/
private def registerMachine (n : Nat) [NeZero n]
    (result : {i : Fin n} → {x : Register n} → Access i x → PC n → x.Value → PC n × x.Value) :
    Machine (signature n) where
  procStart _ p := p = .remainder
  varStart x := match x with | .turn => fun _ => True | .flag _ => fun v => v = .zero
  userStart _ u := u = .remainder
  procInit _ := ⟨_,rfl⟩
  varInit x := by cases x with
    | turn => exact ⟨(0 : Fin n),trivial⟩
    | flag _ => exact ⟨_,rfl⟩
  userInit _ := ⟨_,rfl⟩
  port := portRule
  localStep a := nomatch a
  ready a := Access.ready a
  outcome a p val q w := (q,w) = result a p val
  accessTotal _ _ _ _ := ⟨_,_,rfl⟩
  userPort := fun {i d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := u = v
  procInput _ _ := ⟨_,rfl⟩
  userInput _ _ := ⟨_,rfl⟩

def machine (c : Convention) (n : Nat) [NeZero n] : Machine (signature n) :=
  registerMachine n (Access.result c)

theorem machine_eq_with_peers (peers : 2 ≤ n) [NeZero n] :
    machine .literal n = machine .vacuous n := by
  have same : @Access.result n .literal = @Access.result n .vacuous := by
    funext i x a p v
    cases a <;> simp [Access.result,beginScan,show n ≠ 1 by omega]
  exact congrArg (registerMachine n) same

def Access.event {i : Fin n} {x} : Access i x → Event n
  | .readTurn => .readTurn | .writeTurn => .writeTurn | .cached j | .scan j => .readFlag j
  | .set1 => .writeFlag .one | .set2 => .writeFlag .two | .reset => .writeFlag .zero

def eventOf {i : Fin n} : Op (ports (signature n)) i → Event n
  | .port .input b => .input b
  | .port .output b => .output b
  | .access _ a => Access.event a
  | .user _ => .userPrivate
  | .internal a => nomatch a

variable {c : Convention} [NeZero n] {U : Collection (signature n)}

def observe (s : Config U) : State n := ⟨s.1.heap .turn,s.1.proc⟩

def Aligned (s : Config U) := ∀ i, s.1.heap (.flag i) = (s.1.proc i).flag ∧
  regionAt U s i = (s.1.proc i).region

theorem initial_alignment {s : Config U} (init : (closed (machine c n) U).initial s) :
    (∃ o, observe s = initial o) ∧ Aligned s := by
  have pc i : s.1.proc i = PC.remainder := init.1.1 i
  exact ⟨⟨_,by unfold observe initial; congr 1; funext j; exact pc j⟩,fun i =>
    ⟨by rw [pc]; exact init.1.2 (.flag i),by rw [pc]; exact U.remainder (init.2 i)⟩⟩

private abbrev Heap (n : Nat) := (x : Register n) → x.Value

omit [NeZero n] in
/-- A ready access respects the projected step and the single-writer
representation of every flag, including the actor's previous flag on retry. -/
private theorem access_sound {i : Fin n} {x} (a : Access i x) {s t : Heap n} {p q : PC n}
    (flags : s (.flag i) = p.flag) (ready : a.ready p)
    (out : (q,t x) = a.result c p (s x)) (away : ∀ y, y ≠ x → t y = s y) :
    Move c i (s .turn) (fun j => s (.flag j)) p a.event q (t .turn) ∧
    t (.flag i) = q.flag ∧ ∀ j, j ≠ i → t (.flag j) = s (.flag j) := by
  cases a with
  | readTurn =>
    change p = .testTurn at ready
    subst p
    have same : t .turn = s .turn := congrArg Prod.snd out
    rw [same]
    by_cases h : s .turn = i
    · have eq : q = .set2 := by simpa [Access.result,PC.seen,h] using congrArg Prod.fst out
      subst q
      exact ⟨.mine h,(away _ (by simp)).trans flags,fun _ _ => away _ (by simp)⟩
    · have eq : q = .testFlag (s .turn) := by simpa [Access.result,PC.seen,h] using congrArg Prod.fst out
      subst q
      exact ⟨.other h,(away _ (by simp)).trans flags,fun _ _ => away _ (by simp)⟩
  | writeTurn =>
    change p = .setTurn at ready
    subst p
    obtain ⟨rfl,h⟩ := Prod.mk.inj out
    exact ⟨h ▸ .claim,(away _ (by simp)).trans flags,fun _ _ => away _ (by simp)⟩
  | set1 =>
    obtain ⟨b,rfl⟩ := ready
    obtain ⟨rfl,h⟩ := Prod.mk.inj out
    exact ⟨away .turn (by simp) ▸ .raise b,h,fun j ne => away _ (by simpa using ne)⟩
  | set2 =>
    change p = .set2 at ready
    subst p
    obtain ⟨rfl,h⟩ := Prod.mk.inj out
    refine ⟨away .turn (by simp) ▸ .announce,?_,fun j ne => away _ (by simpa using ne)⟩
    unfold beginScan
    split <;> exact h
  | reset =>
    change p = .reset at ready
    subst p
    obtain ⟨rfl,h⟩ := Prod.mk.inj out
    exact ⟨away .turn (by simp) ▸ .reset,h,fun j ne => away _ (by simpa using ne)⟩
  | cached j =>
    change p = .testFlag j at ready
    subst p
    have same : t = s := by
      funext y
      by_cases eq : y = .flag j
      · subst y; exact congrArg Prod.snd out
      · exact away y eq
    subst t
    by_cases zero : s (.flag j) = .zero
    · have eq : q = .setTurn := by simpa [Access.result,PC.seen,zero] using congrArg Prod.fst out
      subst q; exact ⟨.free j zero,flags,fun _ _ => rfl⟩
    · have eq : q = .testTurn := by simpa [Access.result,PC.seen,zero] using congrArg Prod.fst out
      subst q; exact ⟨.busy j zero,flags,fun _ _ => rfl⟩
  | scan j =>
    obtain ⟨S,rfl,fresh⟩ := ready
    have h := congrArg Prod.snd out
    have same : t = s := by
      funext y
      by_cases eq : y = .flag j
      · subst y; exact h
      · exact away y eq
    subst t
    by_cases hit : s (.flag j) = .two
    · have eq : q = .set1 true := by simpa [Access.result,hit] using congrArg Prod.fst out
      subst q; exact ⟨.collision S j fresh hit,flags,fun _ _ => rfl⟩
    by_cases full : insert j S = Finset.univ
    · have eq : q = .leaveTry := by simpa [Access.result,PC.seen,hit,full] using congrArg Prod.fst out
      subst q; exact ⟨.last S j fresh hit full,flags,fun _ _ => rfl⟩
    · have eq : q = .check (insert j S) := by simpa [Access.result,PC.seen,hit,full] using congrArg Prod.fst out
      subst q; exact ⟨.more S j fresh hit full,flags,fun _ _ => rfl⟩

theorem simulate_step {s t : Config U} {i op} (inv : Aligned s)
    (st : (closed (machine c n) U).step s ⟨i,op⟩ t) :
    Step c (observe s) (i,eventOf op) (observe t) ∧ Aligned t := by
  obtain ⟨⟨effect,frame⟩,user,others⟩ := st
  have flags : (fun j => (observe s).pc j |>.flag) = fun j => s.1.heap (.flag j) :=
    funext fun j => (inv j).1.symm
  have lift (m : Move c i (s.1.heap .turn) (fun j => s.1.heap (.flag j)) (s.1.proc i)
      (eventOf op) (t.1.proc i) (t.1.heap .turn))
      (own : t.1.heap (.flag i) = (t.1.proc i).flag)
      (away : ∀ j, j ≠ i → t.1.heap (.flag j) = s.1.heap (.flag j)) :
      Step c (observe s) (i,eventOf op) (observe t) ∧
      (regionAt U t i = (t.1.proc i).region → Aligned t) := by
    refine ⟨⟨?_,frame⟩,?_⟩
    · change Move c i _ (fun j => ((observe s).pc j).flag) _ _ _ _
      rwa [flags]
    intro atI j
    by_cases eq : j = i
    · subst j; exact ⟨own,atI⟩
    · rw [frame j eq]
      exact ⟨(away j eq).trans (inv j).1,(congrArg U.region (others j eq)).trans (inv j).2⟩
  cases op with
  | internal a => exact nomatch a
  | user a =>
    obtain ⟨pc,heap⟩ := effect
    obtain ⟨step,align⟩ := lift (by rw [pc,heap]; exact .user _) (by rw [pc,heap]; exact (inv i).1)
      (fun _ _ => by rw [heap])
    exact ⟨step,align ((U.silent user).trans ((inv i).2.trans (congrArg PC.region pc.symm)))⟩
  | access x a =>
    obtain ⟨ready,out,away⟩ := effect
    obtain ⟨m,f,rest⟩ := access_sound a (inv i).1 ready out away
    obtain ⟨step,align⟩ := lift m f rest
    have cycle := cyclic_step step
    have same : (s.1.proc i).region = (t.1.proc i).region := by cases a <;> exact cycle
    exact ⟨step,align ((congrArg U.region user).trans ((inv i).2.trans same))⟩
  | port d b =>
    obtain ⟨pc,heap⟩ := effect
    have hf := (inv i).1
    have hr := (inv i).2
    have same {j} : t.1.heap (.flag j) = s.1.heap (.flag j) := by rw [heap]
    have turn : t.1.heap .turn = s.1.heap .turn := by rw [heap]
    cases d with
    | input =>
      obtain ⟨src,dst⟩ := U.sends user
      change regionAt U s i = _ at src
      rw [hr] at src
      change t.1.proc i = inputPC b at pc
      change Request at b
      cases b with
      | tryEntry =>
        have hp : s.1.proc i = PC.remainder := by
          cases h : s.1.proc i <;> simp_all [PC.region,Request.source]
          rfl
        obtain ⟨step,align⟩ := lift (by rw [hp,pc,turn]; exact .request) (by rw [same,hf,hp,pc]; rfl) (fun _ _ => same)
        exact ⟨step,align (by rw [pc]; exact dst)⟩
      | release =>
        have hp : s.1.proc i = PC.critical := by
          cases h : s.1.proc i <;> simp_all [PC.region,Request.source]
          rfl
        obtain ⟨step,align⟩ := lift (by rw [hp,pc,turn]; exact .release) (by rw [same,hf,hp,pc]; rfl) (fun _ _ => same)
        exact ⟨step,align (by rw [pc]; exact dst)⟩
    | output =>
      have dst := U.receives user
      change Reply at b
      cases b with
      | grant =>
        obtain ⟨hp,hq⟩ := pc
        obtain ⟨step,align⟩ := lift (by rw [hp,hq,turn]; exact .grant) (by rw [same,hf,hp,hq]; rfl) (fun _ _ => same)
        exact ⟨step,align (by rw [hq]; exact dst)⟩
      | done =>
        obtain ⟨hp,hq⟩ := pc
        obtain ⟨step,align⟩ := lift (by rw [hp,hq,turn]; exact .done) (by rw [same,hf,hp,hq]; rfl) (fun _ _ => same)
        exact ⟨step,align (by rw [hq]; exact dst)⟩

theorem prefix_alignment {s : Config U} (reach : Reachable (machine c n) U s) :
    Aligned s ∧ ExclusiveScans (observe s) := by
  obtain ⟨z,as,init,run⟩ := reach
  obtain ⟨⟨o,eq⟩,start⟩ := initial_alignment init
  have invariant {x y : Config U} {as} (seg : Execution (closed (machine c n) U) x as y) :
      Aligned x ∧ ExclusiveScans (observe x) → Aligned y ∧ ExclusiveScans (observe y) := by
    induction seg with
    | nil => exact id
    | cons st _ ih =>
      intro ⟨inv,ex⟩
      obtain ⟨step,post⟩ := simulate_step inv st
      exact ih ⟨post,exclusive_step step ex⟩
  exact invariant run ⟨start,by simp [eq,ExclusiveScans,initial,PC.seen]⟩

end DistributedAlgorithms.MutualExclusion.Dijkstra
