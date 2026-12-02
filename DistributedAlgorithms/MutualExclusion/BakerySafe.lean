import DistributedAlgorithms.MutualExclusion.Bakery

namespace DistributedAlgorithms.MutualExclusion.Bakery.Safe

variable {n : Nat}

/-! ### Helper Lemmas on `findPeer`, `firstPeer`, `nextPeer`, and Updates -/

theorem findPeer_some_ne {i k : Fin n} {m : Nat} (h : findPeer i m = some k) : k ≠ i :=
  findPeer_ne h

theorem findPeer_some_ge {i k : Fin n} {m : Nat} (h : findPeer i m = some k) : m ≤ k.val :=
  findPeer_ge h

theorem findPeer_some_minimal {i k : Fin n} {m : Nat} (h : findPeer i m = some k)
    {j : Fin n} (hne : j ≠ i) (hge : m ≤ j.val) : k.val ≤ j.val := by
  by_contra! hlt
  exact (Nat.not_lt_of_ge hge) ((findPeer_lt_iff h hne).mp hlt)

theorem findPeer_none_bound {i : Fin n} {m : Nat} (h : findPeer i m = none)
    {j : Fin n} (hne : j ≠ i) : j.val < m :=
  findPeer_none h hne

theorem firstPeer_some_ne {i k : Fin n} (h : firstPeer i = some k) : k ≠ i :=
  findPeer_some_ne h

theorem firstPeer_some_le {i k j : Fin n} (h : firstPeer i = some k) (hne : j ≠ i) :
    k.val ≤ j.val :=
  findPeer_some_minimal h hne (Nat.zero_le _)

theorem firstPeer_none_absurd {i j : Fin n} (h : firstPeer i = none) (hne : j ≠ i) : False := by
  have hlt := findPeer_none_bound h hne
  omega

theorem nextPeer_some_ne {i k k' : Fin n} (h : nextPeer i k = some k') : k' ≠ i :=
  findPeer_some_ne h

theorem nextPeer_some_gt {i k k' : Fin n} (h : nextPeer i k = some k') : k.val < k'.val :=
  findPeer_some_ge h

theorem nextPeer_some_lt_le {i k k' j : Fin n} (h : nextPeer i k = some k')
    (hne : j ≠ i) (hlt : j.val < k'.val) : j.val ≤ k.val := by
  by_contra hgt
  have hle := findPeer_some_minimal h hne (by omega)
  omega

theorem nextPeer_none_le {i k j : Fin n} (h : nextPeer i k = none) (hne : j ≠ i) :
    j.val ≤ k.val := by
  have hlt := findPeer_none_bound h hne
  omega

theorem owner_of_writes {i : Fin n} {x : Reg n} (a : Access i x)
    (hw : a.writes = true) : x.owner = i := by
  cases a <;> simp [Access.writes, Reg.owner] at hw ⊢

def updateFn {α : Type _} (f : Fin n → α) (i : Fin n) (v : α) (j : Fin n) : α :=
  if j = i then v else f j

@[simp] theorem updateFn_same {α : Type _} (f : Fin n → α) (i : Fin n) (v : α) :
    updateFn f i v i = v := by
  simp [updateFn]

@[simp] theorem updateFn_ne {α : Type _} (f : Fin n → α) {i j : Fin n} (v : α) (hne : j ≠ i) :
    updateFn f i v j = f j := by
  simp [updateFn, hne]

def updateReg (reg : (x : Reg n) → Reg.Value x)
    (x₀ : Reg n) (v : Reg.Value x₀) (x : Reg n) : Reg.Value x :=
  if h : x = x₀ then h ▸ v else reg x

@[simp] theorem updateReg_same (reg : (x : Reg n) → Reg.Value x)
    (x : Reg n) (v : Reg.Value x) :
    updateReg reg x v x = v := by
  simp [updateReg]

@[simp] theorem updateReg_ne (reg : (x : Reg n) → Reg.Value x)
    {x₀ x : Reg n} (v : Reg.Value x₀) (hne : x ≠ x₀) :
    updateReg reg x₀ v x = reg x := by
  simp [updateReg, hne]

/-! ### Explicit Begin/End Safe-Register State and Transition System -/

/-- In-flight register operation state for process `i`. Each process has at most
one operation in flight at a time. A read records whether it has overlapped any
write to its target register. -/
inductive Pending (i : Fin n) where
  | idle
  | write {x : Reg n} (a : Access i x) (hw : a.writes = true)
  | read {x : Reg n} (a : Access i x) (hr : a.writes = false) (overlapped : Bool)

def Pending.isIdle {i : Fin n} : Pending i → Bool
  | .idle => true
  | _ => false

def Pending.isWriting {i : Fin n} (x : Reg n) : Pending i → Bool
  | .write (x := y) _ _ => decide (y = x)
  | _ => false

def Pending.isOverlappedRead {i : Fin n} : Pending i → Bool
  | .read _ _ true => true
  | _ => false

def Pending.markOverlap {i : Fin n} (x : Reg n) : Pending i → Pending i
  | .read (x := y) a hr ov => .read a hr (ov || decide (y = x))
  | p => p

@[simp] theorem Pending.isIdle_markOverlap {i : Fin n} (x : Reg n) (p : Pending i) :
    (p.markOverlap x).isIdle = p.isIdle := by
  cases p <;> rfl

def updatePending (pend : (i : Fin n) → Pending i) (i : Fin n) (p : Pending i)
    (j : Fin n) : Pending j :=
  if h : j = i then h ▸ p else pend j

@[simp] theorem updatePending_same (pend : (i : Fin n) → Pending i) (i : Fin n) (p : Pending i) :
    updatePending pend i p i = p := by
  simp [updatePending]

@[simp] theorem updatePending_ne (pend : (i : Fin n) → Pending i) {i j : Fin n}
    (p : Pending i) (hne : j ≠ i) :
    updatePending pend i p j = pend j := by
  simp [updatePending, hne]

def markOverlapExcept (pend : (i : Fin n) → Pending i) (i : Fin n) (p : Pending i)
    (x : Reg n) (j : Fin n) : Pending j :=
  if h : j = i then h ▸ p else (pend j).markOverlap x

@[simp] theorem markOverlapExcept_same (pend : (i : Fin n) → Pending i) (i : Fin n)
    (p : Pending i) (x : Reg n) :
    markOverlapExcept pend i p x i = p := by
  simp [markOverlapExcept]

@[simp] theorem markOverlapExcept_ne (pend : (i : Fin n) → Pending i) {i j : Fin n}
    (p : Pending i) (x : Reg n) (hne : j ≠ i) :
    markOverlapExcept pend i p x j = (pend j).markOverlap x := by
  simp [markOverlapExcept, hne]

/-- Global state of the safe-register Bakery system:
- `pc` holds each process's Bakery control point (before its in-flight access completes).
- `region` tracks the user-interface region (`remainder`, `trying`, `critical`, `exit`).
- `reg` stores the latest completed (or initial) value of every single-writer register.
- `pending` tracks each process's in-flight register read or write. -/
structure State (n : Nat) where
  pc : Fin n → PC n
  region : Fin n → Region
  reg : (x : Reg n) → Reg.Value x
  pending : (i : Fin n) → Pending i

def initState (n : Nat) : State n where
  pc := fun _ => .rem
  region := fun _ => .remainder
  reg := initReg
  pending := fun _ => .idle

/-- Whether the unique writer of register `x` currently has an in-flight write to `x`. -/
def writePending (s : State n) (x : Reg n) : Bool :=
  (s.pending x.owner).isWriting x

/-- Actions of the safe-register Bakery automaton. -/
inductive Action (n : Nat) where
  | tryReq (i : Fin n)
  | beginWrite (i : Fin n) (x : Reg n) (a : Access i x) (hw : a.writes = true)
  | endWrite (i : Fin n) (x : Reg n) (a : Access i x) (hw : a.writes = true)
  | beginRead (i : Fin n) (x : Reg n) (a : Access i x) (hr : a.writes = false)
  | endRead (i : Fin n) (x : Reg n) (a : Access i x) (hr : a.writes = false) (v : Reg.Value x)
  | grant (i : Fin n)
  | exitReq (i : Fin n)
  | done (i : Fin n)

def Action.actor : Action n → Fin n
  | .tryReq i => i
  | .beginWrite i .. => i
  | .endWrite i .. => i
  | .beginRead i .. => i
  | .endRead i .. => i
  | .grant i => i
  | .exitReq i => i
  | .done i => i

/-- Algorithm-controlled steps (all steps except user inputs `tryReq` and `exitReq`). -/
def Action.isProcessOp : Action n → Bool
  | .tryReq _ | .exitReq _ => false
  | _ => true

/-- Single-step transition relation with safe-register begin/end semantics:
- A write begins in `beginWrite` (marking all concurrent readers of `x` as overlapped)
  and updates `reg x` and `pc i` upon `endWrite`.
- A read begins in `beginRead` (recording whether a write to `x` is already pending)
  and completes in `endRead`: if clean (`ov = false`), it must return `s.reg x`;
  if overlapped (`ov = true`), it may return any value `v : Reg.Value x`. -/
inductive Step : State n → Action n → State n → Prop where
  | tryReq (s : State n) (i : Fin n) :
      s.pending i = .idle →
      s.pc i = .rem →
      Step s (.tryReq i)
        { s with
          pc := updateFn s.pc i .setChoosing
          region := updateFn s.region i .trying }
  | beginWrite (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hw : a.writes = true) :
      s.pending i = .idle →
      a.ready (s.pc i) →
      Step s (.beginWrite i x a hw)
        { s with
          pending := markOverlapExcept s.pending i (.write a hw) x }
  | endWrite (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hw : a.writes = true) :
      s.pending i = .write a hw →
      Step s (.endWrite i x a hw)
        { s with
          pc := updateFn s.pc i (a.result (s.pc i) (s.reg x)).1
          reg := updateReg s.reg x (a.result (s.pc i) (s.reg x)).2
          pending := updatePending s.pending i .idle }
  | beginRead (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hr : a.writes = false) :
      s.pending i = .idle →
      a.ready (s.pc i) →
      Step s (.beginRead i x a hr)
        { s with
          pending := updatePending s.pending i (.read a hr (writePending s x)) }
  | endRead (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hr : a.writes = false)
      (ov : Bool) (v : Reg.Value x) :
      s.pending i = .read a hr ov →
      (ov = false → v = s.reg x) →
      Step s (.endRead i x a hr v)
        { s with
          pc := updateFn s.pc i (a.result (s.pc i) v).1
          pending := updatePending s.pending i .idle }
  | grant (s : State n) (i : Fin n) (t : Nat) :
      s.pending i = .idle →
      s.pc i = .grant t →
      Step s (.grant i)
        { s with
          pc := updateFn s.pc i (.critical t)
          region := updateFn s.region i .critical }
  | exitReq (s : State n) (i : Fin n) (t : Nat) :
      s.pending i = .idle →
      s.pc i = .critical t →
      Step s (.exitReq i)
        { s with
          pc := updateFn s.pc i (.reset t)
          region := updateFn s.region i .exit }
  | done (s : State n) (i : Fin n) :
      s.pending i = .idle →
      s.pc i = .done →
      Step s (.done i)
        { s with
          pc := updateFn s.pc i .rem
          region := updateFn s.region i .remainder }

inductive Reachable : State n → Prop where
  | init : Reachable (initState n)
  | step {s s' : State n} {a : Action n} : Reachable s → Step s a s' → Reachable s'

theorem Step.other_unchanged {s s' : State n} {a : Action n} {i : Fin n}
    (hst : Step s a s') (hne : a.actor ≠ i) :
    s'.pc i = s.pc i ∧
    s'.region i = s.region i ∧
    (s'.pending i).isIdle = (s.pending i).isIdle ∧
    s'.reg (.choosing i) = s.reg (.choosing i) ∧
    s'.reg (.number i) = s.reg (.number i) := by
  cases hst with
  | tryReq j _ _ =>
    dsimp [Action.actor] at hne
    simp [(Ne.symm hne)]
  | beginWrite j x b hw _ _ =>
    dsimp [Action.actor] at hne
    simp [(Ne.symm hne)]
  | endWrite j x b hw _ =>
    dsimp [Action.actor] at hne
    have hown : x.owner = j := owner_of_writes b hw
    have hxc : Reg.choosing i ≠ x := fun eq => by
      have : i = j := by rw [← hown, ← eq]; rfl
      exact hne this.symm
    have hxn : Reg.number i ≠ x := fun eq => by
      have : i = j := by rw [← hown, ← eq]; rfl
      exact hne this.symm
    simp [(Ne.symm hne), hxc, hxn]
  | beginRead j x b hr _ _ =>
    dsimp [Action.actor] at hne
    simp [(Ne.symm hne)]
  | endRead j x b hr ov v _ _ =>
    dsimp [Action.actor] at hne
    simp [(Ne.symm hne)]
  | grant j t _ _ =>
    dsimp [Action.actor] at hne
    simp [(Ne.symm hne)]
  | exitReq j t _ _ =>
    dsimp [Action.actor] at hne
    simp [(Ne.symm hne)]
  | done j _ _ =>
    dsimp [Action.actor] at hne
    simp [(Ne.symm hne)]

/-! ### Safe-Register Overlap Witness and Clean-Read Exclusion -/

/-- Any clean (`overlapped = false`) read completion must return the latest
completed (or initial) value stored in the target register. -/
theorem clean_read_returns_stable {s s' : State n} {i : Fin n} {x : Reg n}
    {a : Access i x} {hr : a.writes = false} {v : Reg.Value x}
    (hclean : s.pending i = .read a hr false)
    (hst : Step s (.endRead i x a hr v) s') :
    v = s.reg x := by
  cases hst with
  | endRead _ _ _ _ ov _ hpend hok =>
    rw [hclean] at hpend
    cases hpend
    exact hok rfl

private def p0 : Fin 2 := ⟨0, by decide⟩
private def p1 : Fin 2 := ⟨1, by decide⟩
private theorem p0_ne_p1 : p0 ≠ p1 := by decide
private theorem p1_ne_p0 : p1 ≠ p0 := by decide

private theorem beginScan_p0 : beginScan p0 = .scanNum p1 0 := rfl

private theorem nextScan_p0_p1 : nextScan p0 p1 0 = .writeNum 0 := rfl

private theorem beginScan_p1 : beginScan p1 = .scanNum p0 0 := rfl

private theorem nextScan_p1_p0 (v : Nat) : nextScan p1 p0 v = .writeNum v := rfl

/-- Helper reaching the state where `p0` is ready to write `1` into `number p0`
(currently `0`) and `p1` is ready to scan `number p0`. -/
private theorem reach_overlap_setup :
    ∃ s : State 2,
      Reachable s ∧
      s.pc p0 = .writeNum 0 ∧
      s.pending p0 = .idle ∧
      s.pc p1 = .scanNum p0 0 ∧
      s.pending p1 = .idle ∧
      s.reg (.number p0) = 0 := by
  let s0 := initState 2
  have r0 : Reachable s0 := Reachable.init
  have st1 : Step s0 (.tryReq p0) _ := Step.tryReq s0 p0 rfl rfl
  let s1 := { s0 with pc := updateFn s0.pc p0 .setChoosing, region := updateFn s0.region p0 .trying }
  have r1 : Reachable s1 := Reachable.step r0 st1
  have st2 : Step s1 (.beginWrite p0 (.choosing p0) .writeChoosingTrue rfl) _ :=
    Step.beginWrite s1 p0 (.choosing p0) .writeChoosingTrue rfl rfl (by simp [s1, Access.ready])
  let s2 := { s1 with pending := markOverlapExcept s1.pending p0 (.write .writeChoosingTrue rfl) (.choosing p0) }
  have r2 : Reachable s2 := Reachable.step r1 st2
  have st3 : Step s2 (.endWrite p0 (.choosing p0) .writeChoosingTrue rfl) _ :=
    Step.endWrite s2 p0 (.choosing p0) .writeChoosingTrue rfl (by simp [s2])
  let s3 := { s2 with
    pc := updateFn s2.pc p0 (Access.writeChoosingTrue.result (s2.pc p0) (s2.reg (.choosing p0))).1
    reg := updateReg s2.reg (.choosing p0) (Access.writeChoosingTrue.result (s2.pc p0) (s2.reg (.choosing p0))).2
    pending := updatePending s2.pending p0 .idle }
  have r3 : Reachable s3 := Reachable.step r2 st3
  have hs3_pc0 : s3.pc p0 = .scanNum p1 0 := by
    simp [s3, Access.result, beginScan_p0]
  have hs3_pend0 : s3.pending p0 = .idle := by simp [s3]
  have hs3_reg1 : s3.reg (.number p1) = 0 := by
    have hne : Reg.number p1 ≠ Reg.choosing p0 := by decide
    simp [s3, s2, s1, s0, initState, initReg, hne]
  have st4 : Step s3 (.beginRead p0 (.number p1) (.readScanNum p1 p1_ne_p0) rfl) _ :=
    Step.beginRead s3 p0 (.number p1) (.readScanNum p1 p1_ne_p0) rfl hs3_pend0 ⟨0, hs3_pc0⟩
  let s4 := { s3 with
    pending := updatePending s3.pending p0
      (.read (.readScanNum p1 p1_ne_p0) rfl (writePending s3 (.number p1))) }
  have r4 : Reachable s4 := Reachable.step r3 st4
  have hs4_wp : writePending s3 (.number p1) = false := by
    simp [writePending, Reg.owner, s3, s2, s1, s0, initState, p1_ne_p0, Pending.markOverlap, Pending.isWriting]
  have hs4_pend0 : s4.pending p0 = .read (.readScanNum p1 p1_ne_p0) rfl false := by
    simp [s4, hs4_wp]
  have st5 : Step s4 (.endRead p0 (.number p1) (.readScanNum p1 p1_ne_p0) rfl 0) _ :=
    Step.endRead s4 p0 (.number p1) (.readScanNum p1 p1_ne_p0) rfl false 0 hs4_pend0
      (fun _ => hs3_reg1.symm)
  let s5 := { s4 with
    pc := updateFn s4.pc p0 ((Access.readScanNum p1 p1_ne_p0).result (s4.pc p0) 0).1
    pending := updatePending s4.pending p0 .idle }
  have r5 : Reachable s5 := Reachable.step r4 st5
  have hs5_pc0 : s5.pc p0 = .writeNum 0 := by
    change ((Access.readScanNum p1 p1_ne_p0).result (s3.pc p0) 0).1 = _
    rw [hs3_pc0]
    rfl
  have hs5_pc1 : s5.pc p1 = .rem := by
    simp [s5, s4, s3, s2, s1, s0, initState, p1_ne_p0]
  have hs5_pend1 : s5.pending p1 = .idle := by
    simp [s5, s4, s3, s2, s1, s0, initState, p1_ne_p0, Pending.markOverlap]
  have st6 : Step s5 (.tryReq p1) _ := Step.tryReq s5 p1 hs5_pend1 hs5_pc1
  let s6 := { s5 with pc := updateFn s5.pc p1 .setChoosing, region := updateFn s5.region p1 .trying }
  have r6 : Reachable s6 := Reachable.step r5 st6
  have st7 : Step s6 (.beginWrite p1 (.choosing p1) .writeChoosingTrue rfl) _ :=
    Step.beginWrite s6 p1 (.choosing p1) .writeChoosingTrue rfl hs5_pend1 (by simp [s6, Access.ready])
  let s7 := { s6 with pending := markOverlapExcept s6.pending p1 (.write .writeChoosingTrue rfl) (.choosing p1) }
  have r7 : Reachable s7 := Reachable.step r6 st7
  have st8 : Step s7 (.endWrite p1 (.choosing p1) .writeChoosingTrue rfl) _ :=
    Step.endWrite s7 p1 (.choosing p1) .writeChoosingTrue rfl (by simp [s7])
  let s8 := { s7 with
    pc := updateFn s7.pc p1 (Access.writeChoosingTrue.result (s7.pc p1) (s7.reg (.choosing p1))).1
    reg := updateReg s7.reg (.choosing p1) (Access.writeChoosingTrue.result (s7.pc p1) (s7.reg (.choosing p1))).2
    pending := updatePending s7.pending p1 .idle }
  have r8 : Reachable s8 := Reachable.step r7 st8
  refine ⟨s8, r8, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s8, s7, s6, hs5_pc0, p0_ne_p1]
  · simp [s8, s7, s6, s5, p0_ne_p1, Pending.markOverlap]
  · simp [s8, Access.result, beginScan_p1]
  · simp [s8]
  · have hne1 : Reg.number p0 ≠ Reg.choosing p1 := by decide
    have hne2 : Reg.number p0 ≠ Reg.choosing p0 := by decide
    simp [s8, s7, s6, s5, s4, s3, s2, s1, s0, initState, initReg, hne1, hne2]

/-- Positive legal overlap witness: `p1`'s scan read of `number p0` overlaps
`p0`'s write of `1` (changing `number p0` from stable value `0` to stable value `1`),
and legally returns `42` (unequal to both `0` and `1`). -/
theorem overlap_read_arbitrary_witness :
    ∃ s_pre s_post : State 2,
      Reachable s_pre ∧
      s_pre.reg (.number p0) = 1 ∧
      Step s_pre (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl 42) s_post ∧
      s_post.pc p1 = .writeNum 42 ∧
      (42 : Nat) ≠ 0 ∧ (42 : Nat) ≠ 1 := by
  obtain ⟨s8, r8, hpc0, hpend0, hpc1, hpend1, _⟩ := reach_overlap_setup
  have st9 : Step s8 (.beginWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.beginWrite s8 p0 (.number p0) .writeNumber rfl hpend0 ⟨0, hpc0⟩
  let s9 := { s8 with pending := markOverlapExcept s8.pending p0 (.write .writeNumber rfl) (.number p0) }
  have r9 : Reachable s9 := Reachable.step r8 st9
  have hs9_pend1 : s9.pending p1 = .idle := by
    simp [s9, p1_ne_p0, hpend1, Pending.markOverlap]
  have hs9_wp : writePending s9 (.number p0) = true := by
    simp [writePending, Reg.owner, s9, Pending.isWriting]
  have st10 : Step s9 (.beginRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl) _ :=
    Step.beginRead s9 p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl hs9_pend1 ⟨0, hpc1⟩
  let s10 := { s9 with
    pending := updatePending s9.pending p1
      (.read (.readScanNum p0 p0_ne_p1) rfl (writePending s9 (.number p0))) }
  have r10 : Reachable s10 := Reachable.step r9 st10
  have hs10_pend0 : s10.pending p0 = .write .writeNumber rfl := by
    simp [s10, s9, p0_ne_p1]
  have st11 : Step s10 (.endWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.endWrite s10 p0 (.number p0) .writeNumber rfl hs10_pend0
  let s11 := { s10 with
    pc := updateFn s10.pc p0 (Access.writeNumber.result (s10.pc p0) (s10.reg (.number p0))).1
    reg := updateReg s10.reg (.number p0) (Access.writeNumber.result (s10.pc p0) (s10.reg (.number p0))).2
    pending := updatePending s10.pending p0 .idle }
  have r11 : Reachable s11 := Reachable.step r10 st11
  have hs11_reg0 : s11.reg (.number p0) = 1 := by
    simp [s11, s10, s9, hpc0, Access.result]
  have hs11_pend1 : s11.pending p1 = .read (.readScanNum p0 p0_ne_p1) rfl true := by
    simp [s11, s10, p1_ne_p0, hs9_wp]
  have st12 : Step s11 (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl 42) _ :=
    Step.endRead s11 p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl true 42 hs11_pend1
      (fun h => by cases h)
  refine ⟨s11, _, r11, hs11_reg0, st12, ?_, by decide, by decide⟩
  have hpc : s11.pc p1 = .scanNum p0 0 := by
    simpa [s11, s10, s9, p1_ne_p0] using hpc1
  change ((Access.readScanNum p0 p0_ne_p1).result (s11.pc p1) 42).1 = _
  rw [hpc]
  rfl

/-- Clean counterpart to `overlap_read_arbitrary_witness`: when `p0` completes its
write of `1` before `p1` starts reading `number p0`, `p1`'s read is clean and
cannot return `42` (it must return `1`). -/
theorem clean_read_excludes_arbitrary :
    ∃ s_clean : State 2,
      Reachable s_clean ∧
      s_clean.reg (.number p0) = 1 ∧
      (∀ v s', Step s_clean (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl v) s' → v = 1) ∧
      ¬ ∃ s', Step s_clean (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl 42) s' := by
  obtain ⟨s8, r8, hpc0, hpend0, hpc1, hpend1, _⟩ := reach_overlap_setup
  have st9 : Step s8 (.beginWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.beginWrite s8 p0 (.number p0) .writeNumber rfl hpend0 ⟨0, hpc0⟩
  let s9 := { s8 with pending := markOverlapExcept s8.pending p0 (.write .writeNumber rfl) (.number p0) }
  have r9 : Reachable s9 := Reachable.step r8 st9
  have st10 : Step s9 (.endWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.endWrite s9 p0 (.number p0) .writeNumber rfl (by simp [s9])
  let s10 := { s9 with
    pc := updateFn s9.pc p0 (Access.writeNumber.result (s9.pc p0) (s9.reg (.number p0))).1
    reg := updateReg s9.reg (.number p0) (Access.writeNumber.result (s9.pc p0) (s9.reg (.number p0))).2
    pending := updatePending s9.pending p0 .idle }
  have r10 : Reachable s10 := Reachable.step r9 st10
  have hs10_pend1 : s10.pending p1 = .idle := by
    simp [s10, s9, p1_ne_p0, hpend1, Pending.markOverlap]
  have hs10_pc1 : s10.pc p1 = .scanNum p0 0 := by
    simp [s10, s9, p1_ne_p0, hpc1]
  have hs10_wp : writePending s10 (.number p0) = false := by
    simp [writePending, Reg.owner, s10, Pending.isWriting]
  have hs10_reg0 : s10.reg (.number p0) = 1 := by
    simp [s10, s9, hpc0, Access.result]
  have st11 : Step s10 (.beginRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl) _ :=
    Step.beginRead s10 p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl hs10_pend1 ⟨0, hs10_pc1⟩
  let s11 := { s10 with
    pending := updatePending s10.pending p1
      (.read (.readScanNum p0 p0_ne_p1) rfl (writePending s10 (.number p0))) }
  have r11 : Reachable s11 := Reachable.step r10 st11
  have hs11_clean : s11.pending p1 = .read (.readScanNum p0 p0_ne_p1) rfl false := by
    simp [s11, hs10_wp]
  refine ⟨s11, r11, hs10_reg0, ?_, ?_⟩
  · intro v s' hst
    have hv := clean_read_returns_stable hs11_clean hst
    simpa [s11, hs10_reg0] using hv
  · rintro ⟨s', hst⟩
    have hv := clean_read_returns_stable hs11_clean hst
    rw [hs10_reg0] at hv
    exact (by decide : (42 : Nat) ≠ 1) hv

/-! ### Reachable Safety Invariant (History-Free Proof for Safe Registers) -/

/-- States where a process's positive ticket is stably published in `number`
and it has not yet entered `reset`. -/
def _root_.DistributedAlgorithms.MutualExclusion.Bakery.PC.postNumber : PC n → Prop
  | .clearChoosing _ | .waitChoosing _ _ | .waitNum _ _ | .grant _ | .critical _ => True
  | _ => False

def PendingValid {i : Fin n} (p : PC n) : Pending i → Prop
  | .idle => True
  | .write a _ => a.ready p
  | .read a _ _ => a.ready p

def Pending.isOverlappedWaitChoosing {i : Fin n} (j : Fin n) : Pending i → Prop
  | .read a _ ov =>
      match a with
      | .readWaitChoosing k _ => ov = true ∧ k = j
      | _ => False
  | _ => False

def Pending.isOverlappedWaitNum {i : Fin n} (j : Fin n) : Pending i → Prop
  | .read a _ ov =>
      match a with
      | .readWaitNum k _ => ov = true ∧ k = j
      | _ => False
  | _ => False

/-- Process `i` is watching `j`: either `i` has already observed `choosing j = false`
on its current ticket (`PC.watched`), or `i` is currently executing an overlapped
`readWaitChoosing j`. -/
def Watching (s : State n) (i j : Fin n) : Prop :=
  (s.pc i).watched i j ∨ (s.pending i).isOverlappedWaitChoosing j

/-- Process `i` has certified `j`: either `i` has already passed `waitNum j` on its
current ticket (`PC.certified`), or `i` is currently executing an overlapped
`readWaitNum j`. -/
def CertifiedOrOverlapWait (s : State n) (i j : Fin n) : Prop :=
  (s.pc i).certified i j ∨ (s.pending i).isOverlappedWaitNum j

/-- Safe-register doorway bound for a watched peer `j`:
- if `j` is scanning past `i`, its accumulator already bounds `t`;
- if `j` is currently scanning `i`, either its accumulator already bounds `t` or its
  scan of `i` has not been overlapped (either idle or a clean in-flight read);
- if `j` is ready to write its ticket, its accumulator already bounds `t`. -/
def ScanBound (t : Nat) (i : Fin n) {j : Fin n} (p : PC n) (pend : Pending j) : Prop :=
  match p with
  | .scanNum k acc =>
      (i.val < k.val → t ≤ acc) ∧
      (k = i → t ≤ acc ∨ pend.isOverlappedRead = false)
  | .writeNum acc => t ≤ acc
  | _ => True

structure Inv (s : State n) : Prop where
  regionSync : ∀ i, s.region i = (s.pc i).region
  choosingSync : ∀ i, s.reg (.choosing i) = (s.pc i).choosing
  numberSync : ∀ i, s.reg (.number i) = (s.pc i).ticket
  cursorValid : ∀ i, CursorValid i (s.pc i)
  ticketValid : ∀ i, (s.pc i).ticketValid
  pendingValid : ∀ i, PendingValid (s.pc i) (s.pending i)
  watchedInv : ∀ i j, Watching s i j → ScanBound (s.pc i).ticket i (s.pc j) (s.pending j)
  certifiedInv : ∀ i j, CertifiedOrOverlapWait s i j → (s.pc j).postNumber →
    lexLt (s.pc i).ticket i (s.pc j).ticket j

/-! ### Invariant Helper Lemmas -/

private theorem PendingValid.markOverlap {i : Fin n} {p : PC n} {pend : Pending i}
    (x : Reg n) (hv : PendingValid p pend) : PendingValid p (pend.markOverlap x) := by
  cases pend with
  | idle => trivial
  | write a hw => exact hv
  | read a hr ov => exact hv

private theorem Pending.isOverlappedWaitChoosing_markOverlap {i j : Fin n} {x : Reg n}
    (p : Pending i) (h : (p.markOverlap x).isOverlappedWaitChoosing j) :
    p.isOverlappedWaitChoosing j ∨ x = .choosing j := by
  cases p with
  | idle => simp [markOverlap, isOverlappedWaitChoosing] at h
  | write a hw => simp [markOverlap, isOverlappedWaitChoosing] at h
  | read a hr ov =>
    cases a with
    | readWaitChoosing k ne =>
      cases ov
      · by_cases hxeq : Reg.choosing k = x
        · simp [markOverlap, isOverlappedWaitChoosing, hxeq] at h
          exact .inr (h ▸ hxeq.symm)
        · simp [markOverlap, isOverlappedWaitChoosing, hxeq] at h
      · simp [markOverlap, isOverlappedWaitChoosing] at h
        exact .inl (by simpa [isOverlappedWaitChoosing] using h)
    | _ => simp [markOverlap, isOverlappedWaitChoosing] at h

private theorem Pending.isOverlappedWaitNum_markOverlap {i j : Fin n} {x : Reg n}
    (p : Pending i) (h : (p.markOverlap x).isOverlappedWaitNum j) :
    p.isOverlappedWaitNum j ∨ x = .number j := by
  cases p with
  | idle => simp [markOverlap, isOverlappedWaitNum] at h
  | write a hw => simp [markOverlap, isOverlappedWaitNum] at h
  | read a hr ov =>
    cases a with
    | readWaitNum k ne =>
      cases ov
      · by_cases hxeq : Reg.number k = x
        · simp [markOverlap, isOverlappedWaitNum, hxeq] at h
          exact .inr (h ▸ hxeq.symm)
        · simp [markOverlap, isOverlappedWaitNum, hxeq] at h
      · simp [markOverlap, isOverlappedWaitNum] at h
        exact .inl (by simpa [isOverlappedWaitNum] using h)
    | _ => simp [markOverlap, isOverlappedWaitNum] at h

private theorem Pending.isOverlappedRead_markOverlap {j i : Fin n} {x : Reg n} {acc : Nat}
    {p : Pending j} (hv : PendingValid (.scanNum i acc) p)
    (h : (p.markOverlap x).isOverlappedRead = true) :
    p.isOverlappedRead = true ∨ x = .number i := by
  cases p with
  | idle => simp [markOverlap, isOverlappedRead] at h
  | write a hw => simp [markOverlap, isOverlappedRead] at h
  | read a hr ov =>
    cases a with
    | readScanNum k ne =>
      rcases hv with ⟨acc', hpc⟩
      cases hpc
      cases ov
      · by_cases hxeq : Reg.number i = x
        · exact .inr hxeq.symm
        · simp [markOverlap, isOverlappedRead, hxeq] at h
      · exact .inl rfl
    | _ => simp [Access.writes, PendingValid, Access.ready] at hr hv

private theorem watched_postDoorway {i j : Fin n} {p : PC n} (h : p.watched i j) :
    p.postDoorway := by
  cases p <;> simp [PC.watched, PC.postDoorway] at h ⊢

private theorem watched_ne {i j : Fin n} {p : PC n} (h : p.watched i j) : j ≠ i := by
  cases p <;> simp [PC.watched] at h
  · exact h.2
  · exact h.2
  · exact h
  · exact h

private theorem certified_watched {i j : Fin n} {p : PC n} (h : p.certified i j) :
    p.watched i j := by
  cases p <;> simp [PC.certified, PC.watched] at h ⊢
  · exact h
  · exact ⟨Nat.le_of_lt h.1, h.2⟩
  · exact h
  · exact h

private theorem Watching.postDoorway {s : State n} {i j : Fin n}
    (hv : PendingValid (s.pc i) (s.pending i)) (hw : Watching s i j) :
    (s.pc i).postDoorway := by
  rcases hw with hw | ho
  · exact watched_postDoorway hw
  · cases hp : s.pending i with
    | idle => rw [hp] at ho; exact False.elim ho
    | write a hwa => rw [hp] at ho; exact False.elim ho
    | read a hra ov =>
      rw [hp] at ho hv
      cases a with
      | readWaitChoosing k ne =>
        cases ov
        · simp [Pending.isOverlappedWaitChoosing] at ho
        · rcases hv with ⟨t, hpc⟩
          rw [hpc]
          trivial
      | _ => exact False.elim ho

private theorem Watching.ne {s : State n} {i j : Fin n} (hw : Watching s i j) : j ≠ i := by
  rcases hw with hw | ho
  · exact watched_ne hw
  · cases hp : s.pending i with
    | idle => rw [hp] at ho; exact False.elim ho
    | write a hwa => rw [hp] at ho; exact False.elim ho
    | read a hra ov =>
      rw [hp] at ho
      cases a with
      | readWaitChoosing k ne =>
        cases ov
        · simp [Pending.isOverlappedWaitChoosing] at ho
        · have eq : k = j := ho.2
          exact eq ▸ ne
      | _ => exact False.elim ho

private theorem CertifiedOrOverlapWait.watching {s : State n} {i j : Fin n}
    (hv : PendingValid (s.pc i) (s.pending i)) (hc : CertifiedOrOverlapWait s i j) :
    Watching s i j := by
  rcases hc with hc | ho
  · exact .inl (certified_watched hc)
  · cases hp : s.pending i with
    | idle => rw [hp] at ho; exact False.elim ho
    | write a hwa => rw [hp] at ho; exact False.elim ho
    | read a hra ov =>
      rw [hp] at ho hv
      cases a with
      | readWaitNum k ne =>
        cases ov
        · simp [Pending.isOverlappedWaitNum] at ho
        · have eq : k = j := ho.2
          rcases hv with ⟨t, hpc⟩
          rw [← eq]
          exact .inl (by rw [hpc]; exact ⟨Nat.le_refl _, ne⟩)
      | _ => exact False.elim ho

private theorem CertifiedOrOverlapWait.postDoorway {s : State n} {i j : Fin n}
    (hv : PendingValid (s.pc i) (s.pending i)) (hc : CertifiedOrOverlapWait s i j) :
    (s.pc i).postDoorway :=
  (hc.watching hv).postDoorway hv

private theorem CertifiedOrOverlapWait.ne {s : State n} {i j : Fin n}
    (hv : PendingValid (s.pc i) (s.pending i)) (hc : CertifiedOrOverlapWait s i j) :
    j ≠ i :=
  (hc.watching hv).ne

private theorem not_writes_ready_of_postDoorway {i : Fin n} {x : Reg n} {a : Access i x}
    {p : PC n} (hw : a.writes = true) (hr : a.ready p) (hp : p.postDoorway) : False := by
  cases a with
  | writeChoosingTrue => rw [hr] at hp; exact hp
  | writeNumber => rcases hr with ⟨acc, hpc⟩; rw [hpc] at hp; exact hp
  | writeChoosingFalse => rcases hr with ⟨t, hpc⟩; rw [hpc] at hp; exact hp
  | resetNumber => rcases hr with ⟨t, hpc⟩; rw [hpc] at hp; exact hp
  | _ => simp [Access.writes] at hw

private theorem writePending_choosing_cases {s : State n} {j : Fin n}
    (hv : PendingValid (s.pc j) (s.pending j))
    (hwp : writePending s (.choosing j) = true) :
    s.pc j = .setChoosing ∨ ∃ t, s.pc j = .clearChoosing t := by
  unfold writePending at hwp
  dsimp [Reg.owner] at hwp
  cases hp : s.pending j with
  | idle => simp [hp, Pending.isWriting] at hwp
  | read a hr ov => simp [hp, Pending.isWriting] at hwp
  | write a hw =>
    rw [hp] at hwp hv
    cases a with
    | writeChoosingTrue => exact .inl hv
    | writeChoosingFalse => exact .inr hv
    | writeNumber => simp [Pending.isWriting] at hwp
    | resetNumber => simp [Pending.isWriting] at hwp
    | _ => simp [Access.writes] at hw

private theorem writePending_number_cases {s : State n} {j : Fin n}
    (hv : PendingValid (s.pc j) (s.pending j))
    (hwp : writePending s (.number j) = true) :
    (∃ acc, s.pc j = .writeNum acc) ∨ (∃ t, s.pc j = .reset t) := by
  unfold writePending at hwp
  dsimp [Reg.owner] at hwp
  cases hp : s.pending j with
  | idle => simp [hp, Pending.isWriting] at hwp
  | read a hr ov => simp [hp, Pending.isWriting] at hwp
  | write a hw =>
    rw [hp] at hwp hv
    cases a with
    | writeNumber => exact .inl hv
    | resetNumber => exact .inr hv
    | writeChoosingTrue => simp [Pending.isWriting] at hwp
    | writeChoosingFalse => simp [Pending.isWriting] at hwp
    | _ => simp [Access.writes] at hw

private theorem writePending_number_false_of_postDoorway {s : State n} {i : Fin n}
    (hv : PendingValid (s.pc i) (s.pending i)) (hp : (s.pc i).postDoorway) :
    writePending s (.number i) = false := by
  cases hwp : writePending s (.number i)
  · rfl
  · exfalso
    rcases writePending_number_cases hv hwp with ⟨acc, hpc⟩ | ⟨t, hpc⟩ <;>
      rw [hpc] at hp <;> exact hp

private theorem scanBound_beginScan (t : Nat) {i j : Fin n} (hne : i ≠ j) :
    ScanBound t i (beginScan j) (.idle : Pending j) := by
  unfold beginScan
  cases h : firstPeer j with
  | none => exact False.elim (firstPeer_none_absurd h hne)
  | some k =>
    refine ⟨fun hlt => ?_, fun _ => .inr rfl⟩
    have hle := firstPeer_some_le h hne
    omega

private theorem scanBound_nextScan {t : Nat} {i j k : Fin n} {acc v : Nat}
    {p : Pending j}
    (hne : i ≠ j)
    (hsb : ScanBound t i (.scanNum k acc) p)
    (hread : k = i → p.isOverlappedRead = false → v = t) :
    ScanBound t i (nextScan j k (max acc v)) (.idle : Pending j) := by
  have hle_acc : acc ≤ max acc v := Nat.le_max_left acc v
  have hle_v : v ≤ max acc v := Nat.le_max_right acc v
  by_cases hlt : k.val < i.val
  · unfold nextScan
    cases h : nextPeer j k with
    | none =>
      have hle := nextPeer_none_le h hne
      omega
    | some k' =>
      refine ⟨fun hlt' => ?_, fun _ => .inr rfl⟩
      have hle := findPeer_some_minimal h hne (by omega)
      omega
  · by_cases heq : k = i
    · have ht_max : t ≤ max acc v := by
        rcases hsb.2 heq with hacc | hclean
        · exact hacc.trans hle_acc
        · rw [← hread heq hclean]
          exact hle_v
      unfold nextScan
      cases nextPeer j k with
      | none => exact ht_max
      | some k' => exact ⟨fun _ => ht_max, fun _ => .inl ht_max⟩
    · have hgt : i.val < k.val := by
        have hvne : k.val ≠ i.val := fun eq => heq (Fin.ext eq)
        omega
      have ht_max : t ≤ max acc v := (hsb.1 hgt).trans hle_acc
      unfold nextScan
      cases nextPeer j k with
      | none => exact ht_max
      | some k' => exact ⟨fun _ => ht_max, fun _ => .inl ht_max⟩

private theorem cursorValid_beginScan (i : Fin n) : CursorValid i (beginScan i) := by
  unfold beginScan
  cases h : firstPeer i with
  | none => trivial
  | some k => exact firstPeer_some_ne h

private theorem cursorValid_nextScan (i k : Fin n) (acc : Nat) :
    CursorValid i (nextScan i k acc) := by
  unfold nextScan
  cases h : nextPeer i k with
  | none => trivial
  | some k' => exact nextPeer_some_ne h

private theorem cursorValid_beginWait (i : Fin n) (t : Nat) :
    CursorValid i (beginWait i t) := by
  unfold beginWait
  cases h : firstPeer i with
  | none => trivial
  | some k => exact firstPeer_some_ne h

private theorem cursorValid_nextWait (i k : Fin n) (t : Nat) :
    CursorValid i (nextWait i k t) := by
  unfold nextWait
  cases h : nextPeer i k with
  | none => trivial
  | some k' => exact nextPeer_some_ne h

private theorem region_beginScan (i : Fin n) : (beginScan i).region = .trying := by
  unfold beginScan; cases firstPeer i <;> rfl

private theorem choosing_beginScan (i : Fin n) : (beginScan i).choosing = true := by
  unfold beginScan; cases firstPeer i <;> rfl

private theorem ticket_beginScan (i : Fin n) : (beginScan i).ticket = 0 := by
  unfold beginScan; cases firstPeer i <;> rfl

private theorem ticketValid_beginScan (i : Fin n) : (beginScan i).ticketValid := by
  unfold beginScan; cases firstPeer i <;> trivial

private theorem postNumber_beginScan (i : Fin n) : ¬ (beginScan i).postNumber := by
  unfold beginScan; cases firstPeer i <;> exact id

private theorem watched_beginScan (i j : Fin n) : ¬ (beginScan i).watched i j := by
  unfold beginScan; cases firstPeer i <;> exact id

private theorem certified_beginScan (i j : Fin n) : ¬ (beginScan i).certified i j := by
  unfold beginScan; cases firstPeer i <;> exact id

private theorem region_nextScan (i k : Fin n) (acc : Nat) : (nextScan i k acc).region = .trying := by
  unfold nextScan; cases nextPeer i k <;> rfl

private theorem choosing_nextScan (i k : Fin n) (acc : Nat) : (nextScan i k acc).choosing = true := by
  unfold nextScan; cases nextPeer i k <;> rfl

private theorem ticket_nextScan (i k : Fin n) (acc : Nat) : (nextScan i k acc).ticket = 0 := by
  unfold nextScan; cases nextPeer i k <;> rfl

private theorem ticketValid_nextScan (i k : Fin n) (acc : Nat) : (nextScan i k acc).ticketValid := by
  unfold nextScan; cases nextPeer i k <;> trivial

private theorem postNumber_nextScan (i k : Fin n) (acc : Nat) : ¬ (nextScan i k acc).postNumber := by
  unfold nextScan; cases nextPeer i k <;> exact id

private theorem watched_nextScan (i k j : Fin n) (acc : Nat) : ¬ (nextScan i k acc).watched i j := by
  unfold nextScan; cases nextPeer i k <;> exact id

private theorem certified_nextScan (i k j : Fin n) (acc : Nat) : ¬ (nextScan i k acc).certified i j := by
  unfold nextScan; cases nextPeer i k <;> exact id

private theorem region_beginWait (i : Fin n) (t : Nat) : (beginWait i t).region = .trying := by
  unfold beginWait; cases firstPeer i <;> rfl

private theorem choosing_beginWait (i : Fin n) (t : Nat) : (beginWait i t).choosing = false := by
  unfold beginWait; cases firstPeer i <;> rfl

private theorem ticket_beginWait (i : Fin n) (t : Nat) : (beginWait i t).ticket = t := by
  unfold beginWait; cases firstPeer i <;> rfl

private theorem ticketValid_beginWait (i : Fin n) {t : Nat} (ht : 0 < t) :
    (beginWait i t).ticketValid := by
  unfold beginWait; cases firstPeer i <;> exact ht

private theorem watched_beginWait (i j : Fin n) (t : Nat) : ¬ (beginWait i t).watched i j := by
  unfold beginWait
  cases h : firstPeer i with
  | none =>
    intro hne
    exact firstPeer_none_absurd h hne
  | some k =>
    rintro ⟨hlt, hne⟩
    have hle := firstPeer_some_le h hne
    omega

private theorem certified_beginWait (i j : Fin n) (t : Nat) : ¬ (beginWait i t).certified i j := by
  intro hc
  exact watched_beginWait i j t (certified_watched hc)

private theorem region_nextWait (i k : Fin n) (t : Nat) : (nextWait i k t).region = .trying := by
  unfold nextWait; cases nextPeer i k <;> rfl

private theorem choosing_nextWait (i k : Fin n) (t : Nat) : (nextWait i k t).choosing = false := by
  unfold nextWait; cases nextPeer i k <;> rfl

private theorem ticket_nextWait (i k : Fin n) (t : Nat) : (nextWait i k t).ticket = t := by
  unfold nextWait; cases nextPeer i k <;> rfl

private theorem ticketValid_nextWait (i k : Fin n) {t : Nat} (ht : 0 < t) :
    (nextWait i k t).ticketValid := by
  unfold nextWait; cases nextPeer i k <;> exact ht

private theorem watched_nextWait {i k j : Fin n} {t : Nat}
    (hw : (nextWait i k t).watched i j) : j.val ≤ k.val ∧ j ≠ i := by
  unfold nextWait at hw
  cases h : nextPeer i k with
  | none =>
    rw [h] at hw
    exact ⟨nextPeer_none_le h hw, hw⟩
  | some k' =>
    rw [h] at hw
    exact ⟨nextPeer_some_lt_le h hw.2 hw.1, hw.2⟩

private theorem certified_nextWait {i k j : Fin n} {t : Nat}
    (hc : (nextWait i k t).certified i j) : j.val ≤ k.val ∧ j ≠ i :=
  watched_nextWait (certified_watched hc)

/-! ### Proof of Invariant Initiation and Preservation -/

theorem inv_init : Inv (initState n) where
  regionSync := fun _ => rfl
  choosingSync := fun _ => rfl
  numberSync := fun _ => rfl
  cursorValid := fun _ => trivial
  ticketValid := fun _ => trivial
  pendingValid := fun _ => trivial
  watchedInv := fun _ _ h => by
    rcases h with h | h <;> exact False.elim h
  certifiedInv := fun _ _ h _ => by
    rcases h with h | h <;> exact False.elim h

attribute [local simp]
  PC.ticket.eq_1 PC.ticket.eq_2 PC.ticket.eq_3 PC.ticket.eq_4 PC.ticket.eq_5 PC.ticket.eq_6 PC.ticket.eq_7
  PC.region.eq_1 PC.region.eq_2 PC.region.eq_3 PC.region.eq_4 PC.region.eq_5
  PC.choosing.eq_1 PC.choosing.eq_2 PC.choosing.eq_3 PC.choosing.eq_4
  CursorValid.eq_1 CursorValid.eq_2 CursorValid.eq_3 CursorValid.eq_4
  PC.ticketValid.eq_1 PC.ticketValid.eq_2 PC.ticketValid.eq_3 PC.ticketValid.eq_4 PC.ticketValid.eq_5 PC.ticketValid.eq_6 PC.ticketValid.eq_7
attribute [local simp] ticket_beginScan region_beginScan choosing_beginScan
  ticket_beginWait region_beginWait choosing_beginWait
  ticket_nextWait region_nextWait choosing_nextWait
  ticket_nextScan region_nextScan choosing_nextScan
  cursorValid_nextWait ticketValid_nextWait

theorem inv_step {s s' : State n} {a : Action n} (inv : Inv s) (hst : Step s a s') : Inv s' := by
  cases hst with
  | tryReq m hpend hpc =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.region]
      · simp [h, inv.regionSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.choosingSync i, hpc]
      · simp [h, inv.choosingSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.numberSync i, hpc]
      · simp [h, inv.numberSync i]
    · intro i
      by_cases h : i = m
      · subst h; simp [CursorValid]
      · simp [h, inv.cursorValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.ticketValid]
      · simp [h, inv.ticketValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [hpend, PendingValid]
      · simp [h, inv.pendingValid i]
    · intro i j hw
      by_cases him : i = m
      · subst him
        rcases hw with hw | ho
        · simp [PC.watched] at hw
        · rw [hpend] at ho; exact False.elim ho
      · have hw0 : Watching s i j := by
          rcases hw with hw | ho
          · exact .inl (by simpa [him] using hw)
          · exact .inr ho
        by_cases hjm : j = m
        · subst hjm; simp [ScanBound]
        · simpa [him, hjm] using inv.watchedInv i j hw0
    · intro i j hc hpn
      by_cases him : i = m
      · subst him
        rcases hc with hc | ho
        · simp [PC.certified] at hc
        · rw [hpend] at ho; exact False.elim ho
      · by_cases hjm : j = m
        · subst hjm; simp [PC.postNumber] at hpn
        · have hc0 : CertifiedOrOverlapWait s i j := by
            rcases hc with hc | ho
            · exact .inl (by simpa [him] using hc)
            · exact .inr ho
          have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
          simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

  | beginWrite m x b hw hpend hready =>
    have hown : x.owner = m := owner_of_writes b hw
    refine ⟨inv.regionSync, inv.choosingSync, inv.numberSync, inv.cursorValid, inv.ticketValid, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = m
      · subst h; simp [PendingValid, hready]
      · simp [h]; exact (inv.pendingValid i).markOverlap x
    · intro i j hwatch
      have him : i ≠ m := by
        intro eq; subst eq
        rcases hwatch with hw0 | ho
        · exact not_writes_ready_of_postDoorway hw hready (watched_postDoorway hw0)
        · simp [Pending.isOverlappedWaitChoosing] at ho
      have hw_or : Watching s i j ∨ x = .choosing j := by
        rcases hwatch with hw0 | ho
        · exact .inl (.inl hw0)
        · simp [him] at ho
          rcases (s.pending i).isOverlappedWaitChoosing_markOverlap ho with ho0 | hxeq
          · exact .inl (.inr ho0)
          · exact .inr hxeq
      rcases hw_or with hw0 | hxeq
      · by_cases hjm : j = m
        · subst hjm
          have hsb := inv.watchedInv i j hw0
          cases hpcj : s.pc j <;> simp [ScanBound]
          · exfalso
            cases b <;> simp [Access.writes, Access.ready, hpcj] at hw hready
          · rw [hpcj] at hsb; exact hsb
        · have hsb := inv.watchedInv i j hw0
          cases hpcj : s.pc j with
          | scanNum k acc =>
            rw [hpcj] at hsb
            refine ⟨hsb.1, fun hk => ?_⟩
            subst hk
            rcases hsb.2 rfl with hle | hclean
            · exact .inl hle
            · right
              cases hov : ((s.pending j).markOverlap x).isOverlappedRead
              · simpa [hjm] using hov
              · exfalso
                have hvj : PendingValid (.scanNum k acc) (s.pending j) := by
                  rw [← hpcj]; exact inv.pendingValid j
                rcases Pending.isOverlappedRead_markOverlap hvj hov with htrue | hxni
                · rw [hclean] at htrue; cases htrue
                · have : k = m := by rw [← hown, hxni]; rfl
                  exact him this
          | writeNum acc => rw [hpcj] at hsb; exact hsb
          | _ => trivial
      · have hjm : j = m := by rw [← hown, hxeq]; rfl
        subst hjm
        cases b with
        | writeChoosingTrue => rw [hready]; trivial
        | writeChoosingFalse => rcases hready with ⟨t, hpc⟩; rw [hpc]; trivial
        | writeNumber => cases hxeq
        | resetNumber => cases hxeq
        | _ => simp [Access.writes] at hw
    · intro i j hc hpn
      have him : i ≠ m := by
        intro eq; subst eq
        rcases hc with hc0 | ho
        · exact not_writes_ready_of_postDoorway hw hready (watched_postDoorway (certified_watched hc0))
        · simp [Pending.isOverlappedWaitNum] at ho
      have hc_or : CertifiedOrOverlapWait s i j ∨ x = .number j := by
        rcases hc with hc0 | ho
        · exact .inl (.inl hc0)
        · simp [him] at ho
          rcases (s.pending i).isOverlappedWaitNum_markOverlap ho with ho0 | hxeq
          · exact .inl (.inr ho0)
          · exact .inr hxeq
      rcases hc_or with hc0 | hxeq
      · exact inv.certifiedInv i j hc0 hpn
      · exfalso
        have hjm : j = m := by rw [← hown, hxeq]; rfl
        subst hjm
        cases b with
        | writeNumber => rcases hready with ⟨acc, hpc⟩; rw [hpc] at hpn; exact hpn
        | resetNumber => rcases hready with ⟨t, hpc⟩; rw [hpc] at hpn; exact hpn
        | writeChoosingTrue => cases hxeq
        | writeChoosingFalse => cases hxeq
        | _ => simp [Access.writes] at hw

  | endWrite m x b hw hpend =>
    have hready : b.ready (s.pc m) := by
      have hv := inv.pendingValid m
      rw [hpend] at hv
      exact hv
    cases b with
    | writeChoosingTrue =>
      have hpc : s.pc m = .setChoosing := hready
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = m
        · subst m; simp [inv.regionSync i, hpc, Access.result]
        · simp [h, inv.regionSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [Access.result]
        · have hne : Reg.choosing i ≠ Reg.choosing m := fun eq => h (by cases eq; rfl)
          simp [h, hne, inv.choosingSync i]
      · intro i
        have hne : Reg.number i ≠ Reg.choosing m := fun eq => by cases eq
        by_cases h : i = m
        · subst m; simp [hne, inv.numberSync i, hpc, Access.result]
        · simp [h, hne, inv.numberSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [Access.result, cursorValid_beginScan]
        · simp [h, inv.cursorValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [Access.result, ticketValid_beginScan]
        · simp [h, inv.ticketValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [PendingValid]
        · simp [h, inv.pendingValid i]
      · intro i j hwatch
        by_cases him : i = m
        · subst him
          rcases hwatch with hw0 | ho
          · simp [Access.result] at hw0
            exact False.elim (watched_beginScan i j hw0)
          · simp [Pending.isOverlappedWaitChoosing] at ho
        · have hw0 : Watching s i j := by
            rcases hwatch with hw0 | ho
            · exact .inl (by simpa [him] using hw0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            simp [him, Access.result]
            exact scanBound_beginScan (s.pc i).ticket him
          · simpa [him, hjm] using inv.watchedInv i j hw0
      · intro i j hc hpn
        by_cases him : i = m
        · subst him
          rcases hc with hc0 | ho
          · simp [Access.result] at hc0
            exact False.elim (certified_beginScan i j hc0)
          · simp [Pending.isOverlappedWaitNum] at ho
        · by_cases hjm : j = m
          · subst hjm
            simp [Access.result] at hpn
            exact False.elim (postNumber_beginScan j hpn)
          · have hc0 : CertifiedOrOverlapWait s i j := by
              rcases hc with hc0 | ho
              · exact .inl (by simpa [him] using hc0)
              · exact .inr (by simpa [him] using ho)
            have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

    | writeNumber =>
      rcases hready with ⟨acc, hpc⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = m
        · subst m; simp [inv.regionSync i, hpc, Access.result]
        · simp [h, inv.regionSync i]
      · intro i
        have hne : Reg.choosing i ≠ Reg.number m := fun eq => by cases eq
        by_cases h : i = m
        · subst m; simp [hne, inv.choosingSync i, hpc, Access.result]
        · simp [h, hne, inv.choosingSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result]
        · have hne : Reg.number i ≠ Reg.number m := fun eq => h (by cases eq; rfl)
          simp [h, hne, inv.numberSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result]
        · simp [h, inv.cursorValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result]
        · simp [h, inv.ticketValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [PendingValid]
        · simp [h, inv.pendingValid i]
      · intro i j hwatch
        by_cases him : i = m
        · subst him
          rcases hwatch with hw0 | ho
          · simp [hpc, Access.result, PC.watched] at hw0
          · simp [Pending.isOverlappedWaitChoosing] at ho
        · have hw0 : Watching s i j := by
            rcases hwatch with hw0 | ho
            · exact .inl (by simpa [him] using hw0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm; simp [hpc, Access.result, ScanBound]
          · simpa [him, hjm] using inv.watchedInv i j hw0
      · intro i j hc hpn
        by_cases him : i = m
        · subst him
          rcases hc with hc0 | ho
          · simp [hpc, Access.result, PC.certified] at hc0
          · simp [Pending.isOverlappedWaitNum] at ho
        · have hc0 : CertifiedOrOverlapWait s i j := by
            rcases hc with hc0 | ho
            · exact .inl (by simpa [him] using hc0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            have hw0 : Watching s i j := hc0.watching (inv.pendingValid i)
            have hsb := inv.watchedInv i j hw0
            rw [hpc] at hsb
            have hle : (s.pc i).ticket ≤ acc := hsb
            simp [him, hpc, Access.result]
            exact .inl (by omega)
          · have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

    | writeChoosingFalse =>
      rcases hready with ⟨t, hpc⟩
      have htpos : 0 < t := by
        have htv := inv.ticketValid m
        rw [hpc] at htv
        exact htv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = m
        · subst m; simp [inv.regionSync i, hpc, Access.result]
        · simp [h, inv.regionSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result]
        · have hne : Reg.choosing i ≠ Reg.choosing m := fun eq => h (by cases eq; rfl)
          simp [h, hne, inv.choosingSync i]
      · intro i
        have hne : Reg.number i ≠ Reg.choosing m := fun eq => by cases eq
        by_cases h : i = m
        · subst m; simp [hne, inv.numberSync i, hpc, Access.result]
        · simp [h, hne, inv.numberSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result, cursorValid_beginWait]
        · simp [h, inv.cursorValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result, ticketValid_beginWait i htpos]
        · simp [h, inv.ticketValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [PendingValid]
        · simp [h, inv.pendingValid i]
      · intro i j hwatch
        by_cases him : i = m
        · subst him
          rcases hwatch with hw0 | ho
          · simp [hpc, Access.result] at hw0
            exact False.elim (watched_beginWait i j t hw0)
          · simp [Pending.isOverlappedWaitChoosing] at ho
        · have hw0 : Watching s i j := by
            rcases hwatch with hw0 | ho
            · exact .inl (by simpa [him] using hw0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            simp [hpc, Access.result]
            unfold beginWait; cases firstPeer j <;> trivial
          · simpa [him, hjm] using inv.watchedInv i j hw0
      · intro i j hc hpn
        by_cases him : i = m
        · subst him
          rcases hc with hc0 | ho
          · simp [hpc, Access.result] at hc0
            exact False.elim (certified_beginWait i j t hc0)
          · simp [Pending.isOverlappedWaitNum] at ho
        · have hc0 : CertifiedOrOverlapWait s i j := by
            rcases hc with hc0 | ho
            · exact .inl (by simpa [him] using hc0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            have hpn0 : (s.pc j).postNumber := by rw [hpc]; trivial
            have hlex := inv.certifiedInv i j hc0 hpn0
            rw [hpc] at hlex
            simpa [him, hpc, Access.result, ticket_beginWait] using hlex
          · have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

    | resetNumber =>
      rcases hready with ⟨t, hpc⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = m
        · subst m; simp [inv.regionSync i, hpc, Access.result]
        · simp [h, inv.regionSync i]
      · intro i
        have hne : Reg.choosing i ≠ Reg.number m := fun eq => by cases eq
        by_cases h : i = m
        · subst m; simp [hne, inv.choosingSync i, hpc, Access.result]
        · simp [h, hne, inv.choosingSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [Access.result]
        · have hne : Reg.number i ≠ Reg.number m := fun eq => h (by cases eq; rfl)
          simp [h, hne, inv.numberSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [Access.result]
        · simp [h, inv.cursorValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [Access.result]
        · simp [h, inv.ticketValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [PendingValid]
        · simp [h, inv.pendingValid i]
      · intro i j hwatch
        by_cases him : i = m
        · subst him
          rcases hwatch with hw0 | ho
          · simp [Access.result, PC.watched] at hw0
          · simp [Pending.isOverlappedWaitChoosing] at ho
        · have hw0 : Watching s i j := by
            rcases hwatch with hw0 | ho
            · exact .inl (by simpa [him] using hw0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm; simp [Access.result, ScanBound]
          · simpa [him, hjm] using inv.watchedInv i j hw0
      · intro i j hc hpn
        by_cases him : i = m
        · subst him
          rcases hc with hc0 | ho
          · simp [Access.result, PC.certified] at hc0
          · simp [Pending.isOverlappedWaitNum] at ho
        · by_cases hjm : j = m
          · subst hjm; simp [Access.result, PC.postNumber] at hpn
          · have hc0 : CertifiedOrOverlapWait s i j := by
              rcases hc with hc0 | ho
              · exact .inl (by simpa [him] using hc0)
              · exact .inr (by simpa [him] using ho)
            have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

    | readScanNum _ _ | readWaitChoosing _ _ | readWaitNum _ _ =>
      simp [Access.writes] at hw

  | beginRead m x b hr hpend hready =>
    refine ⟨inv.regionSync, inv.choosingSync, inv.numberSync, inv.cursorValid, inv.ticketValid, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = m
      · subst h; simp [PendingValid, hready]
      · simp [h, inv.pendingValid i]
    · intro i j hwatch
      by_cases him : i = m
      · subst him
        rcases hwatch with hw0 | ho
        · have hsb := inv.watchedInv i j (.inl hw0)
          by_cases hjm : j = i
          · exact False.elim (watched_ne hw0 hjm)
          · simpa [hjm] using hsb
        · simp at ho
          cases b with
          | readWaitChoosing k ne =>
            cases hwp : writePending s (.choosing k)
            · rw [hwp] at ho
              simp [Pending.isOverlappedWaitChoosing] at ho
            · rw [hwp] at ho
              dsimp [Pending.isOverlappedWaitChoosing] at ho
              have eq := ho.2
              subst j
              rcases writePending_choosing_cases (inv.pendingValid k) hwp with hpc | ⟨t, hpc⟩
              · rw [hpc]; trivial
              · rw [hpc]; trivial
          | _ => simp [Pending.isOverlappedWaitChoosing] at ho
      · have hw0 : Watching s i j := by
          rcases hwatch with hw0 | ho
          · exact .inl hw0
          · exact .inr (by simpa [him] using ho)
        have hsb := inv.watchedInv i j hw0
        by_cases hjm : j = m
        · subst hjm
          cases b with
          | readScanNum k ne =>
            rcases hready with ⟨acc, hpc⟩
            rw [hpc] at hsb ⊢
            refine ⟨hsb.1, fun hk => ?_⟩
            subst k
            right
            have hpd : (s.pc i).postDoorway := hw0.postDoorway (inv.pendingValid i)
            have hwp : writePending s (.number i) = false :=
              writePending_number_false_of_postDoorway (inv.pendingValid i) hpd
            simp [Pending.isOverlappedRead, hwp]
          | readWaitChoosing k ne =>
            rcases hready with ⟨t, hpc⟩; rw [hpc]; trivial
          | readWaitNum k ne =>
            rcases hready with ⟨t, hpc⟩; rw [hpc]; trivial
          | _ => simp [Access.writes] at hr
        · simpa [hjm] using hsb
    · intro i j hc hpn
      by_cases him : i = m
      · subst him
        rcases hc with hc0 | ho
        · exact inv.certifiedInv i j (.inl hc0) hpn
        · simp at ho
          cases b with
          | readWaitNum k ne =>
            cases hwp : writePending s (.number k)
            · rw [hwp] at ho
              simp [Pending.isOverlappedWaitNum] at ho
            · rw [hwp] at ho
              dsimp [Pending.isOverlappedWaitNum] at ho
              have eq := ho.2
              subst j
              exfalso
              rcases writePending_number_cases (inv.pendingValid k) hwp with ⟨acc, hpc⟩ | ⟨t, hpc⟩ <;>
                rw [hpc] at hpn <;> exact hpn
          | _ => simp [Pending.isOverlappedWaitNum] at ho
      · have hc0 : CertifiedOrOverlapWait s i j := by
          rcases hc with hc0 | ho
          · exact .inl hc0
          · exact .inr (by simpa [him] using ho)
        exact inv.certifiedInv i j hc0 hpn

  | endRead m x b hr ov v hpend hclean =>
    have hready : b.ready (s.pc m) := by
      have hv := inv.pendingValid m
      rw [hpend] at hv
      exact hv
    cases b with
    | readScanNum k ne =>
      rcases hready with ⟨acc, hpc⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = m
        · subst m; simp [inv.regionSync i, hpc, Access.result]
        · simp [h, inv.regionSync i]
      · intro i
        by_cases h : i = m
        · subst m; simp [inv.choosingSync i, hpc, Access.result]
        · simp [h, inv.choosingSync i]
      · intro i
        by_cases h : i = m
        · subst m; simp [inv.numberSync i, hpc, Access.result]
        · simp [h, inv.numberSync i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result, cursorValid_nextScan]
        · simp [h, inv.cursorValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [hpc, Access.result, ticketValid_nextScan]
        · simp [h, inv.ticketValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [PendingValid]
        · simp [h, inv.pendingValid i]
      · intro i j hwatch
        by_cases him : i = m
        · subst him
          rcases hwatch with hw0 | ho
          · simp [hpc, Access.result] at hw0
            exact False.elim (watched_nextScan i k j (max acc v) hw0)
          · simp [Pending.isOverlappedWaitChoosing] at ho
        · have hw0 : Watching s i j := by
            rcases hwatch with hw0 | ho
            · exact .inl (by simpa [him] using hw0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            have hsb := inv.watchedInv i j hw0
            rw [hpc] at hsb
            simp [him, hpc, Access.result]
            apply scanBound_nextScan him hsb
            intro hki hcov
            rw [hpend] at hcov
            cases ov
            · have hv := hclean rfl
              rw [hv, inv.numberSync k, hki]
            · simp [Pending.isOverlappedRead] at hcov
          · simpa [him, hjm] using inv.watchedInv i j hw0
      · intro i j hc hpn
        by_cases him : i = m
        · subst him
          rcases hc with hc0 | ho
          · simp [hpc, Access.result] at hc0
            exact False.elim (certified_nextScan i k j (max acc v) hc0)
          · simp [Pending.isOverlappedWaitNum] at ho
        · by_cases hjm : j = m
          · subst hjm
            simp [hpc, Access.result] at hpn
            exact False.elim (postNumber_nextScan j k (max acc v) hpn)
          · have hc0 : CertifiedOrOverlapWait s i j := by
              rcases hc with hc0 | ho
              · exact .inl (by simpa [him] using hc0)
              · exact .inr (by simpa [him] using ho)
            have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

    | readWaitChoosing k ne =>
      rcases hready with ⟨t, hpc⟩
      have htpos : 0 < t := by
        have htv := inv.ticketValid m
        rw [hpc] at htv
        exact htv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = m
        · subst h; cases v <;> simp [inv.regionSync i, hpc, Access.result]
        · simp [h, inv.regionSync i]
      · intro i
        by_cases h : i = m
        · subst h; cases v <;> simp [inv.choosingSync i, hpc, Access.result]
        · simp [h, inv.choosingSync i]
      · intro i
        by_cases h : i = m
        · subst h; cases v <;> simp [inv.numberSync i, hpc, Access.result]
        · simp [h, inv.numberSync i]
      · intro i
        by_cases h : i = m
        · subst h; cases v <;> simp [hpc, Access.result, ne]
        · simp [h, inv.cursorValid i]
      · intro i
        by_cases h : i = m
        · subst h; cases v <;> simp [hpc, Access.result, htpos]
        · simp [h, inv.ticketValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [PendingValid]
        · simp [h, inv.pendingValid i]
      · intro i j hwatch
        by_cases him : i = m
        · subst him
          rcases hwatch with hw0 | ho
          · simp [hpc, Access.result] at hw0
            cases v
            · simp [PC.watched] at hw0
              have hjm : j ≠ i := hw0.2
              by_cases hjk : j = k
              · subst hjk
                cases ov
                · have hreg : s.reg (.choosing j) = false := (hclean rfl).symm
                  have hch : (s.pc j).choosing = false := by
                    rw [← inv.choosingSync j, hreg]
                  simp [hjm]
                  cases hpcj : s.pc j <;> simp [hpcj, PC.choosing] at hch <;> simp [ScanBound]
                · have hw_prev : Watching s i j :=
                    .inr (by rw [hpend]; simp [Pending.isOverlappedWaitChoosing])
                  have hsb := inv.watchedInv i j hw_prev
                  rw [hpc] at hsb
                  simpa [hjm, hpc, Access.result] using hsb
              · have hlt : j.val < k.val := by
                  have hvne : j.val ≠ k.val := fun eq => hjk (Fin.ext eq)
                  omega
                have hw_prev : Watching s i j := .inl (by rw [hpc]; exact ⟨hlt, hjm⟩)
                have hsb := inv.watchedInv i j hw_prev
                rw [hpc] at hsb
                simpa [hjm, hpc, Access.result] using hsb
            · simp [PC.watched] at hw0
              have hjm : j ≠ i := hw0.2
              have hw_prev : Watching s i j := .inl (by rw [hpc]; exact hw0)
              have hsb := inv.watchedInv i j hw_prev
              rw [hpc] at hsb
              simpa [hjm, hpc, Access.result] using hsb
          · simp [Pending.isOverlappedWaitChoosing] at ho
        · have hw0 : Watching s i j := by
            rcases hwatch with hw0 | ho
            · exact .inl (by simpa [him] using hw0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm; cases v <;> simp [hpc, Access.result, ScanBound]
          · simpa [him, hjm] using inv.watchedInv i j hw0
      · intro i j hc hpn
        by_cases him : i = m
        · subst him
          rcases hc with hc0 | ho
          · have hcert : (s.pc i).certified i j := by
              rw [hpc]
              cases v <;> simpa [hpc, Access.result, PC.certified] using hc0
            have hjm : j ≠ i := watched_ne (certified_watched hcert)
            have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            have hlex := inv.certifiedInv i j (.inl hcert) hpn0
            rw [hpc] at hlex
            cases v <;> simpa [hjm, hpc, Access.result] using hlex
          · simp [Pending.isOverlappedWaitNum] at ho
        · have hc0 : CertifiedOrOverlapWait s i j := by
            rcases hc with hc0 | ho
            · exact .inl (by simpa [him] using hc0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            have hpn0 : (s.pc j).postNumber := by rw [hpc]; trivial
            have hlex := inv.certifiedInv i j hc0 hpn0
            rw [hpc] at hlex
            cases v <;> simpa [him, hpc, Access.result] using hlex
          · have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

    | readWaitNum k ne =>
      rcases hready with ⟨t, hpc⟩
      have htpos : 0 < t := by
        have htv := inv.ticketValid m
        rw [hpc] at htv
        exact htv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = m
        · subst h
          by_cases hcond : v = 0 ∨ lexLt t i v k <;>
            simp [inv.regionSync i, hpc, Access.result, hcond]
        · simp [h, inv.regionSync i]
      · intro i
        by_cases h : i = m
        · subst h
          by_cases hcond : v = 0 ∨ lexLt t i v k <;>
            simp [inv.choosingSync i, hpc, Access.result, hcond]
        · simp [h, inv.choosingSync i]
      · intro i
        by_cases h : i = m
        · subst h
          by_cases hcond : v = 0 ∨ lexLt t i v k <;>
            simp [inv.numberSync i, hpc, Access.result, hcond]
        · simp [h, inv.numberSync i]
      · intro i
        by_cases h : i = m
        · subst h
          by_cases hcond : v = 0 ∨ lexLt t i v k <;>
            simp [hpc, Access.result, hcond, ne, cursorValid_nextWait]
        · simp [h, inv.cursorValid i]
      · intro i
        by_cases h : i = m
        · subst h
          by_cases hcond : v = 0 ∨ lexLt t i v k <;>
            simp [hpc, Access.result, hcond, htpos, ticketValid_nextWait i k htpos]
        · simp [h, inv.ticketValid i]
      · intro i
        by_cases h : i = m
        · subst h; simp [PendingValid]
        · simp [h, inv.pendingValid i]
      · intro i j hwatch
        by_cases him : i = m
        · subst him
          rcases hwatch with hw0 | ho
          · by_cases hcond : v = 0 ∨ lexLt t i v k
            · simp [hpc, Access.result, hcond] at hw0
              have hw_prev_pair := watched_nextWait hw0
              have hjm : j ≠ i := hw_prev_pair.2
              have hw_prev : Watching s i j := .inl (by rw [hpc]; exact hw_prev_pair)
              have hsb := inv.watchedInv i j hw_prev
              rw [hpc] at hsb
              simpa [hjm, hpc, Access.result, hcond, ticket_nextWait] using hsb
            · simp [hpc, Access.result, hcond] at hw0
              have hjm : j ≠ i := hw0.2
              have hw_prev : Watching s i j := .inl (by rw [hpc]; exact hw0)
              have hsb := inv.watchedInv i j hw_prev
              rw [hpc] at hsb
              simpa [hjm, hpc, Access.result, hcond] using hsb
          · simp [Pending.isOverlappedWaitChoosing] at ho
        · have hw0 : Watching s i j := by
            rcases hwatch with hw0 | ho
            · exact .inl (by simpa [him] using hw0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            by_cases hcond : v = 0 ∨ lexLt t j v k
            · simp [hpc, Access.result, hcond]
              unfold nextWait; cases nextPeer j k <;> trivial
            · simp [hpc, Access.result, hcond, ScanBound]
          · simpa [him, hjm] using inv.watchedInv i j hw0
      · intro i j hc hpn
        by_cases him : i = m
        · subst him
          rcases hc with hc0 | ho
          · by_cases hcond : v = 0 ∨ lexLt t i v k
            · simp [hpc, Access.result, hcond] at hc0
              have hpair := certified_nextWait hc0
              have hjm : j ≠ i := hpair.2
              have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
              by_cases hjk : j = k
              · subst hjk
                simp [hjm, hpc, Access.result, hcond]
                cases ov
                · have hv : v = (s.pc j).ticket := by rw [hclean rfl, inv.numberSync j]
                  have hpos : 0 < (s.pc j).ticket := by
                    have htv := inv.ticketValid j
                    cases hpcj : s.pc j <;> rw [hpcj] at hpn0 htv <;> first | exact False.elim hpn0 | exact htv
                  rcases hcond with hv0 | hlex
                  · exact False.elim (Nat.ne_of_gt hpos (hv.symm.trans hv0))
                  · rwa [hv] at hlex
                · have hc_prev : CertifiedOrOverlapWait s i j :=
                    .inr (by rw [hpend]; simp [Pending.isOverlappedWaitNum])
                  have hlex := inv.certifiedInv i j hc_prev hpn0
                  rwa [hpc] at hlex
              · have hlt : j.val < k.val := by
                  have hvne : j.val ≠ k.val := fun eq => hjk (Fin.ext eq)
                  omega
                have hc_prev : CertifiedOrOverlapWait s i j := .inl (by rw [hpc]; exact ⟨hlt, hjm⟩)
                have hlex := inv.certifiedInv i j hc_prev hpn0
                rw [hpc] at hlex
                simpa [hjm, hpc, Access.result, hcond, ticket_nextWait] using hlex
            · simp [hpc, Access.result, hcond] at hc0
              have hjm : j ≠ i := hc0.2
              have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
              have hc_prev : CertifiedOrOverlapWait s i j := .inl (by rw [hpc]; exact hc0)
              have hlex := inv.certifiedInv i j hc_prev hpn0
              rw [hpc] at hlex
              simpa [hjm, hpc, Access.result, hcond] using hlex
          · simp [Pending.isOverlappedWaitNum] at ho
        · have hc0 : CertifiedOrOverlapWait s i j := by
            rcases hc with hc0 | ho
            · exact .inl (by simpa [him] using hc0)
            · exact .inr (by simpa [him] using ho)
          by_cases hjm : j = m
          · subst hjm
            have hpn0 : (s.pc j).postNumber := by rw [hpc]; trivial
            have hlex := inv.certifiedInv i j hc0 hpn0
            rw [hpc] at hlex
            by_cases hcond : v = 0 ∨ lexLt t j v k <;>
              simpa [him, hpc, Access.result, hcond, ticket_nextWait] using hlex
          · have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
            simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

    | writeChoosingTrue | writeNumber | writeChoosingFalse | resetNumber =>
      simp [Access.writes] at hr

  | grant m t hpend hpc =>
    have htpos : 0 < t := by
      have htv := inv.ticketValid m
      rw [hpc] at htv
      exact htv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.region]
      · simp [h, inv.regionSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.choosingSync i, hpc]
      · simp [h, inv.choosingSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.numberSync i, hpc]
      · simp [h, inv.numberSync i]
    · intro i
      by_cases h : i = m
      · subst h; simp [CursorValid]
      · simp [h, inv.cursorValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.ticketValid, htpos]
      · simp [h, inv.ticketValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [hpend, PendingValid]
      · simp [h, inv.pendingValid i]
    · intro i j hwatch
      by_cases him : i = m
      · subst him
        rcases hwatch with hw0 | ho
        · simp [PC.watched] at hw0
          have hw_prev : Watching s i j := .inl (by rw [hpc]; exact hw0)
          have hsb := inv.watchedInv i j hw_prev
          rw [hpc] at hsb
          simpa [hw0] using hsb
        · rw [hpend] at ho; exact False.elim ho
      · have hw0 : Watching s i j := by
          rcases hwatch with hw0 | ho
          · exact .inl (by simpa [him] using hw0)
          · exact .inr ho
        by_cases hjm : j = m
        · subst hjm; simp [ScanBound]
        · simpa [him, hjm] using inv.watchedInv i j hw0
    · intro i j hc hpn
      by_cases him : i = m
      · subst him
        rcases hc with hc0 | ho
        · simp [PC.certified] at hc0
          have hc_prev : CertifiedOrOverlapWait s i j := .inl (by rw [hpc]; exact hc0)
          have hpn0 : (s.pc j).postNumber := by simpa [hc0] using hpn
          have hlex := inv.certifiedInv i j hc_prev hpn0
          rw [hpc] at hlex
          simpa [hc0] using hlex
        · rw [hpend] at ho; exact False.elim ho
      · have hc0 : CertifiedOrOverlapWait s i j := by
          rcases hc with hc0 | ho
          · exact .inl (by simpa [him] using hc0)
          · exact .inr ho
        by_cases hjm : j = m
        · subst hjm
          have hpn0 : (s.pc j).postNumber := by rw [hpc]; trivial
          have hlex := inv.certifiedInv i j hc0 hpn0
          rw [hpc] at hlex
          simpa [him] using hlex
        · have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
          simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

  | exitReq m t hpend hpc =>
    have htpos : 0 < t := by
      have htv := inv.ticketValid m
      rw [hpc] at htv
      exact htv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.region]
      · simp [h, inv.regionSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.choosingSync i, hpc]
      · simp [h, inv.choosingSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.numberSync i, hpc]
      · simp [h, inv.numberSync i]
    · intro i
      by_cases h : i = m
      · subst h; simp [CursorValid]
      · simp [h, inv.cursorValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.ticketValid, htpos]
      · simp [h, inv.ticketValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [hpend, PendingValid]
      · simp [h, inv.pendingValid i]
    · intro i j hwatch
      by_cases him : i = m
      · subst him
        rcases hwatch with hw0 | ho
        · simp [PC.watched] at hw0
        · rw [hpend] at ho; exact False.elim ho
      · have hw0 : Watching s i j := by
          rcases hwatch with hw0 | ho
          · exact .inl (by simpa [him] using hw0)
          · exact .inr ho
        by_cases hjm : j = m
        · subst hjm; simp [ScanBound]
        · simpa [him, hjm] using inv.watchedInv i j hw0
    · intro i j hc hpn
      by_cases him : i = m
      · subst him
        rcases hc with hc0 | ho
        · simp [PC.certified] at hc0
        · rw [hpend] at ho; exact False.elim ho
      · by_cases hjm : j = m
        · subst hjm; simp [PC.postNumber] at hpn
        · have hc0 : CertifiedOrOverlapWait s i j := by
            rcases hc with hc0 | ho
            · exact .inl (by simpa [him] using hc0)
            · exact .inr ho
          have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
          simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

  | done m hpend hpc =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.region]
      · simp [h, inv.regionSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.choosingSync i, hpc]
      · simp [h, inv.choosingSync i]
    · intro i
      by_cases h : i = m
      · subst m; simp [inv.numberSync i, hpc]
      · simp [h, inv.numberSync i]
    · intro i
      by_cases h : i = m
      · subst h; simp [CursorValid]
      · simp [h, inv.cursorValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [PC.ticketValid]
      · simp [h, inv.ticketValid i]
    · intro i
      by_cases h : i = m
      · subst h; simp [hpend, PendingValid]
      · simp [h, inv.pendingValid i]
    · intro i j hwatch
      by_cases him : i = m
      · subst him
        rcases hwatch with hw0 | ho
        · simp [PC.watched] at hw0
        · rw [hpend] at ho; exact False.elim ho
      · have hw0 : Watching s i j := by
          rcases hwatch with hw0 | ho
          · exact .inl (by simpa [him] using hw0)
          · exact .inr ho
        by_cases hjm : j = m
        · subst hjm; simp [ScanBound]
        · simpa [him, hjm] using inv.watchedInv i j hw0
    · intro i j hc hpn
      by_cases him : i = m
      · subst him
        rcases hc with hc0 | ho
        · simp [PC.certified] at hc0
        · rw [hpend] at ho; exact False.elim ho
      · by_cases hjm : j = m
        · subst hjm; simp [PC.postNumber] at hpn
        · have hc0 : CertifiedOrOverlapWait s i j := by
            rcases hc with hc0 | ho
            · exact .inl (by simpa [him] using hc0)
            · exact .inr ho
          have hpn0 : (s.pc j).postNumber := by simpa [hjm] using hpn
          simpa [him, hjm] using inv.certifiedInv i j hc0 hpn0

theorem reachable_inv {s : State n} (hreach : Reachable s) : Inv s := by
  induction hreach with
  | init => exact inv_init
  | step _ hst ih => exact inv_step ih hst

/-! ### Standalone Mutual Exclusion and Cyclic User Interface -/

/-- Cyclic user-interface discipline on `remainder → trying → critical → exit → remainder`. -/
def Cyclic (i : Fin n) (r₁ : Region) (a : Action n) (r₂ : Region) : Prop :=
  match a with
  | .tryReq j => if j = i then r₁ = .remainder ∧ r₂ = .trying else r₂ = r₁
  | .grant j => if j = i then r₁ = .trying ∧ r₂ = .critical else r₂ = r₁
  | .exitReq j => if j = i then r₁ = .critical ∧ r₂ = .exit else r₂ = r₁
  | .done j => if j = i then r₁ = .exit ∧ r₂ = .remainder else r₂ = r₁
  | _ => r₂ = r₁

theorem reachable_cyclic {s s' : State n} {a : Action n}
    (hreach : Reachable s) (hst : Step s a s') (i : Fin n) :
    Cyclic i (s.region i) a (s'.region i) := by
  have inv := reachable_inv hreach
  cases hst with
  | tryReq j _ hpc =>
    dsimp [Cyclic]
    by_cases h : j = i
    · subst i; simp [inv.regionSync j, hpc]
    · simp [h, Ne.symm h]
  | grant j t _ hpc =>
    dsimp [Cyclic]
    by_cases h : j = i
    · subst i; simp [inv.regionSync j, hpc]
    · simp [h, Ne.symm h]
  | exitReq j t _ hpc =>
    dsimp [Cyclic]
    by_cases h : j = i
    · subst i; simp [inv.regionSync j, hpc]
    · simp [h, Ne.symm h]
  | done j _ hpc =>
    dsimp [Cyclic]
    by_cases h : j = i
    · subst i; simp [inv.regionSync j, hpc]
    · simp [h, Ne.symm h]
  | beginWrite _ _ _ _ _ _ | endWrite _ _ _ _ _ | beginRead _ _ _ _ _ _ | endRead _ _ _ _ _ _ _ _ =>
    rfl

theorem pc_eq_critical_of_region {s : State n} (inv : Inv s) {i : Fin n}
    (h : s.region i = .critical) : ∃ t, s.pc i = .critical t := by
  have hr := inv.regionSync i
  rw [h] at hr
  cases hpc : s.pc i with
  | critical t => exact ⟨t, rfl⟩
  | _ => rw [hpc] at hr; cases hr

/-- Lynch Theorem 10.28 / Exercise 10.24 (Mutual Exclusion): at most one process
is in the critical region in any reachable state of the safe-register Bakery system. -/
theorem mutual_exclusion {s : State n} (hreach : Reachable s) {i j : Fin n}
    (hi : s.region i = .critical) (hj : s.region j = .critical) : i = j := by
  by_contra hne
  have inv := reachable_inv hreach
  obtain ⟨t₁, hpci⟩ := pc_eq_critical_of_region inv hi
  obtain ⟨t₂, hpcj⟩ := pc_eq_critical_of_region inv hj
  have h1 : lexLt t₁ i t₂ j := by
    have hcert : CertifiedOrOverlapWait s i j := .inl (by rw [hpci]; exact Ne.symm hne)
    have hpn : (s.pc j).postNumber := by rw [hpcj]; trivial
    have hlex := inv.certifiedInv i j hcert hpn
    rwa [hpci, hpcj] at hlex
  have h2 : lexLt t₂ j t₁ i := by
    have hcert : CertifiedOrOverlapWait s j i := .inl (by rw [hpcj]; exact hne)
    have hpn : (s.pc i).postNumber := by rw [hpci]; trivial
    have hlex := inv.certifiedInv j i hcert hpn
    rwa [hpcj, hpci] at hlex
  exact lexLt_asymm h1 h2

end DistributedAlgorithms.MutualExclusion.Bakery.Safe
