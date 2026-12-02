import DistributedAlgorithms.MutualExclusion.PetersonNPMachine

/-! Single-actor transitions observed in compositions with cyclic users. -/
namespace DistributedAlgorithms.MutualExclusion.PetersonNP

open IOA
open SharedMemory.LocalReplay (Op)
variable {m : Nat} {U : Collection (signature m)}

abbrev Turns (m : Nat) := Level m → Id m
def turns (s : Config U) : Turns m := fun k => s.1.heap (.turn k)
def flags (s : Config U) : Id m → Fin (m+2) := fun j => s.1.heap (.flag j)
def localPC (s : Config U) (i : Id m) : PC m := Local.pc (s.1.proc i)

/-- The observation of one primitive action, retaining the target of a flag
read. Each premise concerns the pre-state of that one action. -/
inductive Move (i : Id m) (o : Turns m) (f : Id m → Fin (m+2)) :
    PC m → PC m → Turns m → Prop where
  | idle p : Move i o f p p o
  | request : Move i o f .rem (.setFlag 0) o
  | raise k : Move i o f (.setFlag k) (.setTurn k) o
  | claim k : Move i o f (.setTurn k) (.checkFlag k {i}) (Function.update o k i)
  | more k S j (fresh : j ∉ S) (low : (f j).val ≤ k.val)
      (partialScan : insert j S ≠ Finset.univ) :
      Move i o f (.checkFlag k S) (.checkFlag k (insert j S)) o
  | last k S j (fresh : j ∉ S) (low : (f j).val ≤ k.val)
      (full : insert j S = Finset.univ) : Move i o f (.checkFlag k S) (advance k) o
  | busy k S j (fresh : j ∉ S) (high : k.val < (f j).val) :
      Move i o f (.checkFlag k S) (.checkTurn k) o
  | retry k (mine : o k = i) : Move i o f (.checkTurn k) (.checkFlag k {i}) o
  | pass k (other : o k ≠ i) : Move i o f (.checkTurn k) (advance k) o
  | grant : Move i o f .leaveTry .critical o
  | release : Move i o f .critical .reset o
  | reset : Move i o f .reset .leaveExit o
  | done : Move i o f .leaveExit .rem o

def Aligned (s : Config U) := ∀ i, flags s i = (localPC s i).flag ∧
  regionAt U s i = (localPC s i).region ∧ s.1.proc i = (localPC s i).encode

private theorem access_move {i : Id m} {x} (a : Access i x) {p q : PC m}
    {h g : (x : Register m) → x.Value}
    (hf : h (.flag i) = p.flag) (ready : a.ready p)
    (out : (q,g x) = a.result p (h x)) (away : ∀ y, y ≠ x → g y = h y) :
    Move i (fun k => h (.turn k)) (fun j => h (.flag j)) p q (fun k => g (.turn k)) ∧
    g (.flag i) = q.flag ∧ q.region = p.region ∧
    ∀ j, j ≠ i → g (.flag j) = h (.flag j) := by
  have pc := congrArg Prod.fst out
  have val := congrArg Prod.snd out
  cases a with
  | setFlag | reset =>
    obtain ⟨_,rfl⟩ := ready
    simp only [Access.result, PC.level] at pc val
    subst q
    have tr := funext fun k => away (.turn k) (by simp)
    rw [tr]
    exact ⟨by constructor, val, rfl, fun j ne => away _ (by simpa using ne)⟩
  | setTurn k =>
    change p = .setTurn k at ready
    subst p
    change q = .checkFlag k {i} at pc
    subst q
    have tr : (fun l => g (.turn l)) = Function.update (fun l => h (.turn l)) k i := by
      funext l
      by_cases eq : l = k
      · subst l; rw [Function.update_self]; exact val
      · simpa [eq] using away (.turn l) (by simpa using eq)
    rw [tr]
    exact ⟨.claim k, (away _ (by simp)).trans hf, rfl, fun j _ => away _ (by simp)⟩
  | checkFlag j =>
    obtain ⟨k,S,rfl,_,fresh⟩ := ready
    have same : g = h := by
      funext y
      by_cases eq : y = .flag j
      · subst y; exact val
      · exact away _ eq
    subst g
    by_cases low : (h (.flag j)).val ≤ k.val
    · by_cases full : insert j S = Finset.univ
      · simp [Access.result,PC.level,PC.seen,low,full] at pc
        subst q
        exact ⟨.last k S j fresh low full, by rw [advance_flag]; exact hf, advance_region _, fun _ _ => rfl⟩
      · simp [Access.result,PC.level,PC.seen,low,full] at pc
        subst q
        exact ⟨.more k S j fresh low full, hf, rfl, fun _ _ => rfl⟩
    · simp [Access.result,PC.level,low] at pc
      subst q
      exact ⟨.busy k S j fresh (by omega), hf, rfl, fun _ _ => rfl⟩
  | checkTurn k =>
    change p = .checkTurn k at ready
    subst p
    have same : g = h := by
      funext y
      by_cases eq : y = .turn k
      · subst y; exact val
      · exact away _ eq
    subst g
    by_cases mine : h (.turn k) = i
    · simp [Access.result,mine] at pc
      subst q
      exact ⟨.retry k mine, hf, rfl, fun _ _ => rfl⟩
    · simp [Access.result,mine] at pc
      subst q
      exact ⟨.pass k mine, by rw [advance_flag]; exact hf, advance_region _, fun _ _ => rfl⟩

theorem simulate_step {s t : Config U} {i op} (inv : Aligned s)
    (st : (closed (machine m) U).step s ⟨i,op⟩ t) :
    Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
  obtain ⟨⟨effect,frame⟩,user,others⟩ := st
  have align (own : flags t i = (localPC t i).flag)
      (region : regionAt U t i = (localPC t i).region)
      (canonical : t.1.proc i = (localPC t i).encode)
      (rest : ∀ j, j ≠ i → flags t j = flags s j) : Aligned t := by
    intro j
    by_cases eq : j = i
    · exact eq ▸ ⟨own,region,canonical⟩
    · have same : localPC t j = localPC s j := congrArg Local.pc (frame j eq)
      rw [same]
      exact ⟨(rest j eq).trans (inv j).1, (congrArg U.region (others j eq)).trans (inv j).2.1,
        (frame j eq).trans (inv j).2.2⟩
  cases op with
  | internal a => exact nomatch a
  | access x a =>
    obtain ⟨ready,out,away⟩ := effect
    change (t.1.proc i,t.1.heap x) = a.perform (s.1.proc i) (s.1.heap x) at out
    have enabled : a.ready (localPC s i) := ready
    rw [(inv i).2.2] at out
    obtain ⟨post,val⟩ := Prod.mk.inj (out.trans (a.perform_encode _ enabled _))
    have pc : localPC t i = (a.result (localPC s i) (s.1.heap x)).1 := by
      unfold localPC; rw [post, PC.decode_encode]; rfl
    have canonical : t.1.proc i = (localPC t i).encode := by rwa [pc]
    obtain ⟨move,own,reg,rest⟩ := access_move a (inv i).1 enabled (Prod.ext pc val) away
    exact ⟨move, align own ((congrArg U.region user).trans ((inv i).2.1.trans reg.symm))
      canonical rest⟩
  | user a =>
    obtain ⟨raw,heap⟩ := effect
    have pc : localPC t i = localPC s i := congrArg Local.pc raw
    have tr : turns t = turns s := funext fun k => congrFun heap (.turn k)
    have reg := (U.silent user).trans (inv i).2.1
    exact ⟨by rw [tr,pc]; exact .idle _, align (by simpa [flags,heap,pc] using (inv i).1)
      (by rwa [pc]) (by rw [pc]; exact raw.trans (inv i).2.2) (fun j _ => congrFun heap (.flag j))⟩
  | port d b =>
    obtain ⟨pc,heap⟩ := effect
    have lift {p q} (hp : localPC s i = p) (post : t.1.proc i = PC.encode q)
        (mv : Move i (turns s) (flags s) p q (turns s))
        (flag : q.flag = p.flag) (dst : regionAt U t i = q.region) :
        Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
      have hq : localPC t i = q := (congrArg Local.pc post).trans q.decode_encode
      have tr : turns t = turns s := funext fun k => congrFun heap (.turn k)
      exact ⟨hp ▸ hq ▸ tr ▸ mv, align (by simpa [flags,heap,hq,flag,← hp] using (inv i).1)
        (hq ▸ dst) (hq ▸ post) (fun j _ => congrFun heap (.flag j))⟩
    cases d with
    | input =>
      obtain ⟨src,dst⟩ := U.sends user
      have h := (inv i).2.1.symm.trans src
      change Request at b
      cases b with
      | tryEntry =>
        have hp : localPC s i = .rem := by
          cases he : localPC s i <;> simp_all [PC.region, Request.source]
        have raw := (inv i).2.2.trans (congrArg PC.encode hp)
        exact lift hp (by rw [raw] at pc; exact pc) .request rfl dst
      | release =>
        have hp : localPC s i = .critical := by
          cases he : localPC s i <;> simp_all [PC.region, Request.source]
        have raw := (inv i).2.2.trans (congrArg PC.encode hp)
        exact lift hp (by rw [raw] at pc; exact pc) .release rfl dst
    | output =>
      have dst := U.receives user
      change Reply at b
      cases b with
      | grant =>
        obtain ⟨src,post⟩ := pc
        change (s.1.proc i : Local m).instruction = .leaveTry at src
        have hp : localPC s i = .leaveTry := by unfold localPC Local.pc; rw [src]
        rw [(inv i).2.2.trans (congrArg PC.encode hp)] at post
        exact lift (q := .critical) hp post .grant rfl dst
      | done =>
        obtain ⟨src,post⟩ := pc
        change (s.1.proc i : Local m).instruction = .leaveExit at src
        have hp : localPC s i = .leaveExit := by unfold localPC Local.pc; rw [src]
        rw [(inv i).2.2.trans (congrArg PC.encode hp)] at post
        exact lift (q := .rem) hp post .done rfl dst

end DistributedAlgorithms.MutualExclusion.PetersonNP
