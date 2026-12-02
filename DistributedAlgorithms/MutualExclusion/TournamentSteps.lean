import DistributedAlgorithms.MutualExclusion.TournamentMachine

/-! The projection of a cyclic user's actual steps. A move records only the
actor and the shared registers used by the safety induction. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA
variable {h : Nat} {U : Collection (signature h)}

abbrev Turns (h : Nat) := Node h → Fin 2
abbrev Flags (h : Nat) := Leaf h → Fin (h+1)

inductive Move (i : Leaf h) (o : Turns h) (f : Flags h) : PC h → PC h → Turns h → Prop where
  | idle p : Move i o f p p o
  | request : Move i o f .rem (next h 0) o
  | publish k : Move i o f (.round k .setFlag) (.round k .setTurn) o
  | claim k : Move i o f (.round k .setTurn) (.round k (.scan (opponents i k) ∅))
      (Function.update o (comp i k) (role i k))
  | read k R L j (fresh : j ∈ R) (opp : j ∈ opponents i k) :
      Move i o f (.round k (.scan R L)) (afterRead i k (R.erase j) (sample j k (f j) L)) o
  | retry k (mine : o (comp i k) = role i k) :
      Move i o f (.round k .testTurn) (.round k (.scan (opponents i k) ∅)) o
  | pass k (other : o (comp i k) ≠ role i k) :
      Move i o f (.round k .testTurn) (next h (k.val+1)) o
  | grant : Move i o f .grant .critical o
  | release : Move i o f .critical .reset o
  | reset : Move i o f .reset .done o
  | done : Move i o f .done .rem o

def Aligned (s : Config U) := ∀ i, flags s i = (localPC s i).flag ∧
  regionAt U s i = (localPC s i).region

private theorem read_fields (i : Leaf h) (k : Level h) R L :
    (afterRead i k R L).flag = k.succ ∧ (afterRead i k R L).region = .trying := by
  unfold afterRead
  split <;> try split
  all_goals first | exact ⟨rfl,rfl⟩ | exact ⟨Fin.ext (next_flag k.isLt),next_region _⟩

private theorem access_move {i : Leaf h} {x} (a : Access i x) {p q : PC h}
    {b c : (x : Register h) → x.Value} (flag : b (.flag i) = p.flag) (ready : a.ready p)
    (out : (q,c x) = a.result p (b x)) (frame : ∀ y, y ≠ x → c y = b y) :
    Move i (fun n => b (.turn n)) (fun j => b (.flag j)) p q (fun n => c (.turn n)) ∧
    c (.flag i) = q.flag ∧ q.region = p.region ∧ ∀ j, j ≠ i → c (.flag j) = b (.flag j) := by
  have pc := congrArg Prod.fst out
  have val := congrArg Prod.snd out
  have readOnly (same : c x = b x) : c = b := by
    funext y
    by_cases eq : y = x
    · subst y; exact same
    · exact frame y eq
  cases a with
  | setFlag k | reset =>
    subst p
    simp only [Access.result] at pc val
    subst q
    rw [funext fun n => frame (.turn n) (by simp)]
    exact ⟨by constructor,val,rfl,fun j ne => frame _ (by simpa using ne)⟩
  | setTurn k =>
    subst p
    change q = .round k (.scan (opponents i k) ∅) at pc
    subst q
    have changeTurn : (fun n => c (.turn n)) =
        Function.update (fun n => b (.turn n)) (comp i k) (role i k) := by
      funext n
      by_cases eq : n = comp i k
      · subst n; rw [Function.update_self]; exact val
      · rw [Function.update_of_ne eq]; exact frame _ (by simpa using eq)
    rw [changeTurn]
    exact ⟨.claim k,(frame _ (by simp)).trans flag,rfl,fun j _ => frame _ (by simp)⟩
  | readFlag k j peer =>
    obtain ⟨R,L,rfl,fresh,opp⟩ := ready
    have same := readOnly val
    subst c
    change q = afterRead i k (R.erase j) (sample j k (b (.flag j)) L) at pc
    subst q
    obtain ⟨ff,reg⟩ := read_fields i k (R.erase j) (sample j k (b (.flag j)) L)
    exact ⟨.read k R L j fresh opp, flag.trans ff.symm, reg,fun _ _ => rfl⟩
  | readTurn k =>
    subst p
    have same := readOnly val
    subst c
    by_cases mine : b (.turn (comp i k)) = role i k
    · simp [Access.result,mine] at pc
      subst q
      exact ⟨.retry k mine,flag,rfl,fun _ _ => rfl⟩
    · simp [Access.result,mine] at pc
      subst q
      exact ⟨.pass k mine,flag.trans (Fin.ext (next_flag k.isLt)).symm,next_region _,fun _ _ => rfl⟩

theorem simulate_step {s t : Config U} {i op} (inv : Aligned s)
    (st : (closed (machine h) U).step s ⟨i,op⟩ t) :
    Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
  obtain ⟨⟨effect,frame⟩,user,others⟩ := st
  have align (own : flags t i = (localPC t i).flag)
      (region : regionAt U t i = (localPC t i).region)
      (rest : ∀ j, j ≠ i → flags t j = flags s j) : Aligned t := by
    intro j
    by_cases eq : j = i
    · exact eq ▸ ⟨own,region⟩
    · rw [show localPC t j = localPC s j from frame j eq]
      exact ⟨(rest j eq).trans (inv j).1,(congrArg U.region (others j eq)).trans (inv j).2⟩
  cases op with
  | internal a => exact nomatch a
  | access x a =>
    obtain ⟨ready,out,away⟩ := effect
    obtain ⟨mv,own,reg,rest⟩ := access_move a (inv i).1 ready out away
    exact ⟨mv,align own ((congrArg U.region user).trans ((inv i).2.trans reg.symm)) rest⟩
  | user a =>
    obtain ⟨pc,heap⟩ := effect
    change localPC t i = localPC s i at pc
    have tr : turns t = turns s := funext fun n => congrFun heap (.turn n)
    exact ⟨by rw [pc,tr]; exact .idle _,align (by rw [pc]; exact (congrFun heap _).trans (inv i).1)
      (by rw [pc]; exact (U.silent user).trans (inv i).2) (fun j _ => congrFun heap _)⟩
  | port d b =>
    obtain ⟨pc,heap⟩ := effect
    have lift {p q} (src : localPC s i = p) (dst : localPC t i = q)
        (mv : Move i (turns s) (flags s) p q (turns s))
        (keep : q.flag = p.flag) (reg : regionAt U t i = q.region) :
        Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
      have tr : turns t = turns s := funext fun n => congrFun heap (.turn n)
      exact ⟨src ▸ dst ▸ tr ▸ mv,align (by rw [dst,keep,← src]; exact (congrFun heap _).trans (inv i).1)
        (dst ▸ reg) (fun j _ => congrFun heap _)⟩
    cases d with
    | input =>
      obtain ⟨src,dst⟩ := U.sends user
      have region := (inv i).2.symm.trans src
      change Request at b
      cases b with
      | tryEntry =>
        have p : localPC s i = .rem := by cases hp : localPC s i <;> simp_all [Request.source,PC.region]
        exact lift p pc .request (Fin.ext (next_flag (Nat.zero_le h))) (by rw [next_region]; exact dst)
      | release =>
        have p : localPC s i = .critical := by cases hp : localPC s i <;> simp_all [Request.source,PC.region]
        exact lift p pc .release rfl dst
    | output =>
      have dst := U.receives user
      change Reply at b
      cases b with
      | grant => exact lift pc.1 pc.2 .grant rfl dst
      | done => exact lift pc.1 pc.2 .done rfl dst

end DistributedAlgorithms.MutualExclusion.Tournament
