import DistributedAlgorithms.IOA.Hide
import DistributedAlgorithms.IOA.Composition

namespace DistributedAlgorithms.IOA

/-- Every finite product trace projects to finite component traces. -/
theorem finiteTrace_product_forward (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (w : List Act)
    (hw : FiniteTrace (product A B h) w) :
    FiniteTrace A (w.filter (external A)) ∧ FiniteTrace B (w.filter (external B)) := by
  obtain ⟨s,t,as,init,run,tr⟩ := hw
  constructor
  · refine ⟨s.1,t.1,as.filter (signature A),init.1,project_left A B h run,?_⟩
    rw [← tr]
    exact (trace_project_left A B h as).symm
  · refine ⟨s.2,t.2,as.filter (signature B),init.2,project_right A B h run,?_⟩
    rw [← tr]
    exact (trace_project_right A B h as).symm

/- Split a local witness just before its first observable event. -/
private theorem split_visible (A : Automaton S Act) {s t : S} {xs : List Act}
    (run : Execution A s xs t) (a : Act) (w : List Act) (eq : trace A xs = a :: w) :
    ∃ pre p q tail, Execution A s pre p ∧ (∀ b ∈ pre, A.role b = .internal) ∧
      A.step p a q ∧ Execution A q tail t ∧ trace A tail = w := by
  induction run with
  | nil => contradiction
  | @cons s u t b bs first later ih =>
    by_cases eb : external A b = true
    · change (b::bs).filter (external A) = a::w at eq
      simp only [List.filter_cons_of_pos eb, List.cons.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      exact ⟨[],s,u,bs,.nil _, by simp, first,later,eq⟩
    · have eq' : trace A bs = a :: w := by simpa [trace, List.filter_cons, eb] using eq
      obtain ⟨pre,p,q,tail,hpre,hi,hstep,htail,ht⟩ := ih eq'
      have ib : A.role b = .internal := by
        have present := A.step_labeled first
        cases hr : A.role b <;> simp_all [external]
      refine ⟨b::pre, p,q,tail,.cons first hpre,?_,hstep,htail,ht⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ib
      · exact hi c hc

/- A component with an absent external event simply waits. -/
private theorem prepare (A : Automaton S Act) {s t : S} {xs : List Act} (run : Execution A s xs t)
    (a : Act) (w : List Act) (visible : A.role a ≠ .internal)
    (eq : trace A xs = (a::w).filter (external A)) :
    ∃ pre p q rest, Execution A s pre p ∧ (∀ b ∈ pre, A.role b = .internal) ∧
      Participates A p a q ∧ Execution A q rest t ∧ trace A rest = w.filter (external A) := by
  by_cases present : external A a = true
  · obtain ⟨pre,p,q,rest,h₁,h₂,h₃,h₄,h₅⟩ := split_visible A run a _ (by simpa [present] using eq)
    have ha := A.step_labeled h₃
    exact ⟨pre,p,q,rest,h₁,h₂,by simpa [Participates,ha] using h₃,h₄,h₅⟩
  · have absent : A.role a = .absent := by cases hr : A.role a <;> simp_all [external]
    exact ⟨[],s,s,xs,.nil _,by simp,by simp [Participates,absent],run,
      by simpa [List.filter_cons,present] using eq⟩

private theorem exec_append (A : Automaton S Act) {s t u : S} {xs ys : List Act}
    (e : Execution A s xs t) (f : Execution A t ys u) : Execution A s (xs++ys) u := by
  induction e with
  | nil => exact f
  | cons st _ ih => exact .cons st (ih f)

private theorem filter_all_true {pred : α → Bool} {l : List α} (h : ∀ a ∈ l, pred a = true) :
    l.filter pred = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem filter_all_false {pred : α → Bool} {l : List α} (h : ∀ a ∈ l, pred a = false) :
    l.filter pred = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- Lift the two internal prefixes in sequence. Compatibility makes their actions private. -/
private theorem silent_prefixes (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s p : S} {t q : T} {xs ys : List Act} (lx : Execution A s xs p) (ly : Execution B t ys q)
    (ix : ∀ b ∈ xs, A.role b = .internal) (iy : ∀ b ∈ ys, B.role b = .internal) :
    Execution (product A B h) (s,t) (xs++ys) (p,q) ∧ trace (product A B h) (xs++ys) = [] := by
  have bx b (hb : b ∈ xs) := (h b).2.1 (ix b hb)
  have ay b (hb : b ∈ ys) := (h b).2.2 (iy b hb)
  constructor
  · apply (execution_product_iff _ _ h _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with ex | ey
      · exact .inl (by simp [signature, ix b ex])
      · exact .inr (by simp [signature, iy b ey])
    · have here := filter_all_true (pred := signature A) (l := xs)
          (fun b hb => by simp [signature, ix b hb])
      have absent := filter_all_false (pred := signature A) (l := ys)
          (fun b hb => by simp [signature, ay b hb])
      simpa only [List.filter_append, here, absent, List.append_nil] using lx
    · have absent := filter_all_false (pred := signature B) (l := xs)
          (fun b hb => by simp [signature, bx b hb])
      have here := filter_all_true (pred := signature B) (l := ys)
          (fun b hb => by simp [signature, iy b hb])
      simpa only [List.filter_append, absent, here, List.nil_append] using ly
  · apply filter_all_false
    intro b hb
    rcases List.mem_append.mp hb with ex | ey
    · simp [external, product, combinedRole, ix b ex, bx b ex]
    · simp [external, product, combinedRole, iy b ey, ay b ey]

private theorem paste_visible (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (w : List Act) (good : ∀ a ∈ w, external (product A B h) a = true)
    {s f : S} {t g : T} {xs ys : List Act}
    (lx : Execution A s xs f) (ly : Execution B t ys g)
    (tx : trace A xs = w.filter (external A)) (ty : trace B ys = w.filter (external B)) :
    ∃ endState sched, Execution (product A B h) (s,t) sched endState ∧ trace (product A B h) sched = w := by
  induction w generalizing s t xs ys with
  | nil => exact ⟨_,[],.nil _,rfl⟩
  | cons a w ih =>
    have ea := good a (by simp)
    have compat := h a
    have roles : A.role a ≠ .internal ∧ B.role a ≠ .internal ∧
        combinedRole (A.role a) (B.role a) ≠ .absent := by
      cases ha : A.role a <;> cases hb : B.role a <;> simp_all [external, product, combinedRole]
    obtain ⟨preA,pA,qA,tailA,runA,intA,actA,nextA,wordA⟩ := prepare A lx a w roles.1 tx
    obtain ⟨preB,pB,qB,tailB,runB,intB,actB,nextB,wordB⟩ := prepare B ly a w roles.2.1 ty
    obtain ⟨runPre,tracePre⟩ := silent_prefixes A B h runA runB intA intB
    obtain ⟨dest,tail,runTail,traceTail⟩ := ih (fun b hb => good b (by simp [hb])) nextA nextB wordA wordB
    have step : (product A B h).step (pA,pB) a (qA,qB) := ⟨roles.2.2,actA,actB⟩
    exact ⟨dest,(preA++preB)++(a::tail),exec_append _ runPre (.cons step runTail),by
      simp only [trace, List.filter_append, List.filter_cons_of_pos ea] at *
      rw [tracePre, traceTail]; rfl⟩

/-- A finite external word belongs to the product exactly when its projections belong to both components. -/
theorem finiteTrace_product_iff (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (w : List Act) (good : ∀ a ∈ w, external (product A B h) a = true) :
    FiniteTrace (product A B h) w ↔ FiniteTrace A (w.filter (external A)) ∧
      FiniteTrace B (w.filter (external B)) := by
  refine ⟨finiteTrace_product_forward A B h w,?_⟩
  rintro ⟨⟨s,f,xs,initA,lx,tx⟩,⟨t,g,ys,initB,ly,ty⟩⟩
  obtain ⟨dest,sched,run,tr⟩ := paste_visible A B h w good lx ly tx ty
  exact ⟨(s,t), dest, sched, ⟨initA,initB⟩, run, tr⟩

end DistributedAlgorithms.IOA
