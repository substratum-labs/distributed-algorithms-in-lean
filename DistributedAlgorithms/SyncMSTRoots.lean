import DistributedAlgorithms.SyncMSTJoin

namespace DistributedAlgorithms.SyncMSTRoots

open DistributedAlgorithms.SyncMSTMinimum
open DistributedAlgorithms.SyncMSTJoin

/-!
# Synchronous MST fragment roots

The edges selected by the fragment roots determine the next root of each joined
component. A node can check whether it is that root once it has received the two
selection reports. Vertex indices represent the UID order.

In a connected graph `G` with a valid old forest having at least two distinct
labels and injective weights on `G.edgeSet`:
1. Each connected component of `joinedGraph (parentGraph hF) G D F w` contains
   a unique undirected edge mutually selected by both endpoint fragments.
2. The strictly higher endpoint of that mutually selected edge uniquely seeds the
   component, characterized both propositionally (`IsSeed`) and by an executable
   Boolean (`isSeedReport`), with `isSeedBool` supplying the actual reports from
   the phase model.
-/

variable {W : Type} [LinearOrder W]

/-! ## Mutual Selection and Seed Predicates -/

/-- Oriented mutual selection: `x`'s fragment selects an edge from `x` to `y`
and `y`'s fragment selects the reversed edge from `y` to `x`. -/
def Mutual {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (x y : Fin n) : Prop :=
  ∃ c₁ c₂ : Candidate n W,
    selected G D F w (F.label x) = some c₁ ∧
    selected G D F w (F.label y) = some c₂ ∧
    c₁.src = x ∧ c₁.dst = y ∧
    c₂.src = y ∧ c₂.dst = x

/-- Undirected mutual selection on `Sym2 (Fin n)`. -/
def MutualEdge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (e : Sym2 (Fin n)) : Prop :=
  ∃ x y : Fin n, e = s(x, y) ∧ Mutual G D F w x y

/-- Membership of a mutually selected undirected edge in `v`'s joined component. -/
def ComponentMutualEdge {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v : Fin n) (e : Sym2 (Fin n)) : Prop :=
  ∃ x y : Fin n, e = s(x, y) ∧
    (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧
    Mutual G D F w x y

/-- Vertex `x` seeds a reroot when it is the strictly higher endpoint of a
mutually selected edge. -/
def IsSeed {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (x : Fin n) : Prop :=
  ∃ y : Fin n, y < x ∧ Mutual G D F w x y

/-- Executable local seed check for vertex `x` given its own fragment's optional
selected report and the peer fragment's optional selected report. -/
def isSeedReport {n : Nat} (x : Fin n)
    (ownReport peerReport : Option (Candidate n W)) : Bool :=
  match ownReport, peerReport with
  | some c₁, some c₂ =>
    decide (c₁.src = x ∧ c₂.src = c₁.dst ∧ c₂.dst = x ∧ c₁.dst < x)
  | _, _ => false

/-- Seed decision with the local check supplied the actual phase reports.
This uses the phase snapshot to look up reports; `isSeedReport` consumes delivered reports. -/
def isSeedBool {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (x : Fin n) : Bool :=
  match selected G D F w (F.label x) with
  | none => false
  | some c₁ => isSeedReport x (some c₁) (selected G D F w (F.label c₁.dst))

theorem Mutual.symm {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W} {x y : Fin n}
    (h : Mutual G D F w x y) : Mutual G D F w y x := by
  rcases h with ⟨c₁, c₂, hc₁, hc₂, hsrc₁, hdst₁, hsrc₂, hdst₂⟩
  exact ⟨c₂, c₁, hc₂, hc₁, hsrc₂, hdst₂, hsrc₁, hdst₁⟩

theorem Mutual.ne {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W} {x y : Fin n}
    (hF : ValidForest G D F) (h : Mutual G D F w x y) : x ≠ y := by
  rcases h with ⟨c₁, _, hc₁, _, hsrc₁, hdst₁, _, _⟩
  have hadj := (selected_sound hF w (label_idem hF x) hc₁).2.2.1
  rw [hsrc₁, hdst₁] at hadj
  exact G.ne_of_adj hadj

theorem Mutual.adj_selectedGraph {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W} {x y : Fin n}
    (hF : ValidForest G D F) (h : Mutual G D F w x y) :
    (selectedGraph G D F w).Adj x y := by
  rcases h with ⟨c₁, _, hc₁, _, hsrc₁, hdst₁, _, _⟩
  exact (selectedGraph_adj hF w).mpr
    ⟨F.label x, c₁, label_idem hF x, hc₁, by rw [hsrc₁, hdst₁]⟩

theorem Mutual.reachable_joined {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W} {x y : Fin n}
    (hF : ValidForest G D F) (h : Mutual G D F w x y) :
    (joinedGraph (parentGraph hF) G D F w).Reachable x y :=
  SimpleGraph.Adj.reachable (Or.inr (h.adj_selectedGraph hF))

theorem mutualEdge_mk_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W} {x y : Fin n} :
    MutualEdge G D F w s(x, y) ↔ Mutual G D F w x y := by
  constructor
  · rintro ⟨a, b, heq, hmut⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmut
    · exact hmut.symm
  · intro hmut
    exact ⟨x, y, rfl, hmut⟩

theorem componentMutualEdge_mk_iff {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {v x y : Fin n} :
    ComponentMutualEdge hF w v s(x, y) ↔
      (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧ Mutual G D F w x y := by
  constructor
  · rintro ⟨a, b, heq, hreach, hmut⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hreach, hmut⟩
    · exact ⟨hreach.trans (hmut.reachable_joined hF), hmut.symm⟩
  · rintro ⟨hreach, hmut⟩
    exact ⟨x, y, rfl, hreach, hmut⟩

omit [LinearOrder W] in
theorem isSeedReport_eq_true_iff {n : Nat} {x : Fin n}
    {ownReport peerReport : Option (Candidate n W)} :
    isSeedReport x ownReport peerReport = true ↔
      ∃ c₁ c₂ : Candidate n W,
        ownReport = some c₁ ∧ peerReport = some c₂ ∧
        c₁.src = x ∧ c₂.src = c₁.dst ∧ c₂.dst = x ∧ c₁.dst < x := by
  cases ownReport with
  | none => simp [isSeedReport]
  | some c₁ =>
    cases peerReport with
    | none => simp [isSeedReport]
    | some c₂ => simp [isSeedReport]

theorem isSeedBool_eq_true_iff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (x : Fin n) :
    isSeedBool G D F w x = true ↔ IsSeed G D F w x := by
  unfold isSeedBool IsSeed Mutual
  cases hown : selected G D F w (F.label x) with
  | none => simp
  | some c₁ =>
    rw [isSeedReport_eq_true_iff]
    constructor
    · rintro ⟨c₁', c₂, h1, h2, hsrc₁, hsrc₂, hdst₂, hlt⟩
      rcases Option.some.inj h1 with rfl
      exact ⟨c₁.dst, hlt, c₁, c₂, rfl, h2, hsrc₁, rfl, hsrc₂, hdst₂⟩
    · rintro ⟨y, hlt, c₁', c₂, h1, h2, hsrc₁, hdst₁, hsrc₂, hdst₂⟩
      rcases Option.some.inj h1 with rfl
      subst hdst₁
      exact ⟨c₁, c₂, rfl, h2, hsrc₁, hsrc₂, hdst₂, hlt⟩

/-! ## Finite Successor Orbit Helper -/

private def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

private theorem iter_add {α : Type} (f : α → α) (j k : Nat) (x : α) :
    iter f (j + k) x = iter f k (iter f j x) := by
  induction j generalizing x with
  | zero => simp [iter]
  | succ j ih =>
    have h : j + 1 + k = (j + k) + 1 := by omega
    rw [h]
    exact ih (f x)

private theorem iter_terminal_edge {α : Type} {n : Nat}
    (nxt : Fin n → Fin n) (edge : Fin n → α)
    (hfix : ∀ v : Fin n, edge (nxt v) = edge v → edge (nxt (nxt v)) = edge v) :
    ∀ (k : Nat) (v : Fin n), edge (nxt v) = edge v →
      edge (iter nxt k v) = edge v ∧ edge (nxt (iter nxt k v)) = edge v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    exact ⟨rfl, hv⟩
  | succ k ih =>
    intro v hv
    have hnxt : edge (nxt (nxt v)) = edge (nxt v) := (hfix v hv).trans hv.symm
    obtain ⟨h1, h2⟩ := ih (nxt v) hnxt
    exact ⟨h1.trans hv, h2.trans hv⟩

private theorem iter_reach_terminal {α : Type} {n : Nat}
    (nxt : Fin n → Fin n) (edge : Fin n → α) (wt : α → W)
    (hstep : ∀ v : Fin n, wt (edge (nxt v)) ≤ wt (edge v))
    (heq_edge : ∀ v : Fin n, wt (edge (nxt v)) = wt (edge v) → edge (nxt v) = edge v)
    (v : Fin n) :
    ∃ k : Nat, edge (nxt (iter nxt k v)) = edge (iter nxt k v) := by
  let lighter (a b : Fin n) : Prop := wt (edge a) < wt (edge b)
  letI : IsTrans (Fin n) lighter := ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩
  letI : Std.Irrefl lighter := ⟨fun _ => lt_irrefl _⟩
  induction v using (Finite.wellFounded_of_trans_of_irrefl lighter).induction with
  | h v ih =>
    rcases lt_or_eq_of_le (hstep v) with hlt | heq
    · obtain ⟨k, hk⟩ := ih (nxt v) hlt
      exact ⟨k + 1, hk⟩
    · exact ⟨0, heq_edge v heq⟩

private def ReachesEdge {α : Type} {n : Nat}
    (nxt : Fin n → Fin n) (edge : Fin n → α) (v : Fin n) (e : α) : Prop :=
  ∃ k : Nat, edge (iter nxt k v) = e ∧ edge (nxt (iter nxt k v)) = e

private theorem reachesEdge_exists {α : Type} {n : Nat}
    (nxt : Fin n → Fin n) (edge : Fin n → α) (wt : α → W)
    (hstep : ∀ v : Fin n, wt (edge (nxt v)) ≤ wt (edge v))
    (heq_edge : ∀ v : Fin n, wt (edge (nxt v)) = wt (edge v) → edge (nxt v) = edge v)
    (v : Fin n) :
    ∃ e : α, ReachesEdge nxt edge v e := by
  obtain ⟨k, hk⟩ := iter_reach_terminal nxt edge wt hstep heq_edge v
  exact ⟨edge (iter nxt k v), k, rfl, hk⟩

private theorem reachesEdge_unique {α : Type} {n : Nat}
    (nxt : Fin n → Fin n) (edge : Fin n → α)
    (hfix : ∀ v : Fin n, edge (nxt v) = edge v → edge (nxt (nxt v)) = edge v)
    {v : Fin n} {e₁ e₂ : α}
    (h₁ : ReachesEdge nxt edge v e₁) (h₂ : ReachesEdge nxt edge v e₂) :
    e₁ = e₂ := by
  rcases h₁ with ⟨j, hj₁, hj₂⟩
  rcases h₂ with ⟨k, hk₁, hk₂⟩
  rcases le_total j k with hjk | hkj
  · have hadd : j + (k - j) = k := Nat.add_sub_of_le hjk
    have hterm : edge (nxt (iter nxt j v)) = edge (iter nxt j v) := hj₂.trans hj₁.symm
    have heq := (iter_terminal_edge nxt edge hfix (k - j) (iter nxt j v) hterm).1
    rw [← iter_add, hadd, hk₁, hj₁] at heq
    exact heq.symm
  · have hadd : k + (j - k) = j := Nat.add_sub_of_le hkj
    have hterm : edge (nxt (iter nxt k v)) = edge (iter nxt k v) := hk₂.trans hk₁.symm
    have heq := (iter_terminal_edge nxt edge hfix (j - k) (iter nxt k v) hterm).1
    rw [← iter_add, hadd, hj₁, hk₁] at heq
    exact heq

private theorem reachesEdge_nxt_iff {α : Type} {n : Nat}
    (nxt : Fin n → Fin n) (edge : Fin n → α) (wt : α → W)
    (hstep : ∀ v : Fin n, wt (edge (nxt v)) ≤ wt (edge v))
    (heq_edge : ∀ v : Fin n, wt (edge (nxt v)) = wt (edge v) → edge (nxt v) = edge v)
    (hfix : ∀ v : Fin n, edge (nxt v) = edge v → edge (nxt (nxt v)) = edge v)
    (v : Fin n) (e : α) :
    ReachesEdge nxt edge v e ↔ ReachesEdge nxt edge (nxt v) e := by
  constructor
  · intro hv
    obtain ⟨e', k, hk₁, hk₂⟩ := reachesEdge_exists nxt edge wt hstep heq_edge (nxt v)
    have hv' : ReachesEdge nxt edge v e' := ⟨k + 1, hk₁, hk₂⟩
    have heq : e = e' := reachesEdge_unique nxt edge hfix hv hv'
    rw [heq]
    exact ⟨k, hk₁, hk₂⟩
  · rintro ⟨k, hk₁, hk₂⟩
    exact ⟨k + 1, hk₁, hk₂⟩

/-! ## Fragment Selection Orbit and Component Invariance -/

private theorem option_eq_some_get {α : Type} {o : Option α} (h : o.isSome = true) :
    o = some (o.get h) := by
  cases o with
  | none => cases h
  | some _ => rfl

private def fragCand {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (v : Fin n) : Candidate n W :=
  (selected G D F w (F.label v)).get <| by
    obtain ⟨c, hc, _⟩ :=
      proper_fragment_has_selected_edge hF w connected
        (exists_ne_label_of_not_single_fragment hnotSingle v)
    simp [hc]

private def fragNext {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (v : Fin n) : Fin n :=
  (fragCand hF w connected hnotSingle v).dst

private def fragEdge {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (v : Fin n) : Sym2 (Fin n) :=
  let c := fragCand hF w connected hnotSingle v
  s(c.src, c.dst)

private theorem selected_eq_some_fragCand {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (v : Fin n) :
    selected G D F w (F.label v) = some (fragCand hF w connected hnotSingle v) := by
  unfold fragCand
  exact option_eq_some_get _

private theorem fragCand_eq_of_selected {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    {v : Fin n} {c : Candidate n W} (hc : selected G D F w (F.label v) = some c) :
    fragCand hF w connected hnotSingle v = c := by
  have h := selected_eq_some_fragCand hF w connected hnotSingle v
  rw [hc] at h
  exact Option.some.inj h.symm

private theorem fragCand_eq_of_label_eq {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    {u v : Fin n} (hlbl : F.label u = F.label v) :
    fragCand hF w connected hnotSingle u = fragCand hF w connected hnotSingle v := by
  apply fragCand_eq_of_selected
  rw [hlbl]
  exact selected_eq_some_fragCand hF w connected hnotSingle v

private theorem fragCand_sound {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (v : Fin n) :
    let c := fragCand hF w connected hnotSingle v
    F.label c.src = F.label v ∧
    F.label c.dst ≠ F.label v ∧
    G.Adj c.src c.dst ∧
    c.weight = w s(c.src, c.dst) ∧
    ∀ x y, F.label x = F.label v → F.label y ≠ F.label v → G.Adj x y →
      w s(c.src, c.dst) ≤ w s(x, y) :=
  selected_sound hF w (label_idem hF v)
    (selected_eq_some_fragCand hF w connected hnotSingle v)

private theorem fragEdge_weight_le {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (v : Fin n) :
    w (fragEdge hF w connected hnotSingle (fragNext hF w connected hnotSingle v)) ≤
      w (fragEdge hF w connected hnotSingle v) := by
  obtain ⟨hsrc, hdst, hadj, _, _⟩ := fragCand_sound hF w connected hnotSingle v
  obtain ⟨_, _, _, _, hmin⟩ :=
    fragCand_sound hF w connected hnotSingle (fragNext hF w connected hnotSingle v)
  have hne : F.label (fragCand hF w connected hnotSingle v).src ≠
      F.label (fragNext hF w connected hnotSingle v) := by
    rw [hsrc]
    exact Ne.symm hdst
  have hle := hmin (fragNext hF w connected hnotSingle v)
    (fragCand hF w connected hnotSingle v).src rfl hne (G.adj_symm hadj)
  have hswap :
      s(fragNext hF w connected hnotSingle v, (fragCand hF w connected hnotSingle v).src) =
      s((fragCand hF w connected hnotSingle v).src, fragNext hF w connected hnotSingle v) :=
    Sym2.eq_swap
  exact hle.trans_eq (congrArg w hswap)

private theorem fragEdge_eq_weight_reversed {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet) {v : Fin n}
    (hw : w (fragEdge hF w connected hnotSingle (fragNext hF w connected hnotSingle v)) =
      w (fragEdge hF w connected hnotSingle v)) :
    let c₁ := fragCand hF w connected hnotSingle v
    let c₂ := fragCand hF w connected hnotSingle c₁.dst
    c₂.src = c₁.dst ∧ c₂.dst = c₁.src ∧
    Mutual G D F w c₁.src c₁.dst ∧
    fragEdge hF w connected hnotSingle (fragNext hF w connected hnotSingle v) =
      fragEdge hF w connected hnotSingle v := by
  dsimp only [fragEdge, fragNext] at hw ⊢
  obtain ⟨hsrc₁, hdst₁, hadj₁, _, _⟩ := fragCand_sound hF w connected hnotSingle v
  obtain ⟨hsrc₂, _, hadj₂, _, _⟩ :=
    fragCand_sound hF w connected hnotSingle (fragCand hF w connected hnotSingle v).dst
  have hmem₁ :
      s((fragCand hF w connected hnotSingle v).src,
        (fragCand hF w connected hnotSingle v).dst) ∈ G.edgeSet :=
    hadj₁
  have hmem₂ :
      s((fragCand hF w connected hnotSingle (fragCand hF w connected hnotSingle v).dst).src,
        (fragCand hF w connected hnotSingle (fragCand hF w connected hnotSingle v).dst).dst) ∈
      G.edgeSet :=
    hadj₂
  have hsym := distinct hmem₂ hmem₁ hw
  rcases Sym2.eq_iff.mp hsym with ⟨hsrcEq, _⟩ | ⟨hsrcEq, hdstEq⟩
  · exfalso
    apply hdst₁
    rw [← hsrc₂, hsrcEq, hsrc₁]
  · refine ⟨hsrcEq, hdstEq, ?_, hsym⟩
    refine ⟨fragCand hF w connected hnotSingle v,
      fragCand hF w connected hnotSingle (fragCand hF w connected hnotSingle v).dst,
      ?_, ?_, rfl, rfl, hsrcEq, hdstEq⟩
    · rw [hsrc₁]
      exact selected_eq_some_fragCand hF w connected hnotSingle v
    · exact selected_eq_some_fragCand hF w connected hnotSingle
        (fragCand hF w connected hnotSingle v).dst

private theorem fragEdge_fix {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet) (v : Fin n)
    (he : fragEdge hF w connected hnotSingle (fragNext hF w connected hnotSingle v) =
      fragEdge hF w connected hnotSingle v) :
    fragEdge hF w connected hnotSingle
      (fragNext hF w connected hnotSingle (fragNext hF w connected hnotSingle v)) =
      fragEdge hF w connected hnotSingle v := by
  obtain ⟨_, hdstEq, _, _⟩ :=
    fragEdge_eq_weight_reversed hF w connected hnotSingle distinct (congrArg w he)
  obtain ⟨hsrc₁, _, _, _, _⟩ := fragCand_sound hF w connected hnotSingle v
  have hnxt2 :
      fragNext hF w connected hnotSingle (fragNext hF w connected hnotSingle v) =
        (fragCand hF w connected hnotSingle v).src := hdstEq
  have hcand :
      fragCand hF w connected hnotSingle
        (fragNext hF w connected hnotSingle (fragNext hF w connected hnotSingle v)) =
      fragCand hF w connected hnotSingle v := by
    rw [hnxt2]
    exact fragCand_eq_of_label_eq hF w connected hnotSingle hsrc₁
  unfold fragEdge
  rw [hcand]

private theorem joinClosure_fragNext {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (v : Fin n) :
    JoinClosure G D F w v (fragNext hF w connected hnotSingle v) := by
  have hsrc : F.label (fragCand hF w connected hnotSingle v).src = F.label v :=
    (fragCand_sound hF w connected hnotSingle v).1
  have hadj : (selectedGraph G D F w).Adj
      (fragCand hF w connected hnotSingle v).src
      (fragCand hF w connected hnotSingle v).dst :=
    (selectedGraph_adj hF w).mpr
      ⟨F.label v, fragCand hF w connected hnotSingle v, label_idem hF v,
        selected_eq_some_fragCand hF w connected hnotSingle v, rfl⟩
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Or.inl hsrc.symm))
    (Relation.ReflTransGen.single (Or.inr hadj))

private theorem joinClosure_iter {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y) :
    ∀ (k : Nat) (v : Fin n),
      JoinClosure G D F w v (iter (fragNext hF w connected hnotSingle) k v) := by
  intro k
  induction k with
  | zero =>
    intro v
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro v
    exact Relation.ReflTransGen.trans
      (joinClosure_fragNext hF w connected hnotSingle v)
      (ih (fragNext hF w connected hnotSingle v))

private theorem reachesEdge_of_mutual {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    {x y : Fin n} (hmut : Mutual G D F w x y) :
    ReachesEdge (fragNext hF w connected hnotSingle)
      (fragEdge hF w connected hnotSingle) x s(x, y) := by
  rcases hmut with ⟨c₁, c₂, hc₁, hc₂, hsrc₁, hdst₁, hsrc₂, hdst₂⟩
  have hfx := fragCand_eq_of_selected hF w connected hnotSingle hc₁
  have hfy := fragCand_eq_of_selected hF w connected hnotSingle hc₂
  have hedgex : fragEdge hF w connected hnotSingle x = s(x, y) := by
    unfold fragEdge
    rw [hfx]
    change s(c₁.src, c₁.dst) = s(x, y)
    rw [hsrc₁, hdst₁]
  have hnxtx : fragNext hF w connected hnotSingle x = y := by
    unfold fragNext
    rw [hfx, hdst₁]
  have hedgey : fragEdge hF w connected hnotSingle y = s(x, y) := by
    unfold fragEdge
    rw [hfy]
    change s(c₂.src, c₂.dst) = s(x, y)
    rw [hsrc₂, hdst₂]
    exact Sym2.eq_swap
  exact ⟨0, hedgex, by dsimp only [iter]; rw [hnxtx]; exact hedgey⟩

private theorem reachesEdge_iff_of_joinStep {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet) {u v : Fin n}
    (hstep : JoinStep G D F w u v) (e : Sym2 (Fin n)) :
    ReachesEdge (fragNext hF w connected hnotSingle) (fragEdge hF w connected hnotSingle) u e ↔
    ReachesEdge (fragNext hF w connected hnotSingle) (fragEdge hF w connected hnotSingle) v e := by
  have hwt := fragEdge_weight_le hF w connected hnotSingle
  have heq (z : Fin n)
      (hw : w (fragEdge hF w connected hnotSingle (fragNext hF w connected hnotSingle z)) =
        w (fragEdge hF w connected hnotSingle z)) :=
    (fragEdge_eq_weight_reversed hF w connected hnotSingle distinct (v := z) hw).2.2.2
  have hfix := fragEdge_fix hF w connected hnotSingle distinct
  rcases hstep with hlbl | hadj
  · have hnxt :
        fragNext hF w connected hnotSingle u = fragNext hF w connected hnotSingle v := by
      unfold fragNext
      rw [fragCand_eq_of_label_eq hF w connected hnotSingle hlbl]
    rw [reachesEdge_nxt_iff _ _ w hwt heq hfix u e,
        reachesEdge_nxt_iff _ _ w hwt heq hfix v e, hnxt]
  · rcases (selectedGraph_adj hF w).mp hadj with ⟨r, c, hr, hc, hsym⟩
    have hsrc : F.label c.src = r := (selected_sound hF w hr hc).1
    have hcSrc : fragCand hF w connected hnotSingle c.src = c := by
      apply fragCand_eq_of_selected
      rw [hsrc]
      exact hc
    rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hnxt : fragNext hF w connected hnotSingle u = v := by
        unfold fragNext
        rw [hu, hcSrc, hv]
      rw [← hnxt]
      exact reachesEdge_nxt_iff _ _ w hwt heq hfix u e
    · have hnxt : fragNext hF w connected hnotSingle v = u := by
        unfold fragNext
        rw [hv, hcSrc, hu]
      rw [← hnxt]
      exact (reachesEdge_nxt_iff _ _ w hwt heq hfix v e).symm

private theorem reachesEdge_iff_of_joinClosure {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet) {u v : Fin n}
    (h : JoinClosure G D F w u v) (e : Sym2 (Fin n)) :
    ReachesEdge (fragNext hF w connected hnotSingle) (fragEdge hF w connected hnotSingle) u e ↔
    ReachesEdge (fragNext hF w connected hnotSingle) (fragEdge hF w connected hnotSingle) v e := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
    exact ih.trans (reachesEdge_iff_of_joinStep hF w connected hnotSingle distinct hstep e)

private theorem reachesEdge_iff_of_reachable {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet) {u v : Fin n}
    (h : (joinedGraph (parentGraph hF) G D F w).Reachable u v) (e : Sym2 (Fin n)) :
    ReachesEdge (fragNext hF w connected hnotSingle) (fragEdge hF w connected hnotSingle) u e ↔
    ReachesEdge (fragNext hF w connected hnotSingle) (fragEdge hF w connected hnotSingle) v e :=
  reachesEdge_iff_of_joinClosure hF w connected hnotSingle distinct
    ((parentGraph_joined_reachable_iff hF w).mp h) e

/-! ## Unique Mutual Edge and Unique Component Seed -/

/-- Every connected component of `joinedGraph (parentGraph hF) G D F w` has a unique
undirected edge mutually selected by both of its endpoint fragments. -/
theorem existsUnique_mutualEdge {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! e : Sym2 (Fin n), ComponentMutualEdge hF w v e := by
  have hwt := fragEdge_weight_le hF w connected hnotSingle
  have heq (z : Fin n)
      (hw : w (fragEdge hF w connected hnotSingle (fragNext hF w connected hnotSingle z)) =
        w (fragEdge hF w connected hnotSingle z)) :=
    (fragEdge_eq_weight_reversed hF w connected hnotSingle distinct (v := z) hw).2.2.2
  have hfix := fragEdge_fix hF w connected hnotSingle distinct
  obtain ⟨k, hk⟩ :=
    iter_reach_terminal (fragNext hF w connected hnotSingle)
      (fragEdge hF w connected hnotSingle) w hwt heq v
  let u := iter (fragNext hF w connected hnotSingle) k v
  have hreachV : ReachesEdge (fragNext hF w connected hnotSingle)
      (fragEdge hF w connected hnotSingle) v (fragEdge hF w connected hnotSingle u) :=
    ⟨k, rfl, hk⟩
  have hmut :
      Mutual G D F w (fragCand hF w connected hnotSingle u).src
        (fragCand hF w connected hnotSingle u).dst :=
    (fragEdge_eq_weight_reversed hF w connected hnotSingle distinct (v := u) (congrArg w hk)).2.2.1
  have hsrc : F.label (fragCand hF w connected hnotSingle u).src = F.label u :=
    (fragCand_sound hF w connected hnotSingle u).1
  have hjc : JoinClosure G D F w v (fragCand hF w connected hnotSingle u).src :=
    Relation.ReflTransGen.tail
      (joinClosure_iter hF w connected hnotSingle k v)
      (Or.inl hsrc.symm)
  have hreach : (joinedGraph (parentGraph hF) G D F w).Reachable v
      (fragCand hF w connected hnotSingle u).src :=
    (parentGraph_joined_reachable_iff hF w).mpr hjc
  refine ⟨fragEdge hF w connected hnotSingle u, ?_, ?_⟩
  · exact ⟨(fragCand hF w connected hnotSingle u).src,
      (fragCand hF w connected hnotSingle u).dst, rfl, hreach, hmut⟩
  · intro e he
    rcases he with ⟨x, y, heqE, hreachX, hmutXY⟩
    rw [heqE]
    have hrx := reachesEdge_of_mutual hF w connected hnotSingle hmutXY
    have hrv :=
      (reachesEdge_iff_of_reachable hF w connected hnotSingle distinct hreachX s(x, y)).mpr hrx
    exact reachesEdge_unique (fragNext hF w connected hnotSingle)
      (fragEdge hF w connected hnotSingle) hfix hrv hreachV

/-- Within `v`'s joined component, a vertex `x` is a seed iff it is the higher endpoint
`b` of the component's ordered mutually selected edge `(a, b)`. -/
theorem seed_iff {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    {v a b x : Fin n}
    (hmut : ComponentMutualEdge hF w v s(a, b))
    (hlt : a < b)
    (hreach : (joinedGraph (parentGraph hF) G D F w).Reachable v x) :
    IsSeed G D F w x ↔ x = b := by
  constructor
  · rintro ⟨y, hxy, hmutxy⟩
    have hcomp : ComponentMutualEdge hF w v s(x, y) := ⟨x, y, rfl, hreach, hmutxy⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_mutualEdge hF w connected hnotSingle distinct v
    have hsym : s(x, y) = s(a, b) := (huniq _ hcomp).trans (huniq _ hmut).symm
    rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, _⟩
    ·
      exfalso
      rw [hx, hy] at hxy
      exact lt_asymm hlt hxy
    · exact hx
  · intro hxb
    rw [hxb]
    exact ⟨a, hlt, ((componentMutualEdge_mk_iff hF w).mp hmut).2.symm⟩

/-- Every connected component of `joinedGraph (parentGraph hF) G D F w` has a unique
reroot seed. -/
theorem existsUnique_seed {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! x : Fin n,
      (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧
      IsSeed G D F w x := by
  obtain ⟨_, ⟨x, y, _, hreachx, hmutxy⟩, _⟩ :=
    existsUnique_mutualEdge hF w connected hnotSingle distinct v
  rcases lt_or_gt_of_ne (hmutxy.ne hF) with hlt | hgt
  · have hcomp : ComponentMutualEdge hF w v s(x, y) := ⟨x, y, rfl, hreachx, hmutxy⟩
    have hreachy := hreachx.trans (hmutxy.reachable_joined hF)
    refine ⟨y, ⟨hreachy, ⟨x, hlt, hmutxy.symm⟩⟩, ?_⟩
    intro z ⟨hreachz, hseedz⟩
    exact (seed_iff hF w connected hnotSingle distinct hcomp hlt hreachz).mp hseedz
  · have hreachy := hreachx.trans (hmutxy.reachable_joined hF)
    have hcomp : ComponentMutualEdge hF w v s(y, x) := ⟨y, x, rfl, hreachy, hmutxy.symm⟩
    refine ⟨x, ⟨hreachx, ⟨y, hgt, hmutxy⟩⟩, ?_⟩
    intro z ⟨hreachz, hseedz⟩
    exact (seed_iff hF w connected hnotSingle distinct hcomp hgt hreachz).mp hseedz

/-- Executable Boolean version of `existsUnique_seed`. -/
theorem existsUnique_seedBool {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! x : Fin n,
      (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧
      isSeedBool G D F w x = true := by
  obtain ⟨x, ⟨hreach, hseed⟩, huniq⟩ :=
    existsUnique_seed hF w connected hnotSingle distinct v
  refine ⟨x, ⟨hreach, (isSeedBool_eq_true_iff G D F w x).mpr hseed⟩, ?_⟩
  intro y ⟨hreachy, hbooly⟩
  exact huniq y ⟨hreachy, (isSeedBool_eq_true_iff G D F w y).mp hbooly⟩

end DistributedAlgorithms.SyncMSTRoots
