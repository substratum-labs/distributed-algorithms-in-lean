import DistributedAlgorithms.MutualExclusion.ExecutiveME.Entry

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

/-!
# ExecutiveME Buffer Service Barrier

Reusable buffer-service barrier lemmas on sweep-free intervals and suffixes,
forming one layer of the lockout-freedom proof (Theorem 10.43):

1. Exact buffer-count arithmetic under `NoSweep`:
   * a snapshot containing a `.buf` process cannot have `cell = .idle`;
   * with a unique owner having no active ordinary tag, no receiver, and zero
     physical cell buffer credit (in particular a `.supDrain` owner seeing
     `.count c` with `c.val = 0`), the owner's `buf` tally is strictly positive.
2. Drain persistence and grant exclusion:
   * a specified draining actor (`supWaitAckMain` or `supDrain`) stays draining
     across every `LocalStep` whose prestate has a `.buf` process and `NoSweep`;
   * finite-interval and suffix drain-persistence barriers;
   * a draining owner excludes `.emitCrit`, `.inCrit`, and `IsGrantStep`.
3. Exclusion of persistent `.buf` on a sweep-free suffix with infinitely many
   actual grants, via the drain barrier or `mainPotential` descent.
-/

/-! ### Core Predicates -/

/-- No process is currently executing an executive sweep (`execWork`, `execWaitStop`,
or `execOwnFree`). -/
def NoSweep {n : Nat} (s : LocalConfig n) : Prop :=
  ∀ j : Fin n,
    (s.proc j).pc ≠ .execWork ∧
    (s.proc j).pc ≠ .execWaitStop ∧
    (s.proc j).pc ≠ .execOwnFree

theorem Draining.isOwner {pc : PC} (h : Draining pc) : pc.isOwner = true := by
  rcases h with rfl | rfl <;> rfl

theorem Draining.ne_emitCrit {pc : PC} (h : Draining pc) : pc ≠ .emitCrit := by
  rcases h with rfl | rfl <;> intro h' <;> cases h'

theorem Draining.ne_inCrit {pc : PC} (h : Draining pc) : pc ≠ .inCrit := by
  rcases h with rfl | rfl <;> intro h' <;> cases h'

/-! ### Local Structural Helpers -/

private theorem sum_updateProc_eq {n : Nat} (w : ProcState → Nat)
    (f : Fin n → ProcState) (k : Fin n) (q : ProcState) :
    Finset.univ.sum (fun j => w (updateProc f k q j)) + w (f k) =
      Finset.univ.sum (fun j => w (f j)) + w q := by
  rw [← Finset.add_sum_erase Finset.univ (fun j => w (updateProc f k q j)) (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ (fun j => w (f j)) (Finset.mem_univ k)]
  have hrest :
      (Finset.univ.erase k).sum (fun j => w (updateProc f k q j)) =
        (Finset.univ.erase k).sum (fun j => w (f j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    simp [updateProc, hne, hne.symm]
  have hk : updateProc f k q k = q := by simp [updateProc]
  rw [hrest, hk]
  omega

private theorem localStep_cases {n : Nat} {s s' : LocalConfig n}
    (hstep : LocalStep s s') :
    (∃ (k : Fin n) (d : Direction) (b : (match d with | .input => Request | .output => Reply)) (q : ProcState),
        portStep (d := d) b (s.proc k) q ∧
        s' = ⟨updateProc s.proc k q, s.cell⟩) ∨
    (∃ (k : Fin n) (q : ProcState) (cell' : CellVal n),
        (q, cell') = rmwStep (s.proc k) s.cell ∧
        s' = ⟨updateProc s.proc k q, cell'⟩) := by
  cases hstep with
  | port k d b s q h => exact .inl ⟨k,d,b,q,h,rfl⟩
  | rmw k s q cell' h => exact .inr ⟨k,q,cell',h.2,rfl⟩

private theorem bufProcCount_pos_of_buf {n : Nat} {f : Fin n → ProcState} {i : Fin n}
    (hi : (f i).pc = .buf) : 0 < bufProcCount f :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (PC.inBuffer_eq_true_iff _).mpr (Or.inl hi)⟩⟩

private theorem bufBal_pos_of_globalBal {n : Nat} {s : LocalConfig n} {i : Fin n}
    (hbufBal : (globalBal s.proc s.cell).buf = 0) (hi : (s.proc i).pc = .buf) :
    0 < (∑ j : Fin n, (s.proc j).buf)
      + (∑ j : Fin n, (s.proc j).debt)
      + (∑ j : Fin n, procBufMsgCredit (s.proc j))
      + cellBufCredit s.cell := by
  have hpos := bufProcCount_pos_of_buf hi
  have heq := buf_card_eq_of_globalBal_zero hbufBal
  omega

/-! ### Section 1: Buffer Count Arithmetic under `NoSweep` -/

private theorem cell_ne_idle_of_pos {n : Nat} {s : LocalConfig n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hnoSweep : NoSweep s)
    (hpos :
      0 < (∑ j : Fin n, (s.proc j).buf)
        + (∑ j : Fin n, (s.proc j).debt)
        + (∑ j : Fin n, procBufMsgCredit (s.proc j))
        + cellBufCredit s.cell) :
    s.cell ≠ .idle := by
  intro hcell
  obtain ⟨hnoOwn, hnoRecv, hnoCar⟩ := Phase.of_cell_idle hp hcell
  have hbuf0 : (∑ j : Fin n, (s.proc j).buf) = 0 :=
    Finset.sum_eq_zero fun j _ =>
      proc_buf_zero_of_not_owner_not_recv (hshape j) (hnoOwn j) (hnoRecv j)
  have hdebt0 : (∑ j : Fin n, (s.proc j).debt) = 0 :=
    Finset.sum_eq_zero fun j _ =>
      let ⟨h1, h2, h3⟩ := hnoSweep j
      proc_debt_zero_of_no_sweep (hshape j) (fun h => h.elim h1 (fun h => h.elim h2 h3))
  have hmsg0 : (∑ j : Fin n, procBufMsgCredit (s.proc j)) = 0 :=
    Finset.sum_eq_zero fun j _ =>
      procBufMsgCredit_zero_of_carrierTag_none (hshape j) (hnoCar j)
  have hcell0 : cellBufCredit s.cell = 0 := by rw [hcell]; rfl
  omega

private theorem owner_buf_pos_of_pos {n : Nat} {s : LocalConfig n} {o : Fin n}
    (hown : UniqueOwner s o)
    (htag : ActiveTag s none)
    (hrecv : NoReceiver s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hnoSweep : NoSweep s)
    (hcellZero : cellBufCredit s.cell = 0)
    (hpos :
      0 < (∑ j : Fin n, (s.proc j).buf)
        + (∑ j : Fin n, (s.proc j).debt)
        + (∑ j : Fin n, procBufMsgCredit (s.proc j))
        + cellBufCredit s.cell) :
    0 < (s.proc o).buf := by
  have hbufSum : (∑ j : Fin n, (s.proc j).buf) = (s.proc o).buf := by
    rw [Finset.sum_eq_single o]
    · intro j _ hne
      exact proc_buf_zero_of_not_owner_not_recv (hshape j) (hown.2 j hne) (hrecv j)
    · intro hmem
      exact absurd (Finset.mem_univ o) hmem
  have hdebt0 : (∑ j : Fin n, (s.proc j).debt) = 0 :=
    Finset.sum_eq_zero fun j _ =>
      let ⟨h1, h2, h3⟩ := hnoSweep j
      proc_debt_zero_of_no_sweep (hshape j) (fun h => h.elim h1 (fun h => h.elim h2 h3))
  have hmsg0 : (∑ j : Fin n, procBufMsgCredit (s.proc j)) = 0 :=
    Finset.sum_eq_zero fun j _ =>
      procBufMsgCredit_zero_of_carrierTag_none (hshape j) (htag.2 j)
  omega

/-- A snapshot with a `.buf` process and `NoSweep` cannot have `cell = .idle`. -/
theorem cell_ne_idle_of_buf_noSweep {n : Nat} {s : LocalConfig n} {i : Fin n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hbufBal : (globalBal s.proc s.cell).buf = 0)
    (hnoSweep : NoSweep s)
    (hi : (s.proc i).pc = .buf) :
    s.cell ≠ .idle :=
  cell_ne_idle_of_pos hp hshape hnoSweep (bufBal_pos_of_globalBal hbufBal hi)

/-- Generic unique-owner buffer-tally positivity: with a `.buf` process, `NoSweep`,
a unique owner `o`, no active ordinary tag, no receiver, and zero physical cell buffer
credit (e.g. `cell = .count c` with `c.val = 0`), the entire buffer tally resides in
`(s.proc o).buf`, hence `0 < (s.proc o).buf`. -/
theorem owner_buf_pos_of_uniqueOwner_noTag {n : Nat} {s : LocalConfig n} {i o : Fin n}
    (hown : UniqueOwner s o)
    (htag : ActiveTag s none)
    (hrecv : NoReceiver s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hbufBal : (globalBal s.proc s.cell).buf = 0)
    (hnoSweep : NoSweep s)
    (hi : (s.proc i).pc = .buf)
    (hcellZero : cellBufCredit s.cell = 0) :
    0 < (s.proc o).buf :=
  owner_buf_pos_of_pos hown htag hrecv hshape hnoSweep hcellZero
    (bufBal_pos_of_globalBal hbufBal hi)

/-- With a `.buf` process, `NoSweep`, a `.supDrain` owner `o`, and `s.cell = .count c`
with `c.val = 0`, we have `0 < (s.proc o).buf`. -/
theorem supDrain_buf_pos_of_buf_countZero {n : Nat} {s : LocalConfig n} {i o : Fin n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hbufBal : (globalBal s.proc s.cell).buf = 0)
    (hnoSweep : NoSweep s)
    (hi : (s.proc i).pc = .buf)
    (ho : (s.proc o).pc = .supDrain)
    {c} (hcell : s.cell = .count c) (hc : c.val = 0) :
    0 < (s.proc o).buf := by
  obtain ⟨hown, htag, hrecv⟩ := hp.of_supDrain ho
  exact owner_buf_pos_of_uniqueOwner_noTag hown htag hrecv hshape hbufBal hnoSweep hi
    (by rw [hcell]; exact hc)

/-- Specialization of `supDrain_buf_pos_of_buf_countZero` to `s.cell = .count (finZero n)`. -/
theorem supDrain_buf_pos_of_buf_finZero {n : Nat} {s : LocalConfig n} {i o : Fin n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hbufBal : (globalBal s.proc s.cell).buf = 0)
    (hnoSweep : NoSweep s)
    (hi : (s.proc i).pc = .buf)
    (ho : (s.proc o).pc = .supDrain)
    (hcell : s.cell = .count (finZero n)) :
    0 < (s.proc o).buf :=
  supDrain_buf_pos_of_buf_countZero hp hshape hbufBal hnoSweep hi ho hcell rfl

/-! ### Section 2: Drain Persistence and Grant Exclusion -/

private theorem draining_portStep {d} {b} {p q : ProcState}
    (hdr : Draining p.pc) (hport : portStep (d := d) b p q) :
    Draining q.pc := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  rcases hdr with rfl | rfl <;>
    cases d <;> cases b <;>
    simp [portStep] at hport <;>
    subst hport <;>
    first | exact Or.inl rfl | exact Or.inr rfl

private theorem draining_localStep_of_pos {n : Nat} {s s' : LocalConfig n} {o : Fin n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hnoSweep : NoSweep s)
    (hpos :
      0 < (∑ j : Fin n, (s.proc j).buf)
        + (∑ j : Fin n, (s.proc j).debt)
        + (∑ j : Fin n, procBufMsgCredit (s.proc j))
        + cellBufCredit s.cell)
    (hdr : Draining (s.proc o).pc)
    (hstep : LocalStep s s') :
    Draining (s'.proc o).pc := by
  rcases localStep_cases hstep with
    ⟨k, d, b, q, hport, rfl⟩ | ⟨k, q, cell', hrmw, rfl⟩
  · by_cases hko : k = o
    · subst hko
      simpa [updateProc] using draining_portStep hdr hport
    · simpa [updateProc, Ne.symm hko] using hdr
  · by_cases hko : k = o
    · subst hko
      simp only [updateProc, ite_true]
      rcases hpk : s.proc k with ⟨pc, buf, main, debt, sleepers, held⟩
      rw [hpk] at hdr hrmw
      rcases hdr with rfl | rfl
      · cases hcell : s.cell with
        | idle =>
            rw [hcell] at hrmw
            dsimp only [rmwStep] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Or.inl rfl
        | count c =>
            rw [hcell] at hrmw
            dsimp only [rmwStep] at hrmw
            split at hrmw <;>
            · rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Or.inl rfl
        | msg m =>
            rw [hcell] at hrmw
            cases m <;>
            · dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              first | exact Or.inl rfl | exact Or.inr rfl
      · cases hcell : s.cell with
        | idle =>
            rw [hcell] at hrmw
            dsimp only [rmwStep] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Or.inr rfl
        | msg m =>
            rw [hcell] at hrmw
            cases m <;>
            · dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Or.inr rfl
        | count c =>
            rw [hcell] at hrmw
            dsimp only [rmwStep] at hrmw
            by_cases hc : c.val > 0
            · simp only [hc, ite_true] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Or.inr rfl
            · have hc0 : c.val = 0 := by omega
              obtain ⟨hown, htag, hrecv⟩ :=
                hp.of_supDrain (by simp [hpk] : (s.proc k).pc = .supDrain)
              have hbufPos : 0 < (s.proc k).buf :=
                owner_buf_pos_of_pos hown htag hrecv hshape hnoSweep
                  (by rw [hcell]; exact hc0) hpos
              simp only [hpk] at hbufPos
              simp only [hc, ite_false, hbufPos, ite_true] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Or.inl rfl
    · simpa [updateProc, Ne.symm hko] using hdr

/-- A specified draining actor stays draining across any `LocalStep` whose prestate has
a `.buf` process and satisfies `NoSweep`. -/
theorem draining_localStep_of_buf_noSweep {n : Nat} {s s' : LocalConfig n} {i o : Fin n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hbufBal : (globalBal s.proc s.cell).buf = 0)
    (hnoSweep : NoSweep s)
    (hi : (s.proc i).pc = .buf)
    (hdr : Draining (s.proc o).pc)
    (hstep : LocalStep s s') :
    Draining (s'.proc o).pc :=
  draining_localStep_of_pos hp hshape hnoSweep (bufBal_pos_of_globalBal hbufBal hi) hdr hstep

/-- Reachable-snapshot version of `draining_localStep_of_buf_noSweep`. -/
theorem draining_localStep_of_localSteps {n : Nat} (hn : 2 ≤ n)
    {s s' : LocalConfig n} {i o : Fin n}
    (hreach : LocalSteps (initLocalConfig n) s)
    (hnoSweep : NoSweep s)
    (hi : (s.proc i).pc = .buf)
    (hdr : Draining (s.proc o).pc)
    (hstep : LocalStep s s') :
    Draining (s'.proc o).pc := by
  have hp := phase_localSteps hreach
  have hshape := globalShape_localSteps hreach
  have hbal := congrArg Balance.buf (globalBal_localSteps hn hreach)
  exact draining_localStep_of_pos hp hshape hnoSweep (bufBal_pos_of_globalBal hbal hi) hdr hstep

/-- A draining owner excludes any process from being in `.emitCrit`. -/
theorem not_emitCrit_of_draining {n : Nat} {s : LocalConfig n} {o g : Fin n}
    (hp : Phase s) (hdr : Draining (s.proc o).pc) :
    (s.proc g).pc ≠ .emitCrit := by
  intro hg
  have hown := (hp.of_owner hdr.isOwner).1
  have heq : g = o := by
    by_contra hne
    have h := hown.2 g hne
    rw [hg] at h
    cases h
  subst heq
  exact hdr.ne_emitCrit hg

/-- A draining owner excludes any process from being in `.inCrit`. -/
theorem not_inCrit_of_draining {n : Nat} {s : LocalConfig n} {o g : Fin n}
    (hp : Phase s) (hdr : Draining (s.proc o).pc) :
    (s.proc g).pc ≠ .inCrit := by
  intro hg
  have hown := (hp.of_owner hdr.isOwner).1
  have heq : g = o := by
    by_contra hne
    have h := hown.2 g hne
    rw [hg] at h
    cases h
  subst heq
  exact hdr.ne_inCrit hg

/-- A draining owner excludes any actual `grant` step at that boundary. -/
theorem not_isGrantStep_of_draining {n : Nat} {s s' : LocalConfig n} {o : Fin n}
    (hp : Phase s) (hdr : Draining (s.proc o).pc) :
    ¬ IsGrantStep s s' := by
  rintro ⟨g, q, hgrant, _⟩
  dsimp only [portStep] at hgrant
  exact not_emitCrit_of_draining hp hdr hgrant.1

/-- Finite-interval drain barrier: while target `i` remains `.buf` and `NoSweep` holds on
every step prestate in `[k, stop)`, any draining actor `o` present at boundary `t ∈ [k, stop]`
remains draining at every later boundary `l` with `t ≤ l ≤ stop`. -/
theorem draining_persists_interval {n : Nat} (hn : 2 ≤ n)
    (seq : Nat → LocalConfig n) {k stop t : Nat} {i o : Fin n}
    (hreach : ∀ l, k ≤ l → l < stop → LocalSteps (initLocalConfig n) (seq l))
    (hstep : ∀ l, k ≤ l → l < stop →
      seq (l + 1) = seq l ∨ LocalStep (seq l) (seq (l + 1)))
    (hbuf : ∀ l, k ≤ l → l < stop → ((seq l).proc i).pc = .buf)
    (hnoSweep : ∀ l, k ≤ l → l < stop → NoSweep (seq l))
    (hkt : k ≤ t) (_htstop : t ≤ stop)
    (hdr : Draining ((seq t).proc o).pc) :
    ∀ l, t ≤ l → l ≤ stop → Draining ((seq l).proc o).pc := by
  intro l htl
  induction htl with
  | refl =>
      intro _
      exact hdr
  | @step m hm ih =>
      intro hms
      have hmlt : m < stop := Nat.lt_of_succ_le hms
      have hkm : k ≤ m := Nat.le_trans hkt hm
      have hdrm : Draining ((seq m).proc o).pc := ih (Nat.le_of_lt hmlt)
      rcases hstep m hkm hmlt with heq | hloc
      · rw [heq]; exact hdrm
      · exact draining_localStep_of_localSteps hn (hreach m hkm hmlt)
          (hnoSweep m hkm hmlt) (hbuf m hkm hmlt) hdrm hloc

/-- Corollary of the finite-interval drain barrier: no actual `grant` step can occur on
`[t, stop)` once a draining actor is active at `t`. -/
theorem no_grant_during_drain_interval {n : Nat} (hn : 2 ≤ n)
    (seq : Nat → LocalConfig n) {k stop t : Nat} {i o : Fin n}
    (hreach : ∀ l, k ≤ l → l < stop → LocalSteps (initLocalConfig n) (seq l))
    (hstep : ∀ l, k ≤ l → l < stop →
      seq (l + 1) = seq l ∨ LocalStep (seq l) (seq (l + 1)))
    (hbuf : ∀ l, k ≤ l → l < stop → ((seq l).proc i).pc = .buf)
    (hnoSweep : ∀ l, k ≤ l → l < stop → NoSweep (seq l))
    (hkt : k ≤ t) (htstop : t ≤ stop)
    (hdr : Draining ((seq t).proc o).pc) :
    ∀ l, t ≤ l → l < stop → ¬ IsGrantStep (seq l) (seq (l + 1)) := by
  intro l htl hlt
  have hdrl := draining_persists_interval hn seq hreach hstep hbuf hnoSweep hkt htstop hdr
    l htl (Nat.le_of_lt hlt)
  exact not_isGrantStep_of_draining (phase_localSteps (hreach l (Nat.le_trans hkt htl) hlt)) hdrl

/-- Suffix drain barrier: while target `i` remains `.buf` and `NoSweep` holds for all
`l ≥ k`, any draining actor `o` present at `t ≥ k` remains draining for all `l ≥ t`. -/
theorem draining_persists_suffix {n : Nat} (hn : 2 ≤ n)
    (seq : Nat → LocalConfig n) {k t : Nat} {i o : Fin n}
    (hreach : ∀ l ≥ k, LocalSteps (initLocalConfig n) (seq l))
    (hstep : ∀ l ≥ k, seq (l + 1) = seq l ∨ LocalStep (seq l) (seq (l + 1)))
    (hbuf : ∀ l ≥ k, ((seq l).proc i).pc = .buf)
    (hnoSweep : ∀ l ≥ k, NoSweep (seq l))
    (hkt : k ≤ t)
    (hdr : Draining ((seq t).proc o).pc) :
    ∀ l ≥ t, Draining ((seq l).proc o).pc := by
  intro l htl
  exact draining_persists_interval hn seq
    (fun m hm _ => hreach m hm)
    (fun m hm _ => hstep m hm)
    (fun m hm _ => hbuf m hm)
    (fun m hm _ => hnoSweep m hm)
    hkt htl hdr l htl (Nat.le_refl l)

/-! ### Section 3: Potential Nonincrease Without Drain and Exclusion of Persistent `.buf` -/

/-- When no process is draining, the shared cell cannot display `.msg .enterMain`. -/
theorem cell_ne_enterMain_of_no_draining {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hnoDrain : ∀ j : Fin n, ¬ Draining (s.proc j).pc) :
    s.cell ≠ .msg .enterMain := by
  intro hcell
  obtain ⟨o, _, hopc, _, _⟩ := Phase.of_cell_enterMain hp hcell
  exact hnoDrain o (Or.inl hopc)

private theorem mainPotential_localStep_le_of_pos {n : Nat} {s s' : LocalConfig n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hnoSweep : NoSweep s)
    (hnoDrain : ∀ j : Fin n, ¬ Draining (s.proc j).pc)
    (hpos :
      0 < (∑ j : Fin n, (s.proc j).buf)
        + (∑ j : Fin n, (s.proc j).debt)
        + (∑ j : Fin n, procBufMsgCredit (s.proc j))
        + cellBufCredit s.cell)
    (hstep : LocalStep s s') :
    mainPotential s' ≤ mainPotential s := by
  rcases localStep_cases hstep with
    ⟨k, d, b, q, hport, rfl⟩ | ⟨k, q, cell', hrmw, rfl⟩
  · rw [mainPotential_eq_sum, mainPotential_eq_sum]
    have hsum := sum_updateProc_eq procMainPot s.proc k q
    have hloc := portStep_mainPot_le hport
    dsimp only
    omega
  · have hnotIdle : s.cell ≠ .idle := cell_ne_idle_of_pos hp hshape hnoSweep hpos
    have hnotExecOwnFree : (s.proc k).pc ≠ .execOwnFree := (hnoSweep k).2.2
    have hnotEnterMain : s.cell ≠ .msg .enterMain :=
      cell_ne_enterMain_of_no_draining hp hnoDrain
    have hloc := rmwStep_mainPot_le (hshape k) hnotIdle hnotExecOwnFree hnotEnterMain hrmw
    rw [mainPotential_eq_sum, mainPotential_eq_sum]
    have hsum := sum_updateProc_eq procMainPot s.proc k q
    dsimp only
    omega

/-- Under a `.buf` process, `NoSweep`, and no draining process, every `LocalStep` is
nonincreasing in `mainPotential`. -/
theorem mainPotential_localStep_le_of_buf_noSweep_noDrain {n : Nat}
    {s s' : LocalConfig n} {i : Fin n}
    (hp : Phase s)
    (hshape : ∀ j : Fin n, ProcShape (s.proc j))
    (hbufBal : (globalBal s.proc s.cell).buf = 0)
    (hnoSweep : NoSweep s)
    (hnoDrain : ∀ j : Fin n, ¬ Draining (s.proc j).pc)
    (hi : (s.proc i).pc = .buf)
    (hstep : LocalStep s s') :
    mainPotential s' ≤ mainPotential s :=
  mainPotential_localStep_le_of_pos hp hshape hnoSweep hnoDrain
    (bufBal_pos_of_globalBal hbufBal hi) hstep

/-- Reachable-snapshot version of `mainPotential_localStep_le_of_buf_noSweep_noDrain`. -/
theorem mainPotential_localStep_le_of_localSteps {n : Nat} (hn : 2 ≤ n)
    {s s' : LocalConfig n} {i : Fin n}
    (hreach : LocalSteps (initLocalConfig n) s)
    (hnoSweep : NoSweep s)
    (hnoDrain : ∀ j : Fin n, ¬ Draining (s.proc j).pc)
    (hi : (s.proc i).pc = .buf)
    (hstep : LocalStep s s') :
    mainPotential s' ≤ mainPotential s := by
  have hp := phase_localSteps hreach
  have hshape := globalShape_localSteps hreach
  have hbal := congrArg Balance.buf (globalBal_localSteps hn hreach)
  exact mainPotential_localStep_le_of_pos hp hshape hnoSweep hnoDrain
    (bufBal_pos_of_globalBal hbal hi) hstep

/-- Every `IsGrantStep` strictly decreases `mainPotential` by `1`. -/
theorem mainPotential_grantStep_eq {n : Nat} {s s' : LocalConfig n}
    (hgrant : IsGrantStep s s') :
    mainPotential s' + 1 = mainPotential s := by
  rcases hgrant with ⟨g, q, hg, rfl⟩
  exact mainPotential_grant_eq hg

private theorem nat_descent_false {k : Nat} (f : Nat → Nat)
    (hmono : ∀ l ≥ k, f (l + 1) ≤ f l)
    (hdrop : ∀ m ≥ k, ∃ l ≥ m, f (l + 1) + 1 ≤ f l) :
    False := by
  have hle : ∀ a b, k ≤ a → a ≤ b → f b ≤ f a := by
    intro a b hka hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m ham ih =>
        exact Nat.le_trans (hmono m (Nat.le_trans hka ham)) ih
  suffices h : ∀ v, ∀ m ≥ k, f m ≤ v → False from
    h (f k) k (Nat.le_refl k) (Nat.le_refl _)
  intro v
  induction v with
  | zero =>
      intro m hkm hm0
      obtain ⟨l, hml, hlt⟩ := hdrop m hkm
      have hlm : f l ≤ f m := hle m l hkm hml
      omega
  | succ v ih =>
      intro m hkm hmv
      obtain ⟨l, hml, hlt⟩ := hdrop m hkm
      have hlm : f l ≤ f m := hle m l hkm hml
      have hnext : f (l + 1) ≤ v := by omega
      exact ih (l + 1) (Nat.le_trans hkm (Nat.le_trans hml (Nat.le_succ l))) hnext

/-- No process can remain in `.buf` forever on a reachable sweep-free suffix with
infinitely many actual grants. -/
theorem no_persistent_buf_of_noSweep_infinitely_many_grants {n : Nat} (hn : 2 ≤ n)
    (seq : Nat → LocalConfig n) {k : Nat} {i : Fin n}
    (hreach : ∀ l ≥ k, LocalSteps (initLocalConfig n) (seq l))
    (hstep : ∀ l ≥ k, seq (l + 1) = seq l ∨ LocalStep (seq l) (seq (l + 1)))
    (hbuf : ∀ l ≥ k, ((seq l).proc i).pc = .buf)
    (hnoSweep : ∀ l ≥ k, NoSweep (seq l))
    (hgrants : ∀ m ≥ k, ∃ l ≥ m, IsGrantStep (seq l) (seq (l + 1))) :
    False := by
  by_cases hdrain : ∃ t ≥ k, ∃ o : Fin n, Draining ((seq t).proc o).pc
  · obtain ⟨t, hkt, o, hdrt⟩ := hdrain
    obtain ⟨l, htl, hgrant⟩ := hgrants t hkt
    have hdrl : Draining ((seq l).proc o).pc :=
      draining_persists_suffix hn seq hreach hstep hbuf hnoSweep hkt hdrt l htl
    exact not_isGrantStep_of_draining
      (phase_localSteps (hreach l (Nat.le_trans hkt htl))) hdrl hgrant
  · have hnoDrain : ∀ l ≥ k, ∀ o : Fin n, ¬ Draining ((seq l).proc o).pc := by
      intro l hkl o hdro
      exact hdrain ⟨l, hkl, o, hdro⟩
    refine nat_descent_false (k := k) (fun l => mainPotential (seq l)) ?_ ?_
    · intro l hkl
      rcases hstep l hkl with heq | hloc
      · rw [heq]
      · exact mainPotential_localStep_le_of_localSteps hn
          (hreach l hkl) (hnoSweep l hkl) (hnoDrain l hkl) (hbuf l hkl) hloc
    · intro m hkm
      obtain ⟨l, hml, hgrant⟩ := hgrants m hkm
      have hdrop := mainPotential_grantStep_eq hgrant
      exact ⟨l, hml, by omega⟩

/-- Eventual exit from `.buf`: on any reachable sweep-free suffix with infinitely many
actual grants, a target process `i` must eventually leave `.buf`. -/
theorem eventually_not_buf_of_noSweep_infinitely_many_grants {n : Nat} (hn : 2 ≤ n)
    (seq : Nat → LocalConfig n) {k : Nat} {i : Fin n}
    (hreach : ∀ l ≥ k, LocalSteps (initLocalConfig n) (seq l))
    (hstep : ∀ l ≥ k, seq (l + 1) = seq l ∨ LocalStep (seq l) (seq (l + 1)))
    (hnoSweep : ∀ l ≥ k, NoSweep (seq l))
    (hgrants : ∀ m ≥ k, ∃ l ≥ m, IsGrantStep (seq l) (seq (l + 1))) :
    ∃ l ≥ k, ((seq l).proc i).pc ≠ .buf := by
  by_contra h
  have hbuf : ∀ l ≥ k, ((seq l).proc i).pc = .buf := by
    intro l hkl
    by_contra hne
    exact h ⟨l, hkl, hne⟩
  exact no_persistent_buf_of_noSweep_infinitely_many_grants hn seq hreach hstep hbuf
    hnoSweep hgrants

end DistributedAlgorithms.MutualExclusion.ExecutiveME
