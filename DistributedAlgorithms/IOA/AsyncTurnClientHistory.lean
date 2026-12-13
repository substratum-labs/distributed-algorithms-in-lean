import DistributedAlgorithms.IOA.AsyncTurnClient
import DistributedAlgorithms.SharedMemory.SparseAmbientHistory

/-! Serialization of each compiled register at cuts of the common
client/network clock. -/

namespace DistributedAlgorithms.IOA.AsyncTurnClient

open DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR
open DistributedAlgorithms.SharedMemory.SparseAmbientHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

variable {n : Nat} {Addr Val Local User Decision : Type} [DecidableEq Addr]
variable {P : Client n Addr Val Local User Decision} {value : Addr → Val}

/-- ABD invocation and response identities, with every transport action,
client-visible action and stop omitted from the register history. -/
def Run.historyEmit (r : Run P value) (x : Addr) (j : Nat) : Option (HistEvent Val) :=
  let before := (r.state j).register x
  match r.registerEmit x j with
  | some (.invoke i inp) => some (.invoke ⟨i.val, (node before i).opSeq⟩ inp)
  | some (.respond i out) => some (.respond ⟨i.val, (node before i).opSeq⟩ out)
  | _ => none

theorem Run.historyPrefix_eq (r : Run P value) (x : Addr) (n : Nat) :
    sparsePrefix (r.historyEmit x) n = prefixHistory (r.registerPath x) (r.registerRank x n) := by
  induction n with
  | zero => rfl
  | succ j ih =>
    cases event : r.registerEmit x j with
    | none =>
      simpa [sparsePrefix, DistributedAlgorithms.SharedMemory.SparseAmbientHistory.historyAt, Run.historyEmit, Run.registerRank,
        Word.rank, event] using ih
    | some a =>
      have rank : r.registerRank x (j + 1) = r.registerRank x j + 1 := by
        simp [Run.registerRank, Word.rank, event]
      rw [sparsePrefix, rank, prefixHistory, ih]
      have occurrence := r.registerOccurrence x event
      simp only [DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR.historyAt, occurrence, r.registerStateAt]
      cases a <;> simp [DistributedAlgorithms.SharedMemory.SparseAmbientHistory.historyAt, Run.historyEmit, event]

theorem Run.registerSerialization (r : Run P value) (x : Addr) :
    Nonempty (AmbientInfiniteWitness transition (value x) (r.historyEmit x)) := by
  apply ambientInfiniteWitness_of_prefixes (stepRel := registerStep) (fun _ _ _ _ h => h)
  intro j
  rw [r.historyPrefix_eq]
  exact abd_swmr_crash_prefix_interval (r.registerExecution x) (r.registerWellFormed x)
    (r.registerRank x j)

theorem Run.historyReply (r : Run P value) {x : Addr} {j i out}
    (h : r.emit j = some (.client i (.reply x out))) :
    r.historyEmit x j = some (.respond ⟨i.val, (node ((r.state j).register x) i).opSeq⟩ out) := by
  simp [Run.historyEmit, Run.registerEmit, h, registerAction]

theorem Run.historyReply_matches (r : Run P value) {x : Addr} {k j i inp}
    (before : k < j) (call : r.emit k = some (.client i (.invoke x inp)))
    (quiet : ∀ t, k < t → t < j → r.portEmit i t = none) :
    (node ((r.state k).register x) i).opSeq = (node ((r.state j).register x) i).opSeq := by
  have same := seq_preserved_until_reply (r.registerExecution x) i (r.registerRank_mono x before.le)
    (fun idx lower upper output cfg occurred => by
      obtain ⟨t, rank, hit, _⟩ := r.registerOccurrence_origin x occurred
      have nonEarlier : k ≤ t := by
        by_contra! early
        have mono := r.registerRank_mono x (show t + 1 ≤ k by omega)
        rw [r.registerRank_step x hit, rank] at mono
        omega
      have earlier : t < j := by
        by_contra! late
        have mono := r.registerRank_mono x late
        rw [rank] at mono
        omega
      obtain ⟨a, he, projection⟩ := Option.bind_eq_some_iff.mp hit
      have eq := registerAction_reply projection
      rw [eq] at he
      by_cases atCall : t = k
      · subst t
        rw [call] at he
        cases he
      · have atPort := (r.portEmit_eq_some i t _).mpr he
        rw [quiet t (by omega) earlier] at atPort
        contradiction)
  rw [r.registerStateAt, r.registerStateAt] at same
  exact same.symm

end DistributedAlgorithms.IOA.AsyncTurnClient
