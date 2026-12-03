import DistributedAlgorithms.SharedMemory.RegisterPrecedence.PrecedenceCuts

namespace DistributedAlgorithms.SharedMemory.RegisterPrecedence

/-- Public interface of a single read/write register. -/
inductive Input (Val : Type) where
  | read
  | write (value : Val)

inductive Output (Val : Type) where
  | value (value : Val)
  | ack

def transition {Val : Type} (state : Val) : Input Val → Output Val × Val
  | .read => (.value state, state)
  | .write value => (.ack, value)

def writtenValue {Val : Type} : Input Val → Option Val
  | .read => none
  | .write value => some value

variable {Op Val : Type} [DecidableEq Op] {op : Op → Interval}
variable (timing : Timing op) (input : Op → Input Val)

/-- The source relation's read-value rule, phrased without choosing a
linear extension. The selected predecessor is an operation identity. -/
def LatestWrite (a : Op) (initial returned : Val) : Prop :=
  (returned = initial ∧ ∀ w v, writtenValue (input w) = some v → ¬ timing.before w a) ∨
  ∃ w, writtenValue (input w) = some returned ∧ timing.before w a ∧
    ∀ w' v, writtenValue (input w') = some v → timing.before w' a → w' = w ∨ timing.before w' w

/-- The state obtained from a finite sequence of supplied operations. -/
def stateAfter (initial : Val) (input : Op → Input Val) (ops : List Op) : Val :=
  ops.foldl (fun current a => (writtenValue (input a)).getD current) initial

omit [DecidableEq Op] in
private theorem stateAfter_no_write (initial : Val) (ops : List Op)
    (none : ∀ a ∈ ops, writtenValue (input a) = none) : stateAfter initial input ops = initial := by
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    change stateAfter ((writtenValue (input op)).getD initial) input tail = initial
    rw [none op List.mem_cons_self]
    exact ih (fun a member => none a (List.mem_cons_of_mem _ member))

private theorem stateAfter_with_last (initial returned : Val) {ops : List Op} {last : Op}
    (writes : writtenValue (input last) = some returned) (listed : last ∈ ops)
    (ordered : ops.Pairwise timing.linearBefore)
    (lastAmong : ∀ w ∈ ops, ∀ v, writtenValue (input w) = some v →
      w = last ∨ timing.linearBefore w last) :
    stateAfter initial input ops = returned := by
  induction ops generalizing initial with
  | nil => cases listed
  | cons op tail ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp listed with same | remaining
    · subst op
      change stateAfter ((writtenValue (input last)).getD initial) input tail = returned
      rw [writes]
      apply stateAfter_no_write
      intro w member
      cases found : writtenValue (input w) with
      | none => rfl
      | some v =>
        have ahead := first w member
        rcases lastAmong w (List.mem_cons_of_mem _ member) v found with equal | behind
        · subst w
          exact (timing.extension_irrefl last ahead).elim
        · exact (timing.extension_irrefl last (timing.extension_trans ahead behind)).elim
    · change stateAfter ((writtenValue (input op)).getD initial) input tail = returned
      exact ih _ remaining rest (fun w member => lastAmong w (List.mem_cons_of_mem _ member))

/-- On an ordered prefix containing exactly the preceding writes,
the last-write rule agrees with the register's sequential state. -/
theorem stateAfter_eq_latest (a : Op) (initial returned : Val) (ops : List Op)
    (ordered : ops.Pairwise timing.linearBefore)
    (represented : ∀ w v, writtenValue (input w) = some v → (w ∈ ops ↔ timing.before w a))
    (value : LatestWrite timing input a initial returned) :
    stateAfter initial input ops = returned := by
  rcases value with ⟨rfl, none⟩ | ⟨last, writes, prior, latest⟩
  · apply stateAfter_no_write
    intro w member
    cases written : writtenValue (input w) with
    | none => rfl
    | some v => exact (none w v written ((represented w v written).mp member)).elim
  · have listed := (represented last returned writes).mpr prior
    apply stateAfter_with_last timing input initial returned writes listed ordered
    intro w member v written
    exact (latest w v written ((represented w v written).mp member)).imp_right timing.extension_extends

end DistributedAlgorithms.SharedMemory.RegisterPrecedence
