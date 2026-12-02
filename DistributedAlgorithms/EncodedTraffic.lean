import DistributedAlgorithms.WindowTraffic

/-! A companion bit encoding for the actual honest traffic of Exercise 6.36.
Port endpoints, round and end of transmission are implicit. Silence costs zero.
Within a window, the send at offset k uses its stored cache for k < L. A prefix
may end at k = L: its last send used k = L−1 before the transition reset it.



-/
namespace DistributedAlgorithms.EncodedTraffic

open ByzantineLower ByzantineConnectivity NetworkSimulation WindowTraffic
open MultiplexedTransmission (Packet Config sumFin)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

/-- The channel agrees on both widths. A singleton route needs zero bits. -/
structure Widths (n f : Nat) where
  w : Nat
  v : Nat
  nodes : n ≤ 2 ^ w
  routes : 2 * f + 1 ≤ 2 ^ v

/-- Fixed width, least significant bit first. -/
def field : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => (x % 2 == 1) :: field k (x / 2)

private def readField : Nat → List Bool → Option (Nat × List Bool)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => do
    let (x, rest) ← readField k bs
    return (b.toNat + 2 * x, rest)

private theorem readField_append (k x : Nat) (rest : List Bool) (fits : x < 2 ^ k) :
    readField k (field k x ++ rest) = some (x, rest) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using fits
    subst x
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at fits
    have small : x / 2 < 2 ^ k := by omega
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
      simp [field, readField, ih _ small, h] <;> omega

private def payloadCode : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: payloadCode bs

private def readPayload : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: bs => do
    let (xs, rest) ← readPayload bs
    return (b :: xs, rest)
  | _ => none

private theorem readPayload_append (bs rest : List Bool) :
    readPayload (payloadCode bs ++ rest) = some (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [payloadCode, readPayload, ih]

variable (rep : M ↪ List Bool) (w v : Nat)

def reportData (a : Packet M) : List Bool :=
  field w a.source ++ field w a.destination ++ field v a.route ++ payloadCode (rep a.payload)

private def body : List (Packet M) → List Bool
  | [] => [false]
  | a :: as => true :: (reportData rep w v a ++ body as)

/-- The final stop bit is present exactly when there is at least one report. -/
def encode (xs : List (Packet M)) : List Bool :=
  if xs.isEmpty then [] else body rep w v xs

/-- Payloads on the decoding side are the represented bit lists. -/
def represented (a : Packet M) : Packet (List Bool) :=
  ⟨a.source, a.destination, a.route, rep a.payload⟩

def Fits (w v : Nat) (a : Packet M) : Prop :=
  a.source < 2 ^ w ∧ a.destination < 2 ^ w ∧ a.route < 2 ^ v

def readData (bs : List Bool) : Option (Packet (List Bool) × List Bool) := do
  let (s, bs) ← readField w bs
  let (d, bs) ← readField w bs
  let (i, bs) ← readField v bs
  let (m, rest) ← readPayload bs
  return (⟨s, d, i, m⟩, rest)

theorem readData_append (a : Packet M) (fits : Fits w v a) (rest : List Bool) :
    readData w v (reportData rep w v a ++ rest) = some (represented rep a, rest) := by
  simp [readData, reportData, List.append_assoc, readField_append _ _ _ fits.1,
    readField_append _ _ _ fits.2.1, readField_append _ _ _ fits.2.2,
    readPayload_append, represented]

-- Fuel counts reports. Every continuation consumes at least one physical bit.
private def readBody : Nat → List Bool → Option (List (Packet (List Bool)))
  | _, [false] => some []
  | fuel + 1, true :: bs => do
    let (a, rest) ← readData w v bs
    let as ← readBody fuel rest
    return a :: as
  | _, _ => none

/-- A decoder on represented bits. Reject a lone stop, trailing bits after a
stop, truncated fields, an unfinished payload, or a missing final stop. -/
def decode (bs : List Bool) : Option (List (Packet (List Bool))) :=
  match bs with
  | [] => some []
  | true :: _ => readBody w v bs.length bs
  | false :: _ => none

private theorem readBody_body (xs : List (Packet M)) (fits : ∀ a ∈ xs, Fits w v a)
    (fuel : Nat) (enough : xs.length ≤ fuel) :
    readBody w v fuel (body rep w v xs) = some (xs.map (represented rep)) := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a xs ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simp [body, readBody, readData_append _ _ _ a (fits a (by simp)),
        List.map_cons, ih (fun x hx => fits x (by simp [hx])) fuel (by simpa using enough)]

private theorem body_long (xs : List (Packet M)) : xs.length ≤ (body rep w v xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [body, List.length_cons, List.length_append]; omega

/-- Left inverse on bounded tags, preserving order and multiplicity. The
embedding's injectivity then uniquely determines each original payload. -/
theorem decode_encode (xs : List (Packet M)) (fits : ∀ a ∈ xs, Fits w v a) :
    decode w v (encode rep w v xs) = some (xs.map (represented rep)) := by
  cases xs with
  | nil => rfl
  | cons a xs => exact readBody_body _ _ _ _ fits _ (body_long rep w v (a :: xs))

section HonestTags

open MultiplexedTransmission (localSend channelReports localReport tag)

private theorem localSend_fits (c : Config n f) (width : Widths n f) (p q : Fin n)
    (hop : Nat) (old : MultiplexedTransmission.LocalState n f M) (a : Packet M)
    (mem : a ∈ localSend c p hop old q) : Fits width.w width.v a := by
  obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp mem
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hs
  split at hd
  · contradiction
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hb
    unfold localReport at hi
    split at hi
    · cases h : old s d i with
      | none => simp [h] at hi
      | some m =>
        simp [h] at hi
        subst b
        exact ⟨s.isLt.trans_le width.nodes, d.isLt.trans_le width.nodes,
          i.isLt.trans_le width.routes⟩
    · contradiction

variable [DecidableEq M] (P : Protocol n S M) (c : Config n f) (r : Run n (List (Packet M)))

/-- Even for an arbitrary cache, the local send rule regenerates all tags
from finite indices. No bounds on the Byzantine input lists are needed. -/
theorem goodPort_fits (width : Widths n f) (rho : Nat) (p q : Fin n) (a : Packet M)
    (mem : a ∈ goodPort (masked c.edge (compiled P c)) r rho p q) :
    Fits width.w width.v a := by
  unfold goodPort at mem
  split at mem
  · simp only [masked, compiled] at mem
    split at mem
    · change a ∈ unwrap (wrap _) at mem
      rw [unwrap_wrap] at mem
      exact localSend_fits c width _ _ _ _ a mem
    · contradiction
  · contradiction

/-- Every actual counted port, including a relay, can be decoded losslessly
on represented payload bits. -/
theorem decode_goodPort (width : Widths n f) (rho : Nat) (p q : Fin n) :
    let xs := goodPort (masked c.edge (compiled P c)) r rho p q
    decode width.w width.v (encode rep width.w width.v xs) = some (xs.map (represented rep)) :=
  decode_encode _ _ _ _ (goodPort_fits P c r width rho p q)

end HonestTags

private theorem field_length (k x : Nat) : (field k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [field, ih]

private theorem payloadCode_length (bs : List Bool) :
    (payloadCode bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [payloadCode, List.length_cons, ih]; omega

/-- Sum of the unframed represented payload lengths in one port list. -/
def payloadLength (xs : List (Packet M)) : Nat := (xs.map fun a => (rep a.payload).length).sum

private theorem body_length (xs : List (Packet M)) :
    (body rep w v xs).length =
      1 + xs.length * (2 + 2 * w + v) + payloadLength rep xs * 2 := by
  induction xs with
  | nil => simp [body, payloadLength]
  | cons a xs ih =>
    simp only [body, reportData, List.length_cons, List.length_append, field_length,
      payloadCode_length, ih, Nat.succ_mul, payloadLength, List.map_cons, List.sum_cons]
    omega

/-- A nonempty frame pays one final stop. Each report pays its own continuation,
three fields, payload terminator, and two bits per represented payload bit. -/
theorem encode_length (xs : List (Packet M)) :
    (encode rep w v xs).length =
      (!xs.isEmpty).toNat + xs.length * (2 + 2 * w + v) + payloadLength rep xs * 2 := by
  cases xs with
  | nil => simp [encode, payloadLength]
  | cons a xs => exact body_length rep w v _

section Counters

variable (K : Protocol n S (List (Packet M))) (r : Run n (List (Packet M)))

def prefixTotal (weight : List (Packet M) → Nat) : Nat → Nat
  | 0 => 0
  | H + 1 => prefixTotal weight H +
      sumFin fun p => sumFin fun q => weight (goodPort K r H p q)

/-- Executable count of actual encoded output bits over [0,H). Use the masked
physical protocol for K. The counter measures the encoder's result on each list. -/
def bits (H : Nat) := prefixTotal K r (fun xs => (encode rep w v xs).length) H

/-- Total unframed payload length over the same good physical sends. -/
def payloadBits (H : Nat) := prefixTotal K r (payloadLength rep) H

theorem prefix_add (g h : List (Packet M) → Nat) (H : Nat) :
    prefixTotal K r (fun xs => g xs + h xs) H = prefixTotal K r g H + prefixTotal K r h H := by
  induction H with
  | zero => rfl
  | succ H ih => simp only [prefixTotal, ih, MultiplexedTransmission.sumFin_add]; omega

private theorem sumFin_mul {k : Nat} (g : Fin k → Nat) (b : Nat) :
    sumFin (fun p => g p * b) = sumFin g * b := by
  simp only [sumFin, ← Fin.sum_univ_def, Finset.sum_mul]

theorem prefix_mul (g : List (Packet M) → Nat) (b H : Nat) :
    prefixTotal K r (fun xs => g xs * b) H = prefixTotal K r g H * b := by
  induction H with
  | zero => exact (Nat.zero_mul b).symm
  | succ H ih => simp only [prefixTotal, ih, sumFin_mul, Nat.add_mul]

theorem prefix_entries (H : Nat) :
    prefixTotal K r List.length H = entries K r H := by
  induction H with
  | zero => rfl
  | succ H ih => rw [prefixTotal, entries, ih]; rfl

private theorem prefix_envelopes (H : Nat) :
    prefixTotal K r (fun xs => (!xs.isEmpty).toNat) H = envelopes K r H := by
  induction H with
  | zero => rfl
  | succ H ih => rw [prefixTotal, envelopes, ih]; rfl

/-- Exact at every prefix, including silence, partial windows and resets. -/
theorem bits_eq (H : Nat) :
    bits rep w v K r H = envelopes K r H + entries K r H * (2 + 2 * w + v) +
      payloadBits rep K r H * 2 := by
  simp only [bits, encode_length, prefix_add, prefix_mul, prefix_entries, prefix_envelopes,
    payloadBits]

/-- The size premise covers every report actually transmitted by a good node,
including data first injected by a faulty predecessor. -/
def PayloadBound (H B : Nat) : Prop :=
  ∀ rho < H, ∀ p q, ∀ a ∈ goodPort K r rho p q, (rep a.payload).length ≤ B

private theorem payloadLength_le (xs : List (Packet M)) (B : Nat)
    (small : ∀ a ∈ xs, (rep a.payload).length ≤ B) :
    payloadLength rep xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [payloadLength]
  | cons a xs ih =>
    simp only [payloadLength, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * B)]
    exact Nat.add_le_add (small a (by simp)) (ih (fun b hb => small b (by simp [hb])))

theorem payloadBits_le (H B : Nat) (small : PayloadBound rep K r H B) :
    payloadBits rep K r H ≤ entries K r H * B := by
  rw [← prefix_entries, ← prefix_mul]
  unfold payloadBits
  induction H with
  | zero => exact Nat.le_refl 0
  | succ H ih =>
    apply Nat.add_le_add (ih (fun t ht => small t (by omega)))
    apply List.sum_le_sum
    intro p _
    apply List.sum_le_sum
    intro q _
    exact payloadLength_le rep _ B (small H (by omega) p q)

/-- Any one physical port's encoded list contributes to the prefix through
its round, regardless of all other rounds and ports. -/
theorem port_length_le_bits (rho : Nat) (p q : Fin n) :
    (encode rep w v (goodPort K r rho p q)).length ≤ bits rep w v K r (rho + 1) := by
  have term (g : Fin n → Nat) (i : Fin n) : g i ≤ sumFin g := by
    apply List.single_le_sum (fun x _ => Nat.zero_le x)
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  let cost := fun p q => (encode rep w v (goodPort K r rho p q)).length
  exact (term (cost p) q).trans <| (term (fun p => sumFin (cost p)) p).trans
    (Nat.le_add_left _ _)

end Counters

section Compiler

variable [DecidableEq M] (P : Protocol n S M) (c : Config n f) (r : Run n (List (Packet M)))

/-- Bit budget through R complete windows, for a decodable choice of widths
and a payload bound on this prefix. Route disjointness is unnecessary. -/
theorem bits_complete_windows_le (width : Widths n f) (valid : MultiplexedTransmission.Valid c)
    (hn : 2 ≤ n) (R B : Nat)
    (small : PayloadBound rep (masked c.edge (compiled P c)) r (R * windowLength n) B) :
    let K := masked c.edge (compiled P c)
    let H := R * windowLength n
    bits rep width.w width.v K r H ≤ H * n * (n - 1) +
      R * windowBound n f * (2 + 2 * width.w + width.v + 2 * B) := by
  dsimp only
  let K := masked c.edge (compiled P c)
  let H := R * windowLength n
  have env := envelopes_le_ports K r H
  have ent := entries_complete_windows_le P c r valid hn R
  have pay := payloadBits_le rep K r H B small
  rw [bits_eq]
  calc
    _ ≤ H * (n * (n - 1)) + entries K r H * (2 + 2 * width.w + width.v) +
        (entries K r H * B) * 2 :=
      Nat.add_le_add (Nat.add_le_add_right env _) (Nat.mul_le_mul_right _ pay)
    _ = H * n * (n - 1) + entries K r H * (2 + 2 * width.w + width.v + 2 * B) := by
      rw [Nat.add_assoc, Nat.mul_assoc _ B 2, Nat.mul_comm B 2, ← Nat.mul_add, Nat.mul_assoc H]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ ent) _

end Compiler

open NetworkConsensus

/-- Physical bits through the first f+1 EIG windows. The count applies to
every fault pattern satisfying the stated bound on transmitted payload sizes. -/
theorem compiledEIG_bits_le (d : Bool) (c : Config n f) (r : Run n (PhysicalMessage n))
    (rep : Message n ↪ List Bool) (width : Widths n f) (B : Nat)
    (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n)
    (small : PayloadBound rep (masked c.edge (compiledEIG d c)) r ((f + 1) * windowLength n) B) :
    let H := (f + 1) * windowLength n
    bits rep width.w width.v (masked c.edge (compiledEIG d c)) r H ≤ H * n * (n - 1) +
      (f + 1) * windowBound n f * (2 + 2 * width.w + width.v + 2 * B) :=
  bits_complete_windows_le rep (eigProtocol d f) c r width valid hn (f + 1) B small

/-- At the concrete EIG deadline the size hypothesis is on this run's actual
reports. Arbitrary EIG bundles have no assumed type-wide size limit. Decision
uses the usual extra delivery hypotheses and does not terminate the count by itself. -/
theorem compiledEIG_bits_and_decision (d : Bool) (c : Config n f) (r : Run n (PhysicalMessage n))
    (rep : Message n ↪ List Bool) (width : Widths n f) (B : Nat)
    (valid : MultiplexedTransmission.Valid c) (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (budget : faultCount r ≤ f) (q : Fin n) (hq : r.good q = true)
    (small : PayloadBound rep (masked c.edge (compiledEIG d c)) r ((f + 1) * windowLength n) B) :
    let K := masked c.edge (compiledEIG d c)
    let H := (f + 1) * windowLength n
    let run := inducedRun (eigProtocol d f) c r
    bits rep width.w width.v K r H ≤ H * n * (n - 1) +
      (f + 1) * windowBound n f * (2 + 2 * width.w + width.v + 2 * B) ∧
      observe K r H q = some (ByzantineTree.wholeDecision d f run.input run.good (wholeWire run) q) :=
  ⟨compiledEIG_bits_le d c r rep width B valid hn small,
    compiledEIG_at_deadline d c valid disjoint r hn budget q hq⟩

/-- Length of the shared three tag fields and terminated, escaped payload. -/
theorem reportData_length (a : Packet M) :
    (reportData rep w v a).length = 1 + 2 * w + v + (rep a.payload).length * 2 := by
  simp only [reportData, List.length_append, field_length, payloadCode_length]
  omega

end DistributedAlgorithms.EncodedTraffic
