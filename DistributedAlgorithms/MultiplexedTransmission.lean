import DistributedAlgorithms.PathTransmission

/-! Local all-channel relay for one §6.5 transmission window. The executable
send/next interface sees only one node's cache and physical inbox. Channel runs,
source matrices and the good mask are analytical execution data, not local
transition inputs. No macro-round compiler or consensus transfer is defined. -/
namespace DistributedAlgorithms.MultiplexedTransmission

open ConsistentBroadcast (count)

universe u
variable {n f : Nat} {M : Type u}

abbrev Route (f : Nat) := PathTransmission.Route f
abbrev LocalState (n f : Nat) (M : Type u) :=
  Fin n → Fin n → Route f → Option M
abbrev State (n f : Nat) (M : Type u) := Fin n → LocalState n f M

/-- One original (possibly directed) adjacency; raw route lists need no proof. -/
structure Config (n f : Nat) where
  edge : Fin n → Fin n → Bool
  paths : Fin n → Fin n → Route f → List (Fin n)

def Config.channel (c : Config n f) (s d : Fin n) : PathTransmission.Config n f :=
  ⟨s, d, c.edge, c.paths s d⟩

def Valid (c : Config n f) : Prop :=
  ∀ s d, s ≠ d → PathTransmission.Valid (c.channel s d)

def InternallyDisjoint (c : Config n f) : Prop :=
  ∀ s d, s ≠ d → PathTransmission.InternallyDisjoint (c.channel s d)

instance (c : Config n f) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

instance (c : Config n f) : Decidable (InternallyDisjoint c) := by
  unfold InternallyDisjoint
  infer_instance

/-- Numeric virtual channel tags persist through every physical hop. -/
structure Packet (M : Type u) where
  source : Nat
  destination : Nat
  route : Nat
  payload : M
  deriving DecidableEq, Repr

def tag (s d : Fin n) (a : PathTransmission.Packet M) : Packet M :=
  ⟨s.val, d.val, a.tag, a.payload⟩

/-- Filter the virtual pair first, preserving the full order of matching route
tags. In particular, no sorting or deduplication of faulty traffic occurs. -/
def project (s d : Fin n) (xs : List (Packet M)) : List (PathTransmission.Packet M) :=
  xs.filterMap fun a =>
    if a.source = s.val ∧ a.destination = d.val then some ⟨a.route, a.payload⟩ else none

/-- The only input row available at initialization belongs to this node. -/
def initialLocal (v : Fin n) (input : Fin n → Option M) : LocalState n f M :=
  fun s d _ => if v = s then input d else none

def initial (input : Fin n → Fin n → Option M) : State n f M :=
  fun v => initialLocal v (input v)

def projectState (old : State n f M) (s d : Fin n) : PathTransmission.State n f M :=
  fun v i => old v s d i

/-- One scheduled report, using only this sender's old cache. The recipient is
the physical hop successor, independent of the packet's virtual destination. -/
def localReport (c : Config n f) (p : Fin n) (r : Nat) (old : LocalState n f M)
    (q s d : Fin n) (i : Route f) : Option (PathTransmission.Packet M) :=
  if PathTransmission.hop (c.channel s d) r i = some (p, q) ∧ p ≠ q ∧ c.edge p q = true then
    (old s d i).map (fun m => ⟨i.val, m⟩)
  else none

def channelReports (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) (q s d : Fin n) : List (PathTransmission.Packet M) :=
  (List.finRange (2 * f + 1)).filterMap (localReport c p r old q s d)

/-- Actual ordered lists per physical recipient: ascending source, destination,
then route. The local rule does not read a good mask or any other node's state. -/
def localSend (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) (q : Fin n) : List (Packet M) :=
  (List.finRange n).flatMap fun s => (List.finRange n).flatMap fun d =>
    if s = d then [] else (channelReports c p r old q s d).map (tag s d)

/-- Read the designated predecessor's real list, project the channel, then use
the accepted first-match route parser. Self channels are inert. -/
def localNext (c : Config n f) (v : Fin n) (r : Nat) (old : LocalState n f M)
    (incoming : Fin n → List (Packet M)) : LocalState n f M := fun s d i =>
  if s = d then old s d i else
  match PathTransmission.hop (c.channel s d) r i with
  | none => old s d i
  | some (p, q) =>
      if q = v then PathTransmission.parse i.val (project s d (incoming p)) else old s d i

structure Environment (n : Nat) (M : Type u) where
  good : Fin n → Bool
  faulty : Nat → Fin n → Fin n → List (Packet M)

def projectEnvironment (e : Environment n M) (s d : Fin n) : PathTransmission.Environment n M :=
  ⟨e.good, fun r p q => project s d (e.faulty r p q)⟩

/-- Static faults and graph masking are execution semantics, outside local code.
Bad senders retain their arbitrary entire lists and their original ordering. -/
def port (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) : List (Packet M) :=
  if r = 0 then [] else
  if p ≠ q ∧ c.edge p q = true then
    if e.good p then localSend c p r (old p) q else e.faulty r p q
  else []

def inbox (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (v : Fin n) : Fin n → List (Packet M) :=
  fun p => port c e r old p v

def step (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : State n f M :=
  fun v => localNext c v r (old v) (inbox c e r old v)

/-- Boundary t+1 executes hop t+1, exactly as in PathTransmission.run. -/
def run (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) : Nat → State n f M
  | 0 => initial input
  | t + 1 => step c e (t + 1) (run c e input t)

@[simp] theorem project_nil (s d : Fin n) : project (M := M) s d [] = [] := rfl

theorem project_flatMap (s d : Fin n) (xs : List α) (g : α → List (Packet M)) :
    project s d (xs.flatMap g) = xs.flatMap (fun a => project s d (g a)) :=
  List.filterMap_flatMap

theorem project_tag (s d a b : Fin n) (xs : List (PathTransmission.Packet M)) :
    project s d (xs.map (tag a b)) = if a = s ∧ b = d then xs else [] := by
  by_cases h : a = s ∧ b = d
  · rcases h with ⟨rfl, rfl⟩
    simp [project, tag, List.filterMap_map, Function.comp_def]
  · have hn : ¬ (a.val = s.val ∧ b.val = d.val) :=
      fun hh => h ⟨Fin.ext hh.1, Fin.ext hh.2⟩
    simp [project, tag, List.filterMap_map, h, hn]

private theorem flatMap_select [DecidableEq α] (xs : List α) (unique : xs.Nodup)
    (i : α) (mem : i ∈ xs) (g : α → List β) :
    (xs.flatMap fun j => if j = i then g j else []) = g i := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    have hh := List.nodup_cons.mp unique
    by_cases eq : a = i
    · subst a
      have empty : (xs.flatMap fun j => if j = i then g j else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro j hj
        have ne : j ≠ i := fun eq => hh.1 (eq ▸ hj)
        simp [ne]
      simp [empty]
    · have hi : i ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simpa [eq] using ih hh.2 hi

/-- Ordered projection of the executable sender, without any certificate. -/
theorem localSend_project (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) (q s d : Fin n) (distinct : s ≠ d) :
    project s d (localSend c p r old q) = channelReports c p r old q s d := by
  simp only [localSend, project_flatMap]
  have pair (a b : Fin n) :
      project s d (if a = b then [] else
        (channelReports c p r old q a b).map (tag a b)) =
      if a = s then (if b = d then channelReports c p r old q a b else []) else [] := by
    by_cases ha : a = s <;> by_cases hb : b = d <;> by_cases hab : a = b <;>
      simp_all [project_tag]
  simp only [pair]
  have inner (a : Fin n) :
      ((List.finRange n).flatMap fun b =>
        if a = s then (if b = d then channelReports c p r old q a b else []) else []) =
      if a = s then channelReports c p r old q a d else [] := by
    by_cases h : a = s
    · simp only [h, ite_true]
      exact flatMap_select _ (List.nodup_finRange n) d (List.mem_finRange d) _
    · simp [h]
  simp only [inner]
  exact flatMap_select _ (List.nodup_finRange n) s (List.mem_finRange s) _

/-- Even raw diagonal channel routes cannot generate a physical report. -/
theorem localSend_project_self (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) (q s : Fin n) :
    project s s (localSend c p r old q) = [] := by
  have pair (a b : Fin n) :
      project s s (if a = b then [] else
        (channelReports c p r old q a b).map (tag a b)) = [] := by
    by_cases same : a = b
    · simp [same]
    · have different : ¬ (a = s ∧ b = s) := fun h => same (h.1.trans h.2.symm)
      simp [same, project_tag, different]
  simp only [localSend, project_flatMap, pair]
  simp

/-- Ignoring a wrong channel tag happens before the route parser can see it. -/
theorem project_cons_other (s d : Fin n) (a : Packet M) (xs : List (Packet M))
    (wrong : a.source ≠ s.val ∨ a.destination ≠ d.val) :
    project s d (a :: xs) = project s d xs := by
  rcases wrong with hs | hd
  · simp [project, hs]
  · simp [project, hd]

private theorem localReport_eq (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q s d : Fin n) (good : e.good p = true) (i : Route f) :
    localReport c p r (old p) q s d i =
      (PathTransmission.routeEvent (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) i).bind (PathTransmission.onPort p q) := by
  unfold localReport PathTransmission.routeEvent
  cases hh : PathTransmission.hop (c.channel s d) r i with
  | none => simp
  | some pair =>
    obtain ⟨a, b⟩ := pair
    by_cases ap : a = p
    · subst a
      by_cases bq : b = q
      · subst b
        cases hv : old p s d i <;>
          simp [projectState, projectEnvironment, Config.channel, good, hv] <;>
          split <;> simp_all [PathTransmission.onPort, PathTransmission.Event.packet]
      · cases hv : old p s d i <;>
          simp [projectState, projectEnvironment,
            Config.channel, good, hv, bq] <;>
          split <;> simp_all [PathTransmission.onPort]
    · cases hv : old a s d i <;>
        simp [projectState, projectEnvironment,
          Config.channel, hv, ap] <;>
        split <;> simp_all [PathTransmission.onPort]

/-- The local physical list, projected in order, equals the accepted honest
single-channel port for a good physical sender. -/
theorem channelReports_eq_honestPort (c : Config n f) (e : Environment n M)
    (r : Nat) (old : State n f M) (p q s d : Fin n) (good : e.good p = true) :
    channelReports c p r (old p) q s d =
      PathTransmission.honestPort (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) p q := by
  simp only [channelReports, PathTransmission.honestPort, PathTransmission.events,
    List.filterMap_filterMap]
  congr 1
  funext i
  exact localReport_eq c e r old p q s d good i

theorem honestPort_project (c : Config n f) (e : Environment n M)
    (r : Nat) (old : State n f M) (p q s d : Fin n)
    (distinct : s ≠ d) (good : e.good p = true) :
    project s d (localSend c p r (old p) q) =
      PathTransmission.honestPort (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) p q := by
  rw [localSend_project c p r (old p) q s d distinct,
    channelReports_eq_honestPort c e r old p q s d good]

/-- Faulty list order, physical sender/receiver order and hop time are unchanged. -/
theorem port_project (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q s d : Fin n) (distinct : s ≠ d) :
    project s d (port c e r old p q) =
      PathTransmission.port (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) p q := by
  by_cases zero : r = 0
  · simp [port, PathTransmission.port, zero]
  · by_cases edge : p ≠ q ∧ c.edge p q = true
    · cases good : e.good p with
      | false => simp [port, PathTransmission.port, Config.channel,
          projectEnvironment, zero, edge, good]
      | true =>
        simpa [port, PathTransmission.port, Config.channel, projectEnvironment,
          zero, edge.1, edge.2, good] using
          honestPort_project c e r old p q s d distinct good
    · simp [port, PathTransmission.port, Config.channel, zero, edge]

/-- This projection is proved from localNext and the actual physical ports. -/
theorem step_project (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (s d : Fin n) (distinct : s ≠ d) :
    projectState (step c e r old) s d =
      PathTransmission.step (c.channel s d) (projectEnvironment e s d) r
        (projectState old s d) := by
  funext v i
  cases hh : PathTransmission.hop (c.channel s d) r i with
  | none => simp [projectState, step, localNext, distinct, PathTransmission.step, hh]
  | some pair =>
    obtain ⟨p, q⟩ := pair
    by_cases eq : q = v
    · subst q
      simp only [projectState, step, localNext, distinct, ite_false, hh, ite_true,
        PathTransmission.step, inbox]
      rw [port_project c e r old p v s d distinct]
    · simp [projectState, step, localNext, distinct, PathTransmission.step, hh, eq]

/-- Equality for arbitrary raw routes, payloads, faulty lists, nodes and route
indices, at every boundary. This is derived from local execution, not its definition. -/
theorem run_project (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (s d : Fin n) (distinct : s ≠ d) (t : Nat) :
    projectState (run c e input t) s d =
      PathTransmission.run (c.channel s d) (projectEnvironment e s d) (input s d) t := by
  induction t with
  | zero =>
    funext v i
    by_cases eq : v = s <;>
      simp [run, initial, initialLocal, projectState, PathTransmission.run,
        PathTransmission.initial, Config.channel, eq]
  | succ t ih =>
    rw [run, step_project c e (t + 1) _ s d distinct, ih, PathTransmission.run]

/-- Delivery follows from path certificates and the actual vertex fault budget;
there is no reliable-message premise. Absence (none) is included. -/
theorem reliable_transmission [DecidableEq M] (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (s d : Fin n) (distinct : s ≠ d)
    (valid : PathTransmission.Valid (c.channel s d))
    (disjoint : PathTransmission.InternallyDisjoint (c.channel s d))
    (hs : e.good s = true) (hd : e.good d = true)
    (budget : count (fun v => !e.good v) ≤ f) (t : Nat) (deadline : n - 1 ≤ t) :
    PathTransmission.decode f (run c e input t d s d) = input s d := by
  change PathTransmission.decode f (projectState (run c e input t) s d d) = input s d
  rw [run_project c e input s d distinct t]
  exact PathTransmission.reliable_transmission (c.channel s d) (projectEnvironment e s d)
    (input s d) distinct valid disjoint hs hd budget t deadline

@[simp] theorem localSend_zero (c : Config n f) (p q : Fin n) (old : LocalState n f M) :
    localSend c p 0 old q = [] := by
  simp [localSend, channelReports, localReport]

theorem localSend_off (c : Config n f) (p q : Fin n) (r : Nat)
    (old : LocalState n f M) (off : ¬ (p ≠ q ∧ c.edge p q = true)) :
    localSend c p r old q = [] := by
  have report (s d : Fin n) (i : Route f) : localReport c p r old q s d i = none := by
    exact ite_eq_right (fun h => off h.2)
  simp [localSend, channelReports, report]

@[simp] theorem localSend_self (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) : localSend c p r old p = [] :=
  localSend_off c p p r old (by simp)

@[simp] theorem port_zero (c : Config n f) (e : Environment n M)
    (old : State n f M) (p q : Fin n) : port c e 0 old p q = [] := by simp [port]

@[simp] theorem port_self (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p : Fin n) : port c e r old p p = [] := by simp [port]

theorem port_missing (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (missing : c.edge p q = false) :
    port c e r old p q = [] := by simp [port, missing]

/-- Includes round zero, self ports and missing edges: the local sender already
enforces all three, independently of the global masking. -/
theorem port_good (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (good : e.good p = true) :
    port c e r old p q = localSend c p r (old p) q := by
  by_cases zero : r = 0
  · simp [zero]
  · by_cases edge : p ≠ q ∧ c.edge p q = true
    · simp [port, zero, edge, good]
    · simp [port, zero, edge, localSend_off c p q r (old p) edge]

@[simp] theorem localNext_self (c : Config n f) (v s : Fin n) (r : Nat)
    (old : LocalState n f M) (incoming : Fin n → List (Packet M)) (i : Route f) :
    localNext c v r old incoming s s i = old s s i := by simp [localNext]

theorem run_self (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (t : Nat) (v s : Fin n) (i : Route f) :
    run c e input t v s s i = initialLocal v (input v) s s i := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [run, step] using ih

/-- A channel's local update depends only on its own old slots and projected
predecessor lists. All other virtual tags are observationally irrelevant. -/
theorem localNext_channel_congr (c : Config n f) (v : Fin n) (r : Nat)
    (old old' : LocalState n f M) (incoming incoming' : Fin n → List (Packet M))
    (s d : Fin n) (slots : ∀ i, old s d i = old' s d i)
    (ports : ∀ p, project s d (incoming p) = project s d (incoming' p)) :
    localNext c v r old incoming s d = localNext c v r old' incoming' s d := by
  funext i
  simp only [localNext, slots, ports]

/-! Actual physical report-copy accounting. The finite sums below count entries
in real lists, including honest forwarding of Byzantine injections. -/

def sumFin {k : Nat} (g : Fin k → Nat) : Nat := ((List.finRange k).map g).sum

private theorem sum_map_add (xs : List α) (g h : α → Nat) :
    (xs.map (fun a => g a + h a)).sum = (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem sum_map_const (xs : List α) (a : Nat) :
    (xs.map (fun _ => a)).sum = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem sumFin_zero (k : Nat) : sumFin (fun _ : Fin k => 0) = 0 := by
  simp [sumFin, sum_map_const]

theorem sumFin_add {k : Nat} (g h : Fin k → Nat) :
    sumFin (fun a => g a + h a) = sumFin g + sumFin h :=
  sum_map_add _ g h

private theorem sumFin_congr {k : Nat} {g h : Fin k → Nat} (eq : ∀ a, g a = h a) :
    sumFin g = sumFin h := congrArg sumFin (funext eq)

theorem sumFin_comm {k l : Nat} (g : Fin k → Fin l → Nat) :
    sumFin (fun a => sumFin (g a)) = sumFin (fun b => sumFin (fun a => g a b)) := by
  have general (xs : List (Fin k)) :
      (xs.map (fun a => sumFin (g a))).sum =
        sumFin (fun b => (xs.map (fun a => g a b)).sum) := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, sumFin_add, ih]
  exact general (List.finRange k)

@[simp] theorem sumFin_const (k a : Nat) : sumFin (fun _ : Fin k => a) = k * a := by
  simp [sumFin, sum_map_const]

private theorem sumFin_single {k : Nat} (i : Fin k) (g : Fin k → Nat) :
    sumFin (fun j => if j = i then g j else 0) = g i := by
  have h := congrArg List.length (flatMap_select (List.finRange k)
    (List.nodup_finRange k) i (List.mem_finRange i)
    (fun j => List.replicate (g j) ()))
  simpa only [sumFin, List.length_flatMap, apply_ite List.length, List.length_replicate,
    List.length_nil] using h

private theorem sumFin_mono {k : Nat} {g h : Fin k → Nat} (le : ∀ a, g a ≤ h a) :
    sumFin g ≤ sumFin h := by
  have general (xs : List (Fin k)) : (xs.map g).sum ≤ (xs.map h).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (le a) ih
  exact general _

private theorem sumFin_except {k : Nat} (i : Fin k) (a : Nat) :
    sumFin (fun j => if i = j then 0 else a) = (k - 1) * a := by
  have add : sumFin (fun j => if i = j then 0 else a) + a = k * a := by
    have singleton := sumFin_single i (fun _ => a)
    have h := sumFin_add (fun j : Fin k => if i = j then 0 else a)
      (fun j => if j = i then a else 0)
    have point (j : Fin k) : (if i = j then 0 else a) + (if j = i then a else 0) = a := by
      by_cases eq : i = j
      · subst j; simp
      · simp [eq, Ne.symm eq]
    rw [sumFin_congr point, sumFin_const, singleton] at h
    exact h.symm
  have pos : 1 ≤ k := by have := i.isLt; omega
  have mul : k * a = (k - 1) * a + a := by
    calc
      k * a = ((k - 1) + 1) * a := by rw [Nat.sub_add_cancel pos]
      _ = (k - 1) * a + a := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The actual real good-sender lists, counted entry by entry. Self ports are
already empty; neither envelope counts nor payload bit sizes appear here. -/
def roundMessages (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : Nat :=
  sumFin fun p => sumFin fun q => if e.good p then (port c e r old p q).length else 0

def messages (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) : Nat → Nat
  | 0 => 0
  | t + 1 => messages c e input t + roundMessages c e (t + 1) (run c e input t)

private theorem honestPort_bad (c : PathTransmission.Config n f)
    (e : PathTransmission.Environment n M) (r : Nat) (old : PathTransmission.State n f M)
    (p q : Fin n) (bad : e.good p = false) :
    PathTransmission.honestPort c e r old p q = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨b, hb, bp, _, _⟩ := (PathTransmission.honestPort_mem c e r old p q a).mp ha
  have good := (PathTransmission.event_spec c e r old b hb).2.2.2.1
  simp [bp, bad] at good

private theorem onPort_total (xs : List (PathTransmission.Event n f M)) :
    sumFin (fun p => sumFin (fun q => (xs.filterMap (PathTransmission.onPort p q)).length)) =
      xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have each (p q : Fin n) :
        ((a :: xs).filterMap (PathTransmission.onPort p q)).length =
          (if a.sender = p ∧ a.receiver = q then 1 else 0) +
          (xs.filterMap (PathTransmission.onPort p q)).length := by
      by_cases h : a.sender = p ∧ a.receiver = q <;> simp [PathTransmission.onPort, h, Nat.add_comm]
    have one (p : Fin n) :
        sumFin (fun q => if a.sender = p ∧ a.receiver = q then 1 else 0) =
          if p = a.sender then 1 else 0 := by
      by_cases eq : p = a.sender
      · subst p
        simpa [eq_comm] using sumFin_single a.receiver (fun _ => 1)
      · simp [Ne.symm eq, eq]
    simp only [each, sumFin_add, one, sumFin_single, ih, List.length_cons]
    omega

/-- A channel event contributes one copy on exactly one physical port. This
length equality also holds for raw routes and duplicated payloads. -/
theorem channel_physical_count (c : PathTransmission.Config n f)
    (e : PathTransmission.Environment n M) (r : Nat) (old : PathTransmission.State n f M) :
    sumFin (fun p => sumFin (fun q => (PathTransmission.honestPort c e r old p q).length)) =
      (PathTransmission.events c e r old).length :=
  onPort_total _

theorem localSend_length (c : Config n f) (p : Fin n) (r : Nat)
    (old : LocalState n f M) (q : Fin n) :
    (localSend c p r old q).length =
      sumFin (fun s => sumFin (fun d => if s = d then 0 else
        (channelReports c p r old q s d).length)) := by
  simp only [localSend, List.length_flatMap, apply_ite List.length, List.length_nil,
    List.length_map, sumFin]

private theorem physical_length (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) :
    (if e.good p then (port c e r old p q).length else 0) =
      sumFin (fun s => sumFin (fun d => if s = d then 0 else
        (PathTransmission.honestPort (c.channel s d) (projectEnvironment e s d) r
          (projectState old s d) p q).length)) := by
  cases hg : e.good p with
  | true =>
    simp only [ite_true, port_good c e r old p q hg, localSend_length]
    apply sumFin_congr
    intro s
    apply sumFin_congr
    intro d
    rw [channelReports_eq_honestPort c e r old p q s d hg]
  | false =>
    have bad (s d : Fin n) := honestPort_bad (c.channel s d)
      (projectEnvironment e s d) r (projectState old s d) p q hg
    simp [bad]

private theorem sumFin_four_comm {k l m h : Nat}
    (g : Fin k → Fin l → Fin m → Fin h → Nat) :
    sumFin (fun p => sumFin (fun q => sumFin (fun s => sumFin (g p q s)))) =
      sumFin (fun s => sumFin (fun d => sumFin (fun p => sumFin (fun q => g p q s d)))) := by
  calc
    _ = sumFin (fun p => sumFin (fun s => sumFin (fun q => sumFin (g p q s)))) :=
      sumFin_congr (fun p => sumFin_comm _)
    _ = sumFin (fun s => sumFin (fun p => sumFin (fun q => sumFin (g p q s)))) :=
      sumFin_comm _
    _ = sumFin (fun s => sumFin (fun p => sumFin (fun d => sumFin (fun q => g p q s d)))) :=
      sumFin_congr (fun s => sumFin_congr (fun p => sumFin_comm _))
    _ = _ := sumFin_congr (fun s => sumFin_comm _)

/-- Exact round count of tagged entries in the real physical lists, decomposed
into the accepted single-channel event counts. No certificate is required. -/
theorem roundMessages_eq_channels (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) :
    roundMessages c e r old =
      sumFin (fun s => sumFin (fun d => if s = d then 0 else
        (PathTransmission.events (c.channel s d) (projectEnvironment e s d) r
          (projectState old s d)).length)) := by
  simp only [roundMessages, physical_length]
  rw [sumFin_four_comm]
  apply sumFin_congr
  intro s
  apply sumFin_congr
  intro d
  by_cases same : s = d
  · simp [same]
  · simp only [same, ite_false]
    exact channel_physical_count _ _ _ _

/-- Actual prefix cost equals the sum of existing PathTransmission.messages
for every distinct ordered virtual channel, with the same boundary index. -/
theorem messages_eq_channels (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (t : Nat) :
    messages c e input t =
      sumFin (fun s => sumFin (fun d => if s = d then 0 else
        PathTransmission.messages (c.channel s d) (projectEnvironment e s d) (input s d) t)) := by
  induction t with
  | zero => simp [messages, PathTransmission.messages]
  | succ t ih =>
    rw [messages, ih, roundMessages_eq_channels, ← sumFin_add]
    apply sumFin_congr
    intro s
    rw [← sumFin_add]
    apply sumFin_congr
    intro d
    by_cases distinct : s = d
    · simp [distinct]
    · simp only [distinct, ite_false, PathTransmission.messages]
      rw [run_project c e input s d distinct t]

/-- Single-window bound for every prefix, including prefixes after the final
hop. Only distinct-pair validity is needed; faulty injections may cause honest
forwarding and those copies are counted. There is no reset or lifetime claim. -/
theorem messages_bound (c : Config n f) (e : Environment n M)
    (input : Fin n → Fin n → Option M) (valid : Valid c) (t : Nat) :
    messages c e input t ≤ n * (n - 1) * (2 * f + 1) * (n - 1) := by
  rw [messages_eq_channels]
  calc
    _ ≤ sumFin (fun s : Fin n => sumFin (fun d => if s = d then 0 else
        (2 * f + 1) * (n - 1))) := by
      apply sumFin_mono
      intro s
      apply sumFin_mono
      intro d
      by_cases distinct : s = d
      · simp [distinct]
      · simp only [distinct, ite_false]
        exact PathTransmission.messages_bound _ _ _ (valid s d distinct) t
    _ = n * (n - 1) * (2 * f + 1) * (n - 1) := by
      simp only [sumFin_except, sumFin_const, Nat.mul_assoc]

/-- Silent source rows and silent bad ports give zero actual traffic, without
route certificates. The presence of arbitrary injections is not assumed away
in messages_bound or messages_eq_channels. -/
theorem silent_messages (c : Config n f) (e : Environment n M)
    (silent : ∀ r p q, e.good p = false → e.faulty r p q = []) (t : Nat) :
    messages c e (fun _ _ => none) t = 0 := by
  rw [messages_eq_channels]
  have channel (s d : Fin n) :
      PathTransmission.messages (c.channel s d) (projectEnvironment e s d) none t = 0 := by
    apply PathTransmission.silent_messages
    intro r p q bad
    change project s d (e.faulty r p q) = []
    rw [silent r p q bad, project_nil]
  simp [channel]

end DistributedAlgorithms.MultiplexedTransmission
