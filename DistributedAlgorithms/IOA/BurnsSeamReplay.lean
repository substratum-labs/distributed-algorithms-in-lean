import DistributedAlgorithms.IOA.BurnsLineReplay
import Mathlib.Order.Interval.Finset.Nat

namespace DistributedAlgorithms.Burns

open IOA
open PointToPoint (Component)

variable {Node State Message Private : Type} [DecidableEq Node]
variable {P : Protocol State Message Private} {target : Edge Node → Node} {ids : Node → Nat}

def componentNode : Component Node (Edge Node) → Node
  | .inl i => i
  | .inr e => e.1

def actionNode : Act Node Message Private → Node
  | .send e _ | .receive e _ => e.1
  | .invoke i _ | .respond i _ | .internal i _ | .stop i => i

/-- A delivery is the only action whose participants may have different
source indices. A send can still queue messages on any boundary edge. -/
def staysWithin (region : Node → Bool) (target : Edge Node → Node) :
    Act Node Message Private → Prop
  | .receive e _ => region e.1 = region (target e)
  | _ => True

def selectRegion (region : Node → Bool) (s base : Config Node State Message) :
    Config Node State Message :=
  fun c => if region (componentNode c) then s c else base c

private theorem role_within
    {region : Node → Bool} {a : Act Node Message Private} (locality : staysWithin region target a)
    (c : Component Node (Edge Node))
    (present : (PointToPoint.family (endpoints P target ids) c).role a ≠ .absent) :
    region (componentNode c) = region (actionNode a) := by
  rw [PointToPoint.family_role] at present
  cases a <;> cases c <;>
    simp_all [componentNode,actionNode,staysWithin,PointToPoint.role,PointToPoint.control,
      PointToPoint.listener,topology]

private theorem select_region_step {region : Node → Bool} {s t : Config Node State Message}
    {a : Act Node Message Private} (move : (network P target ids).step s a t)
    (locality : staysWithin region target a) (kept : region (actionNode a) = true)
    (base : Config Node State Message) :
    (network P target ids).step (selectRegion region s base) a (selectRegion region t base) := by
  refine ⟨move.1,?_⟩
  intro c
  cases selected : region (componentNode c) with
  | true => simpa [selectRegion,selected] using move.2 c
  | false =>
    have absent : (PointToPoint.family (endpoints P target ids) c).role a = .absent := by
      by_contra present
      have same := role_within locality c present
      simp [kept,selected] at same
    simp [Participates,absent,selectRegion,selected]

private theorem select_region_skip {region : Node → Bool} {s t : Config Node State Message}
    {a : Act Node Message Private} (move : (network P target ids).step s a t)
    (locality : staysWithin region target a) (skipped : region (actionNode a) = false)
    (base : Config Node State Message) :
    selectRegion region s base = selectRegion region t base := by
  funext c
  cases selected : region (componentNode c) with
  | false => simp [selectRegion,selected]
  | true =>
    have absent : (PointToPoint.family (endpoints P target ids) c).role a = .absent := by
      by_contra present
      have same := role_within locality c present
      simp [skipped,selected] at same
    have fixed := move.2 c
    simp only [Participates,absent,ite_true] at fixed
    simpa [selectRegion,selected] using fixed.symm

/-- Extract the steps owned by one region and replay them on any background.
All selected process states and their outgoing queues have the original
start and end values; the background stays fixed. -/
theorem replay_region {region : Node → Bool} {s t : Config Node State Message}
    {trace : List (Act Node Message Private)} (run : Execution (network P target ids) s trace t)
    (locality : ∀ a ∈ trace, staysWithin region target a) (base : Config Node State Message) :
    Execution (network P target ids) (selectRegion region s base)
      (trace.filter (fun a => region (actionNode a))) (selectRegion region t base) := by
  induction run with
  | nil => exact .nil _
  | @cons s u t a trace move run ih =>
    have legal := locality a List.mem_cons_self
    have rest := ih (fun a member => locality a (List.mem_cons_of_mem _ member))
    cases owned : region (actionNode a) with
    | false =>
      simp only [List.filter_cons,owned,Bool.false_eq_true,↓reduceIte]
      exact select_region_skip move legal owned base ▸ rest
    | true =>
      simp only [List.filter_cons,owned,↓reduceIte]
      exact .cons (select_region_step move legal owned base) rest

def avoidsSend (edge : Edge Node) : Act Node Message Private → Prop
  | .send e _ => e ≠ edge
  | _ => True

def avoidsReceive (edge : Edge Node) : Act Node Message Private → Prop
  | .receive e _ => e ≠ edge
  | _ => True

private theorem empty_channel_step {s t : Config Node State Message}
    {a : Act Node Message Private} (move : (network P target ids).step s a t) {edge : Edge Node}
    (empty : queue s edge = []) (silent : avoidsSend edge a) :
    avoidsReceive edge a ∧ queue t edge = [] := by
  have link := move.2 (.inr edge)
  by_cases absent : (PointToPoint.family (endpoints P target ids) (.inr edge)).role a = .absent
  · have fixed : queue t edge = queue s edge := by
      simp [Participates,absent] at link
      exact link
    refine ⟨?_,fixed.trans empty⟩
    cases a <;> try trivial
    case receive e msg =>
      change e ≠ edge
      rintro rfl
      rw [PointToPoint.family_role] at absent
      simp [PointToPoint.role,PointToPoint.control] at absent
  · have step : (PointToPoint.fifo edge).step (queue s edge) a (queue t edge) := by
      simp [Participates,absent] at link
      exact link
    obtain ⟨p,decode,queueStep⟩ := step
    cases a <;> try simp [PointToPoint.port] at decode
    case send e msg =>
      change e ≠ edge at silent
      simp [silent] at decode
    case receive e msg =>
      by_cases eq : e = edge
      · subst e
        simp at decode
        subst p
        have impossible := ReliableFIFO.step_receive queueStep
        rw [empty] at impossible
        cases impossible
      · simp [eq] at decode

/-- On a directed link initially empty at the start of the fragment, an
absence of sends rules out every receipt during the fragment. -/
theorem empty_channel_no_delivery {s t : Config Node State Message}
    {trace : List (Act Node Message Private)} (run : Execution (network P target ids) s trace t)
    {edge : Edge Node} (empty : queue s edge = []) (silent : ∀ a ∈ trace, avoidsSend edge a) :
    (∀ a ∈ trace, avoidsReceive edge a) ∧ queue t edge = [] := by
  induction run with
  | nil => exact ⟨by simp,empty⟩
  | @cons s u t a trace move run ih =>
    obtain ⟨notReceive,stillEmpty⟩ := empty_channel_step move empty (silent a List.mem_cons_self)
    obtain ⟨rest,final⟩ := ih stillEmpty (fun act member => silent act (List.mem_cons_of_mem _ member))
    refine ⟨?_,final⟩
    intro act member
    rcases List.mem_cons.1 member with rfl | later
    · exact notReceive
    · exact rest act later

/-- On a partition whose crossing queues are empty, no crossing sends
suffice to replay either side independently, with unchanged local history. -/
theorem replay_region_of_empty_cut {s t : Config Node State Message}
    {trace : List (Act Node Message Private)} (run : Execution (network P target ids) s trace t)
    (region : Node → Bool)
    (empty : ∀ e, region e.1 ≠ region (target e) → queue s e = [])
    (silent : ∀ e, region e.1 ≠ region (target e) → ∀ a ∈ trace, avoidsSend e a)
    (base : Config Node State Message) :
    Execution (network P target ids) (selectRegion region s base)
      (trace.filter (fun a => region (actionNode a))) (selectRegion region t base) := by
  apply replay_region run _ base
  intro a member
  cases a <;> try trivial
  case receive e msg =>
    by_contra crosses
    have received := (empty_channel_no_delivery run (empty e crosses) (silent e crosses)).1
      (.receive e msg) member
    exact received rfl

private theorem channel_delivery {s : Config Node State Message} {edge : Edge Node}
    {msg : Message} {rest : List Message} (head : queue s edge = msg :: rest) :
    ∃ t, (network P target ids).step s (.receive edge msg) t ∧ queue t edge = rest ∧
      ∀ other, other ≠ edge → queue t other = queue s other := by
  classical
  obtain ⟨next,consume⟩ := P.inputEnabled (node s (target edge)) edge.2.reverse msg
  let t : Config Node State Message
    | .inl i => if i = target edge then next else node s i
    | .inr e => if e = edge then rest else queue s e
  refine ⟨t,⟨?_,?_⟩,by simp [queue,t],?_⟩
  · intro absent
    have here := (familyRole_absent_iff _ _).1 absent (.inr edge)
    rw [PointToPoint.family_role] at here
    simp [PointToPoint.role,PointToPoint.control] at here
  · intro c
    cases c with
    | inl i =>
      unfold Participates
      rw [PointToPoint.family_role]
      by_cases isTarget : i = target edge
      · subst i
        have model : (PointToPoint.family (endpoints P target ids) (.inl (target edge))).step
            (s (.inl (target edge))) (.receive edge msg) (t (.inl (target edge))) := by
          change target edge = target edge ∧
            P.receive (node s (target edge)) edge.2.reverse msg
              (if target edge = target edge then next else node s (target edge))
          simpa using consume
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology] using model
      · simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology,isTarget,
          Ne.symm isTarget,t]
    | inr e =>
      unfold Participates
      rw [PointToPoint.family_role]
      by_cases same : e = edge
      · subst e
        have model : (PointToPoint.fifo edge).step (queue s edge) (.receive edge msg : Act Node Message Private) rest := by
          refine ⟨(.receive,msg),by simp [PointToPoint.port],?_⟩
          exact ⟨rfl,head⟩
        change (if PointToPoint.role (topology target) (.inr edge) (.receive edge msg) = .absent
          then t (.inr edge) = s (.inr edge)
          else (PointToPoint.fifo edge).step (queue s edge) (.receive edge msg) (queue t edge))
        have different : PointToPoint.role (topology target) (.inr edge)
            (.receive edge msg : Act Node Message Private) ≠ .absent := by
          simp [PointToPoint.role,PointToPoint.control]
        have tail : queue t edge = rest := by simp [queue,t]
        simpa only [ite_eq_right different,tail] using model
      · simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,Ne.symm same,t,same]
  · intro other different
    change (if other = edge then rest else queue s other) = queue s other
    simp [different]

def receiptsFrom (edges : List (Edge Node)) : Act Node Message Private → Prop
  | .receive e _ => e ∈ edges
  | _ => False

private theorem append_fragment {S Act : Type} {A : Automaton S Act} {s t u : S}
    {a b : List Act} (first : Execution A s a t) (second : Execution A t b u) :
    Execution A s (a ++ b) u := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

private theorem drain_one {s : Config Node State Message} (edge : Edge Node)
    (packets : List Message) (packets_eq : queue s edge = packets) :
    ∃ t trace, Execution (network P target ids) s trace t ∧
      (∀ a ∈ trace, receiptsFrom [edge] a) ∧ queue t edge = [] ∧
      ∀ other, other ≠ edge → queue t other = queue s other := by
  induction packets generalizing s with
  | nil => exact ⟨s,[],.nil s,by simp,packets_eq,fun _ _ => rfl⟩
  | cons msg rest ih =>
    obtain ⟨mid,move,tail,stays⟩ := channel_delivery (P := P) (target := target) (ids := ids) packets_eq
    obtain ⟨t,trace,exec,receipts,done,unchanged⟩ := ih tail
    refine ⟨t,.receive edge msg :: trace,.cons move exec,?_,done,?_⟩
    · intro a member
      rcases List.mem_cons.1 member with rfl | later
      · exact List.mem_cons_self
      · exact receipts a later
    · intro other h
      exact (unchanged other h).trans (stays other h)

/-- Drain any finite collection of links by delivering only their queued
messages. Input-enabled endpoints allow all these deliveries, with no
new sends and no changes to queues outside the collection. -/
theorem drain_links (s : Config Node State Message) (edges : List (Edge Node)) :
    ∃ t trace, Execution (network P target ids) s trace t ∧
      (∀ a ∈ trace, receiptsFrom edges a) ∧ (∀ e ∈ edges, queue t e = []) ∧
      ∀ e ∉ edges, queue t e = queue s e := by
  induction edges generalizing s with
  | nil => exact ⟨s,[],.nil s,by simp,by simp,fun _ _ => rfl⟩
  | cons edge edges ih =>
    obtain ⟨mid,a,first,receiptsA,emptyEdge,unchangedA⟩ :=
      drain_one (P := P) (target := target) (ids := ids) edge (queue s edge) rfl
    obtain ⟨t,b,second,receiptsB,emptyEdges,unchangedB⟩ := ih mid
    refine ⟨t,a ++ b,append_fragment first second,?_,?_,?_⟩
    · intro act member
      rcases List.mem_append.1 member with here | there
      · have received := receiptsA act here
        cases act <;> simp_all [receiptsFrom]
      · have received := receiptsB act there
        cases act <;> simp_all [receiptsFrom]
    · intro e member
      rcases List.mem_cons.1 member with rfl | later
      · by_cases repeated : e ∈ edges
        · exact emptyEdges e repeated
        · exact (unchangedB e repeated).trans emptyEdge
      · exact emptyEdges e later
    · intro e outside
      have different : e ≠ edge := fun same => outside (same ▸ List.mem_cons_self)
      have later : e ∉ edges := fun member => outside (List.mem_cons_of_mem _ member)
      exact (unchangedB e later).trans (unchangedA e different)

def sentCut {Cut : Type} (label : Edge Node → Cut) : Act Node Message Private → Option Cut
  | .send e _ => some (label e)
  | _ => none

omit [DecidableEq Node] in
private theorem sent_cut_length {Cut : Type} (label : Edge Node → Cut)
    (trace : List (Act Node Message Private)) :
    (trace.filterMap (sentCut label)).length = sends trace := by
  induction trace with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [List.filterMap_cons,sentCut,sends] at ih ⊢ <;> omega

omit [DecidableEq Node] in
/-- Each additional send crosses at most one labeled cut. If the suffix
sends fewer messages than there are candidate cuts, one candidate has no
suffix sends on any of its directed links. -/
theorem some_cut_without_sends {Cut : Type} [DecidableEq Cut] (label : Edge Node → Cut)
    (trace : List (Act Node Message Private)) (cuts : Finset Cut)
    (budget : sends trace < cuts.card) :
    ∃ cut ∈ cuts, ∀ e, label e = cut → ∀ a ∈ trace, avoidsSend e a := by
  let used := (trace.filterMap (sentCut label)).toFinset
  have small : used.card ≤ sends trace :=
    (List.toFinset_card_le _).trans_eq (sent_cut_length label trace)
  have missing : ∃ cut ∈ cuts, cut ∉ used := by
    by_contra! all
    exact (Nat.not_le_of_lt budget) ((Finset.card_le_card all).trans small)
  obtain ⟨cut,allowed,notUsed⟩ := missing
  refine ⟨cut,allowed,?_⟩
  intro e mark a member
  cases a <;> try trivial
  case send d msg =>
    change d ≠ e
    rintro rfl
    apply notUsed
    apply List.mem_toFinset.2
    exact List.mem_filterMap.mpr ⟨.send d msg,member,congrArg some mark⟩

/-- If all edges crossing each candidate partition belong to its label and
are initially empty, a short execution suffix splits at some candidate cut.
The extracted region uses the actual runs of the same endpoints. -/
theorem replay_region_at_unused_cut {Cut : Type} [DecidableEq Cut]
    {s t : Config Node State Message} {trace : List (Act Node Message Private)}
    (run : Execution (network P target ids) s trace t)
    (label : Edge Node → Cut) (cuts : Finset Cut) (region : Cut → Node → Bool)
    (fixed : Edge Node → Prop)
    (fixedQuiet : ∀ e, fixed e → ∀ a ∈ trace, avoidsReceive e a)
    (atCut : ∀ c ∈ cuts, ∀ e, region c e.1 ≠ region c (target e) → fixed e ∨ label e = c)
    (empty : ∀ c ∈ cuts, ∀ e, ¬ fixed e → label e = c → queue s e = [])
    (short : sends trace < cuts.card) :
    ∃ c ∈ cuts, ∀ base, Execution (network P target ids) (selectRegion (region c) s base)
      (trace.filter (fun a => region c (actionNode a))) (selectRegion (region c) t base) := by
  obtain ⟨c,member,silent⟩ := some_cut_without_sends label trace cuts short
  refine ⟨c,member,fun base => replay_region run ?_ base⟩
  intro a event
  cases a <;> try trivial
  case receive e msg =>
    by_contra crosses
    by_cases blocked : fixed e
    · exact fixedQuiet e blocked (.receive e msg) event rfl
    · have marked := (atCut c member e crosses).resolve_left blocked
      exact (empty_channel_no_delivery run (empty c member e blocked marked) (silent e marked)).1
        (.receive e msg) event rfl

/-- The index of an interior link cut is its lower endpoint. Both
directions across the same cut have the same index. -/
def cutIndex {n : Nat} [NeZero n] (e : Edge (Fin n)) : Nat :=
  min e.1.val (ringTarget e).val

private theorem adjacent_inside {n : Nat} [NeZero n] {e : Edge (Fin n)}
    (inside : insideLine e) :
    (ringTarget e).val + 1 = e.1.val ∨ e.1.val + 1 = (ringTarget e).val := by
  obtain ⟨i,d⟩ := e
  have inRing := i.isLt
  cases d with
  | left =>
    left
    change 0 < i.val at inside
    change (i.val + (n-1)) % n + 1 = i.val
    rw [show i.val+(n-1) = (i.val-1)+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  | right =>
    right
    change i.val+1 < n at inside
    exact (Nat.mod_eq_of_lt inside).symm

def betweenCuts {n : Nat} (left right : Nat) (i : Fin n) : Bool :=
  decide (left < i.val ∧ i.val ≤ right)

private theorem interior_crossing {n : Nat} [NeZero n] {e : Edge (Fin n)}
    (inside : insideLine e) {left right : Nat}
    (crosses : betweenCuts left right e.1 ≠ betweenCuts left right (ringTarget e)) :
    cutIndex e = left ∨ cutIndex e = right := by
  have hop := adjacent_inside inside
  by_cases onSource : left < e.1.val ∧ e.1.val ≤ right <;>
    by_cases onTarget : left < (ringTarget e).val ∧ (ringTarget e).val ≤ right <;>
      simp [betweenCuts,onSource,onTarget] at crosses
  all_goals unfold cutIndex; omega

/-- Two old lines of length `2*h` meet at the link between positions
`2*h-1` and `2*h`. Only that seam may have standing messages on interior
links. With fewer than `h` additional sends, extract a replayable region
containing the seam and confined to the two halves next to it. -/
theorem clip_joined_half {h : Nat} [NeZero (2*h*2)] {uid : Fin (2*h*2) → Nat}
    {s t : Config (Fin (2*h*2)) State Message}
    {trace : List (Act (Fin (2*h*2)) Message Private)}
    (run : Execution (network P ringTarget uid) s trace t)
    (openLine : ∀ a ∈ trace, boundaryQuiet insideLine a)
    (drained : ∀ e, insideLine e → cutIndex e ≠ 2*h-1 → queue s e = [])
    (few : sends trace < h) :
    ∃ left right, h-1 ≤ left ∧ left < 2*h-1 ∧ 2*h ≤ right ∧ right < 3*h ∧
      (∀ a ∈ trace, staysWithin (betweenCuts left right) ringTarget a) ∧
      (∀ base, Execution (network P ringTarget uid) (selectRegion (betweenCuts left right) s base)
        (trace.filter (fun a => betweenCuts left right (actionNode a)))
        (selectRegion (betweenCuts left right) t base)) := by
  obtain ⟨left,inLeft,quietLeft⟩ := some_cut_without_sends cutIndex trace (Finset.Ico (h-1) (2*h-1))
    (by rw [Nat.card_Ico]; omega)
  obtain ⟨right,inRight,quietRight⟩ := some_cut_without_sends cutIndex trace (Finset.Ico (2*h) (3*h))
    (by rw [Nat.card_Ico]; omega)
  obtain ⟨leftLo,leftHi⟩ := Finset.mem_Ico.mp inLeft
  obtain ⟨rightLo,rightHi⟩ := Finset.mem_Ico.mp inRight
  have localFragment : ∀ a ∈ trace, staysWithin (betweenCuts left right) ringTarget a := by
    intro a event
    cases a <;> try trivial
    case receive e msg =>
      by_contra crosses
      have inside : insideLine e := openLine (.receive e msg) event
      have labels := interior_crossing inside crosses
      have different : cutIndex e ≠ 2*h-1 := by omega
      have noSends : ∀ a ∈ trace, avoidsSend e a := by
        rcases labels with l | r
        · exact quietLeft e l
        · exact quietRight e r
      exact (empty_channel_no_delivery run (drained e inside different) noSends).1
        (.receive e msg) event rfl
  exact ⟨left,right,leftLo,leftHi,rightLo,rightHi,localFragment,replay_region run localFragment⟩

/-- Prepare to open one seam by draining every other interior link. The
seam and the wraparound queues keep exactly their existing contents. -/
theorem prepare_joined_half {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (s : Config (Fin n) State Message) (seam : Nat) :
    ∃ t trace, Execution (network P ringTarget uid) s trace t ∧ sends trace = 0 ∧
      (∀ a ∈ trace, boundaryQuiet insideLine a) ∧
      (∀ e, insideLine e → cutIndex e ≠ seam → queue t e = []) ∧
      ∀ e, cutIndex e = seam ∨ ¬ insideLine e → queue t e = queue s e := by
  classical
  let all : List (Edge (Fin n)) := (List.ofFn (fun i : Fin n => (i,HS.Side.left))) ++
    (List.ofFn (fun i : Fin n => (i,HS.Side.right)))
  have allEdges (e : Edge (Fin n)) : e ∈ all := by
    obtain ⟨i,d⟩ := e
    cases d
    · exact List.mem_append.2 (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · exact List.mem_append.2 (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  let chosen := all.filter (fun e => decide (insideLine e ∧ cutIndex e ≠ seam))
  have membership (e : Edge (Fin n)) : e ∈ chosen ↔ insideLine e ∧ cutIndex e ≠ seam := by
    simp [chosen,allEdges]
  obtain ⟨t,trace,run,allowed,empty,untouched⟩ :=
    drain_links (P := P) (target := ringTarget) (ids := uid) s chosen
  refine ⟨t,trace,run,?_,?_,?_,?_⟩
  · by_contra someSend
    have pos : 0 < sends trace := Nat.pos_of_ne_zero someSend
    obtain ⟨a,event,sent⟩ := List.countP_pos_iff.mp pos
    have received := allowed a event
    cases a <;> contradiction
  · intro a event
    have received := allowed a event
    cases a <;> try contradiction
    case receive e msg => exact ((membership e).1 received).1
  · intro e inside different
    exact empty e ((membership e).2 ⟨inside,different⟩)
  · intro e excluded
    apply untouched e
    intro member
    obtain ⟨inside,different⟩ := (membership e).1 member
    exact excluded.elim different (fun outside => outside inside)

/-- Recombine two extracted regions from a common baseline on the same
network, when their owned states and queues are disjoint. -/
theorem concatenate_disjoint_regions {s t u : Config Node State Message}
    {first second : List (Act Node Message Private)} {left right : Node → Bool}
    (runL : Execution (network P target ids) s first t)
    (runR : Execution (network P target ids) s second u)
    (allowedL : ∀ a ∈ first, staysWithin left target a)
    (allowedR : ∀ a ∈ second, staysWithin right target a)
    (disjoint : ∀ i, right i = true → left i = false) :
    Execution (network P target ids) s
      (first.filter (fun a => left (actionNode a)) ++ second.filter (fun a => right (actionNode a)))
      (selectRegion right u (selectRegion left t s)) := by
  let mid := selectRegion left t s
  have startL : selectRegion left s s = s := by
    funext c
    simp [selectRegion]
  have startR : selectRegion right s mid = mid := by
    funext c
    cases active : right (componentNode c) with
    | false => simp [selectRegion,active]
    | true => simp [selectRegion,mid,active,disjoint _ active]
  have replayL := replay_region runL allowedL s
  have replayR := replay_region runR allowedR mid
  rw [startL] at replayL
  rw [startR] at replayR
  exact append_fragment replayL replayR

/-- Rewiring a delayed edge preserves a finite failure-free trace whenever
the receiver of every actual delivery is unchanged. -/
theorem rewire_fragment {newTarget : Edge Node → Node} {newIDs : Node → Nat}
    {s t : Config Node State Message} {trace : List (Act Node Message Private)}
    (run : Execution (network P target ids) s trace t)
    (allowed : ∀ a ∈ trace, boundaryQuiet (fun e => newTarget e = target e) a) :
    Execution (network P newTarget newIDs) s trace t := by
  have replay := replay_execution (f := id) (target' := newTarget) (ids' := newIDs)
    Function.injective_id (fun _ same => same) run allowed s
  have identity (u base : Config Node State Message) : overlay id u base = u := by
    funext c
    cases c
    case inl i => exact overlay_image (f := id) Function.injective_id u base (.inl i)
    case inr e => exact overlay_image (f := id) Function.injective_id u base (.inr e)
  have actions : (mapAction id : Act Node Message Private → _) = id := by
    funext a
    cases a <;> rfl
  simpa only [identity,actions,List.map_id] using replay

/-- Starting at a prescribed initialized prefix of a bounded open line,
take a suffix of maximal additional send cost and drain its interior. No
further suffix that keeps the outer cut closed can make a new send. -/
theorem saturate_after_prefix {n : Nat} [NeZero n] {uid : Fin n → Nat} {cap : Nat}
    {s base : Config (Fin n) State Message} {prefixTrace : List (Act (Fin n) Message Private)}
    (initial : (network P ringTarget uid).initial s)
    (prefixRun : Execution (network P ringTarget uid) s prefixTrace base)
    (prefixLocal : ∀ a ∈ prefixTrace, boundaryQuiet insideLine a)
    (bounded : ¬ LineCost P uid cap) :
    ∃ (t : Config (Fin n) State Message) (a : List (Act (Fin n) Message Private)),
      Execution (network P ringTarget uid) base a t ∧ (∀ event ∈ a, boundaryQuiet insideLine event) ∧
      sends prefixTrace + sends a < cap ∧ (∀ e, insideLine e → queue t e = []) ∧
      ∀ {u b}, Execution (network P ringTarget uid) t b u →
        (∀ event ∈ b, boundaryQuiet insideLine event) → sends b = 0 := by
  classical
  let possible (cost : Nat) := ∃ t a, Execution (network P ringTarget uid) base a t ∧
    (∀ e ∈ a, boundaryQuiet insideLine e) ∧ cost ≤ sends a
  have missing : ∃ c, ¬ possible c := by
    refine ⟨cap,?_⟩
    rintro ⟨t,a,run,allowed,cost⟩
    apply bounded
    refine ⟨s,t,prefixTrace ++ a,initial,append_fragment prefixRun run,?_,?_⟩
    · intro e member
      exact (List.mem_append.mp member).elim (prefixLocal e) (allowed e)
    · rw [sends_append]
      omega
  let limit := Nat.find missing
  have rejected : ¬ possible limit := Nat.find_spec missing
  have positive : 0 < limit := by
    by_contra! zero
    have eq : limit = 0 := by omega
    exact rejected ⟨base,[],.nil base,by simp,by change limit ≤ 0; omega⟩
  have optimal : possible (limit-1) := by
    by_contra no
    exact Nat.find_min missing (by omega : limit-1 < limit) no
  obtain ⟨mid,a,run,legal,cost⟩ := optimal
  obtain ⟨t,d,drain,noSend,drainAllowed,empty,_⟩ :=
    prepare_joined_half (P := P) (uid := uid) mid n
  have emptyInterior (e : Edge (Fin n)) (inside : insideLine e) : queue t e = [] := by
    apply empty e inside
    exact Nat.ne_of_lt ((min_le_left _ _).trans_lt e.1.isLt)
  have together : Execution (network P ringTarget uid) base (a++d) t := append_fragment run drain
  have allowed : ∀ event ∈ a++d, boundaryQuiet insideLine event := by
    intro event member
    exact (List.mem_append.mp member).elim (legal event) (drainAllowed event)
  have unchanged : sends (a++d) = sends a := by rw [sends_append,noSend,Nat.add_zero]
  have short : sends prefixTrace + sends (a++d) < cap := by
    by_contra! enough
    apply bounded
    refine ⟨s,t,prefixTrace ++ (a++d),initial,append_fragment prefixRun together,?_,?_⟩
    · intro e member
      exact (List.mem_append.mp member).elim (prefixLocal e) (allowed e)
    · rwa [sends_append]
  refine ⟨t,a++d,together,allowed,short,emptyInterior,?_⟩
  intro u b extension legalB
  by_contra spends
  apply rejected
  refine ⟨u,(a++d)++b,append_fragment together extension,?_,?_⟩
  · intro event member
    exact (List.mem_append.mp member).elim (allowed event) (legalB event)
  · rw [sends_append,unchanged]
    omega

/-- A bounded open line has an initialized prefix of maximal send cost with
empty interior queues. Its prefix retains the given lower-bound witness. -/
theorem saturated_open_line {n : Nat} [NeZero n] {uid : Fin n → Nat} {low cap : Nat}
    (witness : LineCost P uid low) (bounded : ¬ LineCost P uid cap) :
    ∃ (s t : Config (Fin n) State Message) (a : List (Act (Fin n) Message Private)),
      (network P ringTarget uid).initial s ∧ Execution (network P ringTarget uid) s a t ∧
      (∀ event ∈ a, boundaryQuiet insideLine event) ∧ low ≤ sends a ∧
      (∀ e, insideLine e → queue t e = []) ∧
      ∀ {u b}, Execution (network P ringTarget uid) t b u →
        (∀ event ∈ b, boundaryQuiet insideLine event) → sends b = 0 := by
  obtain ⟨s,mid,a,initial,first,firstLocal,cost⟩ := witness
  obtain ⟨t,b,second,secondLocal,_,drained,done⟩ := saturate_after_prefix initial first firstLocal bounded
  refine ⟨s,t,a++b,initial,append_fragment first second,?_,?_,drained,fun run legal => done run legal⟩
  · intro event member
    exact (List.mem_append.mp member).elim (firstLocal event) (secondLocal event)
  · rw [sends_append]
    omega

/-- When the joined line cannot add half a line's width in new sends, it
has a continuation from the chosen baseline whose seam region can be
replayed separately. All interior queues are then empty, and the joined
open line admits no further sends while its outer cut stays closed. -/
theorem bounded_join_isolates_seam {h baselineCost : Nat} [NeZero (2*h*2)]
    {uid : Fin (2*h*2) → Nat} {s base : Config (Fin (2*h*2)) State Message}
    {prefixTrace : List (Act (Fin (2*h*2)) Message Private)}
    (initial : (network P ringTarget uid).initial s)
    (prefixRun : Execution (network P ringTarget uid) s prefixTrace base)
    (prefixLocal : ∀ a ∈ prefixTrace, boundaryQuiet insideLine a)
    (enough : baselineCost ≤ sends prefixTrace)
    (drained : ∀ e, insideLine e → cutIndex e ≠ 2*h-1 → queue base e = [])
    (bounded : ¬ LineCost P uid (baselineCost+h)) :
    ∃ (t : Config (Fin (2*h*2)) State Message) (trace : List (Act (Fin (2*h*2)) Message Private))
        (left right : Nat),
      Execution (network P ringTarget uid) base trace t ∧
      (∀ a ∈ trace, boundaryQuiet insideLine a) ∧ sends trace < h ∧
      h-1 ≤ left ∧ left < 2*h-1 ∧ 2*h ≤ right ∧ right < 3*h ∧
      (∀ a ∈ trace, staysWithin (betweenCuts left right) ringTarget a) ∧
      (∀ b, Execution (network P ringTarget uid) (selectRegion (betweenCuts left right) base b)
        (trace.filter (fun a => betweenCuts left right (actionNode a)))
        (selectRegion (betweenCuts left right) t b)) ∧
      (∀ e, insideLine e → queue t e = []) ∧
      ∀ {u b}, Execution (network P ringTarget uid) t b u →
        (∀ event ∈ b, boundaryQuiet insideLine event) → sends b = 0 := by
  obtain ⟨t,trace,run,allowed,total,empty,noMore⟩ :=
    saturate_after_prefix initial prefixRun prefixLocal bounded
  have few : sends trace < h := by omega
  obtain ⟨left,right,leftLo,leftHi,rightLo,rightHi,locality,replay⟩ :=
    clip_joined_half run allowed drained few
  exact ⟨t,trace,left,right,run,allowed,few,leftLo,leftHi,rightLo,rightHi,locality,replay,empty,
    fun extension legal => noMore extension legal⟩

section FourNodeCheck

private def idleReceiver : Protocol Unit Nat Empty where
  initial _ _ := True
  initialized _ := ⟨(),trivial⟩
  send _ _ _ _ := True
  receive _ _ _ _ := True
  inputEnabled _ _ _ := ⟨(),trivial⟩
  internal _ impossible _ := impossible.elim
  announce _ _ := False

private def beforeDrain : Config (Fin 4) Unit Nat
  | .inl _ => ()
  | .inr e => if e = (1,.right) then [7] else if e = (0,.right) ∨ e = (3,.right) then [9] else []

/-- The standing seam message can be delivered at zero additional send
cost. The original interior packet is drained and the wrap packet remains. -/
theorem clipped_zero_send_example :
    ∃ mid after, queue mid (0,.right) = [] ∧ queue mid (3,.right) = [9] ∧
      Execution (network idleReceiver ringTarget (fun i : Fin 4 => i.val))
        mid [.receive (1,.right) 7] after ∧
      (∀ base, Execution (network idleReceiver ringTarget (fun i : Fin 4 => i.val))
        (selectRegion (betweenCuts 0 2) mid base) [.receive (1,.right) 7]
        (selectRegion (betweenCuts 0 2) after base)) := by
  obtain ⟨mid,_,_,_,_,drained,untouched⟩ :=
    prepare_joined_half (P := idleReceiver) (uid := fun i : Fin 4 => i.val) beforeDrain 1
  have seam : queue mid (1,.right) = [7] := (untouched _ (Or.inl rfl)).trans rfl
  obtain ⟨after,move,_,_⟩ := channel_delivery
    (P := idleReceiver) (target := ringTarget) (ids := fun i : Fin 4 => i.val) (rest := []) seam
  let fragment : Execution (network idleReceiver ringTarget (fun i : Fin 4 => i.val))
      mid [.receive (1,.right) 7] after := .cons move (.nil after)
  obtain ⟨left,right,leftLo,leftHi,rightLo,rightHi,_,replay⟩ :=
    clip_joined_half (h := 1) fragment
      (by
        intro a occurs
        simp only [List.mem_singleton] at occurs
        subst a
        change 2 < 4
        decide)
      drained (by decide)
  have leftV : left = 0 := by omega
  have rightV : right = 2 := by omega
  subst left
  subst right
  refine ⟨mid,after,drained _ (by change 1 < 4; decide) (by decide),?_,fragment,?_⟩
  · exact (untouched _ (Or.inr (by change ¬ 4 < 4; decide))).trans rfl
  · exact replay

end FourNodeCheck

end DistributedAlgorithms.Burns
