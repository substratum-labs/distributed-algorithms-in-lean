import DistributedAlgorithms.IOA.AsyncBroadcastAckBudget
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private def sendsSearch (e : Edge) : Act Node Edge → Bool
  | .send d (.search _) => decide (d = e)
  | _ => false

private def hearsSearch (e : Edge) : Act Node Edge → Bool
  | .receive d (.search _) => decide (d = e)
  | _ => false

theorem running (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (k : Nat) (i : Node) : (node (r.stateAt k) i).stopped = false := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
    rw [start]; rfl
  | succ k before =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using before
    | some pair =>
      obtain ⟨a,s⟩ := pair
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G a = i
      · subst i
        have taken := owner_step move
        cases a <;> simp only [owner,localStep] at taken before ⊢
        case invoke _ x => exact x.elim
        case internal _ x => exact x.elim
        case stop j => exact (live k j s hit).elim
        case respond => rw [taken.2.2.2.2.2.2]; exact before
        case send e m =>
          cases m with
          | search _ => rw [taken.2.2.2.2]; exact before
          | answer reply =>
            cases reply with
            | nonChild => rw [taken.2.2.2]; exact before
            | childComplete _ => rw [taken.2.2.2.2.2.2.2]; exact before
        case receive e m =>
          cases m with
          | answer reply => rw [taken.2,answerReceived]; split <;> exact before
          | search new =>
            rw [taken.2,searchReceived]
            split
            · exact before
            · split <;> exact before
      · rw [other_node move here]
        exact before

private theorem send_flag_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root value input).step s a t) (e : Edge) :
    (node t (G.source e)).sent e = (sendsSearch e a || (node s (G.source e)).sent e) := by
  by_cases here : owner G a = G.source e
  · have taken := owner_step move
    rw [here] at taken
    cases a <;> simp only [sendsSearch,Bool.false_or] at taken ⊢
    case invoke _ x => exact x.elim
    case internal _ x => exact x.elim
    case stop => rw [taken.2]
    case respond => rw [taken.2.2.2.2.2.2]
    case send d m =>
      cases m with
      | answer answer =>
        cases answer with
        | nonChild => rw [taken.2.2.2]; rfl
        | childComplete _ => rw [taken.2.2.2.2.2.2.2]; rfl
      | search counter =>
        rw [taken.2.2.2.2]
        by_cases equal : d = e
        · subst d; simp
        · simp [equal,Function.update_of_ne (Ne.symm equal)]
    case receive d m =>
      cases m with
      | answer response =>
        rw [taken.2,answerReceived]
        split <;> rfl
      | search counter =>
        rw [taken.2,searchReceived]
        split
        · rfl
        · split <;> rfl
  · rw [other_node move here]
    cases a <;> simp only [sendsSearch,Bool.false_or]
    case send d m =>
      cases m with
      | answer _ => rfl
      | search _ =>
        have off : d ≠ e := fun eq => here (congrArg G.source eq)
        simp [off]

private theorem hear_flag_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root value input).step s a t) (e : Edge)
    (running : (node s (G.target e)).stopped = false) :
    (node t (G.target e)).heard e = (hearsSearch e a || (node s (G.target e)).heard e) := by
  by_cases here : owner G a = G.target e
  · have taken := owner_step move
    rw [here] at taken
    cases a <;> simp only [hearsSearch,Bool.false_or] at taken ⊢
    case invoke _ x => exact x.elim
    case internal _ x => exact x.elim
    case stop => rw [taken.2]
    case respond => rw [taken.2.2.2.2.2.2]
    case send d m =>
      cases m with
      | search _ => rw [taken.2.2.2.2]
      | answer response =>
        cases response with
        | nonChild => rw [taken.2.2.2]
        | childComplete _ => rw [taken.2.2.2.2.2.2.2]
    case receive d m =>
      cases m with
      | answer response =>
        rw [taken.2,answerReceived]
        split <;> rfl
      | search new =>
        rw [taken.2,searchReceived]
        by_cases same : d = e
        · subst d
          cases known : (node s (G.target e)).heard e <;>
            simp [running,known]
          split <;> simp
        · simp only [same,decide_false,Bool.false_or]
          split
          · rfl
          · split <;> simp [Function.update_of_ne (Ne.symm same)]
  · rw [other_node move here]
    cases a <;> simp only [hearsSearch,Bool.false_or]
    case receive d m =>
      cases m with
      | answer _ => rfl
      | search _ =>
        have off : d ≠ e := fun eq => here (congrArg G.target eq)
        simp [off]

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem marked_before (f : Config Node Edge → Bool) (marks : Act Node Edge → Bool)
    (start : f (r.stateAt 0) = false)
    (step : ∀ k a t, r.events.get? k = some (a,t) → f t = (marks a || f (r.stateAt k))) (k : Nat) :
    f (r.stateAt k) = true ↔ ∃ j < k, ∃ a t, r.events.get? j = some (a,t) ∧ marks a = true := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      rw [show r.stateAt (k+1) = r.stateAt k by simp [Path.stateAt,hit],ih]
      constructor
      · rintro ⟨j,lt,a,t,see,mark⟩
        exact ⟨j,by omega,a,t,see,mark⟩
      · rintro ⟨j,lt,a,t,see,mark⟩
        have ne : j ≠ k := by intro same; subst j; rw [hit] at see; contradiction
        exact ⟨j,by omega,a,t,see,mark⟩
    | some pair =>
      obtain ⟨a,t⟩ := pair
      rw [Path.poststate hit,step k a t hit,Bool.or_eq_true,ih]
      constructor
      · rintro (mark | ⟨j,lt,label,s,see,mark⟩)
        · exact ⟨k,by omega,a,t,hit,mark⟩
        · exact ⟨j,by omega,label,s,see,mark⟩
      · rintro ⟨j,lt,label,s,see,mark⟩
        by_cases same : j = k
        · subst j
          rw [hit] at see
          cases see
          exact Or.inl mark
        · exact Or.inr ⟨j,by omega,label,s,see,mark⟩

theorem sent_search_iff (run : r.IsExecution (network G root value input)) (e : Edge) (k : Nat) :
    (node (r.stateAt k) (G.source e)).sent e = true ↔
      ∃ j < k, ∃ m t, r.events.get? j = some (.send e (.search m),t) := by
  have initialNode : node (r.stateAt 0) (G.source e) = initial root value _ := run.1 (.inl (G.source e))
  rw [marked_before _ (sendsSearch e) (by rw [initialNode]; rfl)
    (fun _ _ _ hit => send_flag_step (run.2 _ _ _ hit) e) k]
  constructor
  · rintro ⟨j,before,a,t,hit,mark⟩
    cases a <;> simp only [sendsSearch,Bool.false_eq_true] at mark
    case send d packet =>
      cases packet with
      | answer _ => contradiction
      | search n =>
        have same : d = e := by simpa [sendsSearch] using mark
        subst d
        exact ⟨j,before,n,t,hit⟩
  · rintro ⟨j,before,m,t,hit⟩
    exact ⟨j,before,.send e (.search m),t,hit,by simp [sendsSearch]⟩

theorem heard_search_iff (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (e : Edge) (k : Nat) :
    (node (r.stateAt k) (G.target e)).heard e = true ↔
      ∃ j < k, ∃ m t, r.events.get? j = some (.receive e (.search m),t) := by
  have initialNode : node (r.stateAt 0) (G.target e) = initial root value _ := run.1 (.inl (G.target e))
  rw [marked_before _ (hearsSearch e) (by rw [initialNode]; rfl)
    (fun j _ _ hit => hear_flag_step (run.2 _ _ _ hit) e (running run live j _)) k]
  constructor
  · rintro ⟨j,before,a,t,hit,mark⟩
    cases a <;> simp only [hearsSearch,Bool.false_eq_true] at mark
    case receive d packet =>
      cases packet with
      | answer _ => contradiction
      | search n =>
        have same : d = e := by simpa [hearsSearch] using mark
        subst d
        exact ⟨j,before,n,t,hit⟩
  · rintro ⟨j,before,m,t,hit⟩
    exact ⟨j,before,.receive e (.search m),t,hit,by simp [hearsSearch]⟩

theorem answer_records_reply (run : r.IsExecution (network G root value input)) (live : NoStops r)
    {k : Nat} {wire : Edge} {reply : Reply} {post : Config Node Edge}
    (hit : r.events.get? k = some (.receive wire (.answer reply),post)) :
    ∃ result, (node post (G.target wire)).replies (G.reverse wire) = some result := by
  obtain ⟨before,early,t,answer,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root value input) r wire run hit
  have taken := owner_step (run.2 _ _ _ answer)
  have wasHeard : (node (r.stateAt before) (G.source wire)).heard (G.reverse wire) = true := by
    cases reply with
    | nonChild => exact refusal_has_heard run before _ wire taken.2.2.1
    | childComplete n =>
      have parent : (node (r.stateAt before) (G.source wire)).parent.map G.reverse = some wire :=
        taken.2.2.2.2.1
      cases hp : (node (r.stateAt before) (G.source wire)).parent with
      | none => simp [hp] at parent
      | some port =>
        rw [hp] at parent
        have eq : G.reverse port = wire := Option.some.inj parent
        simpa only [← eq,G.reverse_reverse] using parent_has_heard run before (G.source wire) port hp
  rw [← G.target_reverse] at wasHeard
  obtain ⟨arrived,earlier,m,s,search⟩ :=
    (heard_search_iff run live (G.reverse wire) before).mp wasHeard
  obtain ⟨sent,older,u,enqueued,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root value input) r (G.reverse wire) run search
  have earlierSend := (sent_search_iff run (G.reverse wire) k).mpr
    ⟨sent,older.trans (earlier.trans early),m,u,enqueued⟩
  rw [G.source_reverse] at earlierSend
  have that := owner_step (run.2 _ _ _ hit)
  have state : node post (G.target wire) = answerReceived G wire reply (node (r.stateAt k) (G.target wire)) :=
    that.2
  have stopped := running run live k (G.target wire)
  rw [state]
  cases old : (node (r.stateAt k) (G.target wire)).replies (G.reverse wire) with
  | none => exact ⟨reply,by simp [answerReceived,stopped,earlierSend,old]⟩
  | some saved => exact ⟨saved,by simp [answerReceived,old]⟩

def Completion (G : Wiring Node Edge) (i : Node) : Act Node Edge → Prop
  | .respond j _ => j = i
  | .send e (.answer (.childComplete _)) => G.source e = i
  | _ => False

theorem completion_occurrence (run : r.IsExecution (network G root value input))
    (k : Nat) (i : Node) (done : (node (r.stateAt k) i).completed = true) :
    ∃ j < k, ∃ a t, r.events.get? j = some (a,t) ∧ Completion G i a := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
    rw [start] at done
    contradiction
  | succ k ih =>
    have earlier (old : (node (r.stateAt k) i).completed = true) :
        ∃ j < k+1, ∃ a t, r.events.get? j = some (a,t) ∧ Completion G i a := by
      obtain ⟨j,before,a,t,hit,marks⟩ := ih old
      exact ⟨j,by omega,a,t,hit,marks⟩
    cases hit : r.events.get? k with
    | none => exact earlier (by simpa [Path.stateAt,hit] using done)
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at done
      by_cases here : owner G a = i
      · subst i
        have facts := owner_step move
        cases a <;> simp only [owner,localStep] at facts done ⊢
        case invoke _ x => exact x.elim
        case internal _ x => exact x.elim
        case stop => rw [facts.2] at done; exact earlier done
        case respond => exact ⟨k,by omega,_,_,hit,rfl⟩
        case send e m =>
          cases m with
          | search _ => rw [facts.2.2.2.2] at done; exact earlier done
          | answer reply =>
            cases reply with
            | nonChild => rw [facts.2.2.2] at done; exact earlier done
            | childComplete _ => exact ⟨k,by omega,_,_,hit,rfl⟩
        case receive e m =>
          cases m with
          | answer reply =>
            rw [facts.2,answerReceived] at done
            split at done <;> exact earlier done
          | search payload =>
            rw [facts.2,searchReceived] at done
            split at done
            · exact earlier done
            · split at done <;> exact earlier done
      · rw [other_node move here] at done
        exact earlier done

theorem pending_refusal_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root value input).step s a t) (e : Edge)
    (pending : (node s (G.source e)).refusals e = true)
    (other : a ≠ .send e (.answer .nonChild)) :
    (node t (G.source e)).refusals e = true := by
  by_cases here : owner G a = G.source e
  · have facts := owner_step move
    rw [here] at facts
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | stop => rw [facts.2]; exact pending
    | respond => rw [facts.2.2.2.2.2.2]; exact pending
    | send d m =>
      cases m with
      | search _ => rw [facts.2.2.2.2]; exact pending
      | answer reply =>
        cases reply with
        | childComplete _ => rw [facts.2.2.2.2.2.2.2]; exact pending
        | nonChild =>
          have off : d ≠ e := by
            intro eq; subst d
            exact other rfl
          rw [facts.2.2.2]
          simpa [Function.update_of_ne (Ne.symm off)] using pending
    | receive d m =>
      cases m with
      | answer response => rw [facts.2,answerReceived]; split <;> exact pending
      | search payload =>
        rw [facts.2,searchReceived]
        split
        · exact pending
        · split
          · exact pending
          · by_cases same : e = G.reverse d
            · subst e; simp
            · simpa [Function.update_of_ne same] using pending
  · rw [other_node move here]
    exact pending

theorem pending_refusal_at (run : r.IsExecution (network G root value input)) (e : Edge) {j k : Nat}
    (later : j ≤ k) (pending : (node (r.stateAt j) (G.source e)).refusals e = true)
    (noAnswer : ∀ cut < k, ∀ t, r.events.get? cut ≠ some (.send e (.answer .nonChild),t)) :
    (node (r.stateAt k) (G.source e)).refusals e = true := by
  induction later with
  | refl => exact pending
  | @step cut order ih =>
    have prior := ih (fun n before t => noAnswer n (by omega) t)
    cases hit : r.events.get? cut with
    | none => simpa [Path.stateAt,hit] using prior
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      exact pending_refusal_step move e prior (fun same => by subst a; exact noAnswer cut (by omega) t hit)

theorem completion_unchanged {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root value input).step s a t) (i : Node)
    (other : ¬ Completion G i a) : (node t i).completed = (node s i).completed := by
  by_cases here : owner G a = i
  · subst i
    have facts := owner_step move
    cases a <;> simp only [owner,localStep] at facts ⊢
    case invoke _ x => exact x.elim
    case internal _ x => exact x.elim
    case stop => rw [facts.2]
    case respond => exact (other rfl).elim
    case send e m =>
      cases m with
      | search _ => rw [facts.2.2.2.2]
      | answer reply =>
        cases reply with
        | nonChild => rw [facts.2.2.2]
        | childComplete _ => exact (other rfl).elim
    case receive e m =>
      cases m with
      | answer reply => rw [facts.2,answerReceived]; split <;> rfl
      | search payload =>
        rw [facts.2,searchReceived]
        split
        · rfl
        · split <;> rfl
  · rw [other_node move here]

theorem completion_persists (run : r.IsExecution (network G root value input))
    (i : Node) {j k : Nat} (later : j ≤ k) (done : (node (r.stateAt j) i).completed = true) :
    (node (r.stateAt k) i).completed = true := by
  induction later with
  | refl => exact done
  | @step cut before ind =>
    cases hit : r.events.get? cut with
    | none => simpa [Path.stateAt,hit] using ind
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G a = i
      · subst i
        have facts := owner_step move
        cases a <;> simp only [owner,localStep] at facts ind ⊢
        case invoke _ x => exact x.elim
        case internal _ x => exact x.elim
        case stop => rw [facts.2]; exact ind
        case respond => rw [facts.2.2.2.2.2.2]
        case send e m =>
          cases m with
          | search _ => rw [facts.2.2.2.2]; exact ind
          | answer reply =>
            cases reply with
            | nonChild => rw [facts.2.2.2]; exact ind
            | childComplete _ => rw [facts.2.2.2.2.2.2.2]
        case receive e m =>
          cases m with
          | answer reply =>
            rw [facts.2,answerReceived]
            split <;> exact ind
          | search payload =>
            rw [facts.2,searchReceived]
            split
            · exact ind
            · split <;> exact ind
      · rw [other_node move here]
        exact ind

theorem root_reports_once (run : r.IsExecution (network G root value input))
    {j k : Nat} {a b : Nat} {s t : Config Node Edge}
    (first : r.events.get? j = some (.respond root a,s))
    (second : r.events.get? k = some (.respond root b,t)) : j = k := by
  have noLater {j k : Nat} {a b : Nat} {s t : Config Node Edge} (early : j < k)
      (first : r.events.get? j = some (.respond root a,s))
      (second : r.events.get? k = some (.respond root b,t)) : False := by
    have facts := owner_step (run.2 _ _ _ first)
    have done : (node (r.stateAt (j+1)) root).completed = true := by
      rw [Path.poststate first]
      have record : node s root = {node (r.stateAt j) root with completed := true} := facts.2.2.2.2.2.2
      rw [record]
    have locked := completion_persists run root (Nat.succ_le_of_lt early) done
    have enabled : (node (r.stateAt k) root).completed = false := (owner_step (run.2 _ _ _ second)).2.2.2.1
    rw [locked] at enabled
    contradiction
  rcases lt_trichotomy j k with early | equal | late
  · exact (noLater early first second).elim
  · exact equal
  · exact (noLater late second first).elim

end DistributedAlgorithms.AsyncBroadcastAck
