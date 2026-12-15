import DistributedAlgorithms.SynchronousIO

namespace DistributedAlgorithms.SynchronousRandom

open DistributedAlgorithms.SynchronousIO

/-!
A synchronous randomized execution uses `SynchronousIO.Protocol` with each process’s
random samples supplied by `SynchronousIO.Schedule`.

* A `Schedule n R` is a realized random tape conditioning on each node's local random choices;
  any probability law over tapes is kept separate.
* `Protocol.prepare` is the state-dependent local sampling step executed before sending, so a
  fresh sample at round `t` may affect deliveries in the same round `t`.
* `Protocol.send` and `Protocol.update` are deterministic given the prepared states and
  sender-indexed inbox.
-/

/-- The four observable stages of a single synchronous randomized round: the boundary
configuration entering the round, the post-sample (`prepare`) configuration after consuming
that round's local random choices, the reliable directed deliveries sent from those sampled
states in the same round, and the resulting next boundary configuration. -/
structure RoundTrace (n : Nat) (S M : Type) where
  boundary : Fin n → S
  sampled : Fin n → S
  deliveries : Fin n → Fin n → Option M
  next : Fin n → S

/-- Observe the four stages of round `t` in the actual `SynchronousIO.run` conditioned on the
realized random tape `tape`. -/
def observeRound {n : Nat} {I R S M O : Type} (p : Protocol n I R S M O)
    (input : Fin n → I) (tape : Schedule n R) (t : Nat) : RoundTrace n S M where
  boundary := run p input tape t
  sampled := prepared p (tape t) (run p input tape t)
  deliveries := delivery p (tape t) (run p input tape t)
  next := round p (tape t) (run p input tape t)

@[simp] theorem observeRound_boundary {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I) (tape : Schedule n R) (t : Nat) :
    (observeRound p input tape t).boundary = run p input tape t := rfl

@[simp] theorem observeRound_sampled {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I) (tape : Schedule n R) (t : Nat) :
    (observeRound p input tape t).sampled = prepared p (tape t) (run p input tape t) := rfl

@[simp] theorem observeRound_deliveries {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I) (tape : Schedule n R) (t : Nat) :
    (observeRound p input tape t).deliveries = delivery p (tape t) (run p input tape t) := rfl

/-- The `next` stage of round `t` equals the actual `SynchronousIO.run` at boundary `t + 1`. -/
@[simp] theorem observeRound_next {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I) (tape : Schedule n R) (t : Nat) :
    (observeRound p input tape t).next = run p input tape (t + 1) := rfl

/-- A node's sampled (prepared) state in round `t` depends only on all tape slices strictly
before `t` and that node's own current sample in round `t`. -/
theorem sampled_eq_of_node_sample {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I)
    (left right : Schedule n R) (t : Nat) (v : Fin n)
    (earlier : ∀ k < t, left k = right k)
    (sameSample : left t v = right t v) :
    (observeRound p input left t).sampled v =
      (observeRound p input right t).sampled v := by
  have hrun : run p input left t = run p input right t :=
    run_eq_of_schedule_prefix p input left right t earlier
  change p.prepare v (run p input left t v) (left t v) =
    p.prepare v (run p input right t v) (right t v)
  rw [hrun, sameSample]

/-- The message delivered from `sender` to `recipient` in round `t` depends only on all
earlier tape slices (`k < t`) and the current sample at `sender`, regardless of all other
nodes' current samples or any later tape slices. -/
theorem delivery_eq_of_sender_sample {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I)
    (left right : Schedule n R) (t : Nat) (sender recipient : Fin n)
    (earlier : ∀ k < t, left k = right k)
    (sameSample : left t sender = right t sender) :
    (observeRound p input left t).deliveries sender recipient =
      (observeRound p input right t).deliveries sender recipient := by
  have hsampled :
      (observeRound p input left t).sampled sender =
        (observeRound p input right t).sampled sender :=
    sampled_eq_of_node_sample p input left right t sender earlier sameSample
  change (if p.edge sender recipient then
      p.send sender ((observeRound p input left t).sampled sender) recipient
    else none) =
    (if p.edge sender recipient then
      p.send sender ((observeRound p input right t).sampled sender) recipient
    else none)
  rw [hsampled]

/-- All four stages of `observeRound` at round `t` depend only on the tape prefix through
round `t` inclusive. -/
theorem observeRound_eq_of_tape_prefix {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I)
    (left right : Schedule n R) (t : Nat)
    (agree : ∀ k ≤ t, left k = right k) :
    observeRound p input left t = observeRound p input right t := by
  have hboundary : run p input left t = run p input right t :=
    run_eq_of_schedule_prefix p input left right t (fun k hk => agree k (Nat.le_of_lt hk))
  have hcurr : left t = right t := agree t (Nat.le_refl t)
  unfold observeRound
  rw [hboundary, hcurr]

/-- One-step local-update congruence: at any boundary configurations and sample slices,
node `v`'s updated state depends only on its own prepared state and its actual inbox. -/
theorem step_eq_of_prepared_and_inbox {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (env₁ env₂ : Fin n → R) (s₁ s₂ : Fin n → S) (v : Fin n)
    (samePrepared : prepared p env₁ s₁ v = prepared p env₂ s₂ v)
    (sameInbox : ∀ u : Fin n, delivery p env₁ s₁ u v = delivery p env₂ s₂ u v) :
    step p env₁ s₁ v = step p env₂ s₂ v := by
  have hinbox : (fun u => delivery p env₁ s₁ u v) = (fun u => delivery p env₂ s₂ u v) :=
    funext sameInbox
  unfold step
  rw [samePrepared, hinbox]

/-- Local-update congruence for observed rounds: across any two runs and round indices, if
node `v` has the same own prepared (`sampled`) state and the same actual sender-indexed
inbox, then `v` transitions to the same `next` state, even when other nodes have different
inputs, histories, or current samples. -/
theorem next_eq_of_sampled_and_inbox {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O)
    (input₁ input₂ : Fin n → I) (tape₁ tape₂ : Schedule n R) (t₁ t₂ : Nat) (v : Fin n)
    (sameSampled :
      (observeRound p input₁ tape₁ t₁).sampled v =
        (observeRound p input₂ tape₂ t₂).sampled v)
    (sameInbox :
      ∀ u : Fin n,
        (observeRound p input₁ tape₁ t₁).deliveries u v =
          (observeRound p input₂ tape₂ t₂).deliveries u v) :
    (observeRound p input₁ tape₁ t₁).next v =
      (observeRound p input₂ tape₂ t₂).next v :=
  step_eq_of_prepared_and_inbox p (tape₁ t₁) (tape₂ t₂)
    (run p input₁ tape₁ t₁) (run p input₂ tape₂ t₂) v sameSampled sameInbox

/-- Node `v`'s next state in round `t` depends only on earlier tape slices (`k < t`), `v`'s own
current sample, and the current samples of incoming neighbors `u` with `p.edge u v = true`,
regardless of all other nodes' current samples. -/
theorem next_eq_of_inNeighbors_samples {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I)
    (left right : Schedule n R) (t : Nat) (v : Fin n)
    (earlier : ∀ k < t, left k = right k)
    (sameOwnSample : left t v = right t v)
    (sameInNeighbors : ∀ u : Fin n, p.edge u v = true → left t u = right t u) :
    (observeRound p input left t).next v =
      (observeRound p input right t).next v := by
  apply next_eq_of_sampled_and_inbox p input input left right t t v
  · exact sampled_eq_of_node_sample p input left right t v earlier sameOwnSample
  · intro u
    cases hedge : p.edge u v with
    | true =>
      exact delivery_eq_of_sender_sample p input left right t u v earlier
        (sameInNeighbors u hedge)
    | false =>
      simp [observeRound_deliveries, delivery, hedge]

end DistributedAlgorithms.SynchronousRandom
