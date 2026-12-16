# Chapter 21 · Agreement with network process failures

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Termination assumptions, randomization and failure information change what consensus can guarantee.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/21"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 85 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[21.1 · The crash-prone asynchronous network](#section-21-1) · [21.2 · Direct FLP impossibility](#section-21-2) · [21.3 · Ben-Or randomized consensus](#section-21-3) · [21.4 · Consensus with failure detectors](#section-21-4) · [21.5 · Asynchronous k-set agreement](#section-21-5) · [21.6 · Asynchronous approximate agreement](#section-21-6) · [21.7 · Decision tasks and one-crash computability](#section-21-7) · [21.8 · Bibliographic notes](#section-21-8)

<a id="section-21-1"></a>

## 21.1 · The crash-prone asynchronous network

Each process starts from its own binary input. A step receives a pending message or an empty receive and then deterministically updates local state, appends a finite list of outgoing messages, and may decide. A sender and send index name each occurrence, so two equal packets remain distinguishable to the scheduler. The transition sees the sender and payload. Delivery can reorder messages. A process is correct if it takes infinitely many steps, and every message sent to a correct process must arrive even if its sender stops. Process fairness alone permits a scheduler to ignore a pending packet forever. [Commute steps by distinct actors](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L130) [Deliver each occurrence at most once](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L360) [Deliver to a correct recipient](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L375) [Extend a run while omitting one process](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L583)

For reliable broadcast, an origin pairs its identity with a fresh sequence number. A process learns the packet from its own application request or the first physical receive for that tag, then forwards it one FIFO port at a time. Only after all sends does the process deliver to its application. A crash can interrupt a relay. Packets already enqueued remain in the channels. FIFO fairness takes each queued occurrence to a correct recipient, and fair local service completes the recipient’s relay. Every delivery has a prior broadcast and each recipient delivers a tag at most once. A correct origin reaches every correct recipient. Delivery by a process that later crashes still guarantees delivery by every correct process. The broadcast interface permits reordering across distinct tags. [Check each FIFO port](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L79) · [Serve a queued occurrence](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L701) · [Read the reliable broadcast theorem](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L816) · [Chandra and Toueg (1996), §4 and Figure 4](https://courses.csail.mit.edu/6.852/08/papers/CT96-JACM.pdf)

<a id="section-21-2"></a>

## 21.2 · Direct FLP impossibility

Uniform agreement excludes two decision values in a single reachable history. Nontriviality requires both outputs to be possible across executions. For at least two processes, the direct proof constructs a legal infinite run with at most one stopped process and no decision by any process. If a fair omission extension already fails progress, it supplies the counterexample. Otherwise an input chain yields a bivalent initial state. Every enabled event can be serviced in a finite block whose endpoint is still bivalent. At a critical change in valency, distinct actors commute. When the actors coincide, replay a deciding continuation that omits that actor, using the same old message occurrences. Cofinal requests for empty receives and individual deliveries keep every process active and ensure reliable delivery in the resulting bivalent run. [Find a bivalent initial configuration](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L801) [Replay in the same-actor case](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L880) [Build the fair bivalent execution](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L958) [Read the direct FLP theorem](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L990)

Chapter 12 uses a related valency argument for shared-memory schedules. Chapter 17 compiles a FIFO protocol with separate send and receive operations into single-writer, single-reader registers and transfers the shared-memory impossibility. Its progress condition quantifies over cofinally scheduled actors. The direct network theorem records named receives and proves per-occurrence reliability in the explicit witness. With termination, unanimity implies both possible outputs by considering the two unanimous input assignments. See [Fischer, Lynch and Paterson (1985), §§2–3](https://groups.csail.mit.edu/tds/papers/Lynch/jacm85.pdf).

<a id="section-21-3"></a>

## 21.3 · Ben-Or randomized consensus

Each round broadcasts the local estimate, then waits for n − f distinct reports. A strict majority of the full population justifies a value proposal. Otherwise the process broadcasts an abstention. A second wait collects n − f proposals. A process decides after seeing more than f proposals for a value, adopts a value on seeing even one proposal, and tosses a private coin when all received proposals abstain. Processes continue helping after their first decision. A process may stop partway through a round, including partway through a broadcast. The timed history records broadcasts and per-recipient receipts separately. Fairness guarantees delivery between correct processes. Rounds can overlap. [Agreement across rounds](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L177) · [Validity on every coin tape](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L195) · [Progress under reliable delivery](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L227)

For the full n > 2f range against a scheduler that sees past coin outcomes, the proof uses two rounds. It identifies a target before each relevant toss and allows the target to change if the second round has already begun to complete. A trial starts with a pair whose coins have yet to be requested. If all its requested coins match, the estimate locks and every correct process decides. The first mismatch starts a fresh trial. At most 2n distinct process-round pairs can request coins in a trial. After k trials the probability that all k ever fail is bounded by (1 − 2⁻²ⁿ)ᵏ. The tail counts failed trials, with no bound on delivery time. [Two-round alignment](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L306) · [Geometric tail](../DistributedAlgorithms/IOA/AsyncBenOrProbability.lean#L206) · [Almost-sure consensus](../DistributedAlgorithms/IOA/AsyncBenOrTermination.lean#L281)

The protocol follows [Ben-Or (1983), §3, Protocol A](https://doi.org/10.1145/800221.806707) and uses the two-round strong-adversary argument of [Aguilera and Toueg (2012), §5](https://doi.org/10.1007/s00446-012-0162-z). The independent bits model uses a probability space of infinite binary tapes. A fair scheduler chooses at most one coin request per tick using its observed prefix before the next bit is revealed. At ticks without a toss, revealing an unused independent bit permits extra scheduler randomness.

<a id="section-21-4"></a>

## 21.4 · Consensus with failure detectors

A failure detector supplies a local suspicion history. Completeness asks whether crashes are eventually and permanently suspected. Accuracy asks which processes are protected from false suspicion and whether that protection is immediate or eventual. These are separate requirements. In a finite crash-stop population, eventually only correct processes remain alive. For each eventual accuracy property, checking all then-live processes is equivalent to checking correct processes after a suitable cutoff.

Termination of the rotating-coordinator construction assumes fair execution, strong completeness, eventual weak accuracy, and a strict majority of correct processes. A coordinator selects the estimate with the largest adoption stamp in its input quorum. A participant can acknowledge and adopt the proposal, or reject it on suspicion. If a whole reply quorum acknowledges, the value is locked. Every later input quorum intersects the locking quorum, and the stamp ordering forces later proposals to keep the locked value. Agreement and validity follow from message provenance, stamps, and quorum intersection in every legal execution. They hold independently of the four progress assumptions.

If no correct process has decided, correct actors leave each round. A dead coordinator is eventually suspected, while a correct coordinator receives estimates and replies from a majority. After accuracy stabilizes, rotation reaches a correct coordinator that receives only acknowledgments. The decision broadcast then reaches every correct process. See [Chandra–Toueg (1996), §§2.3 and 6.2](https://courses.csail.mit.edu/6.852/08/papers/CT96-JACM.pdf). [Read the lock argument](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L436) [Read the round-progress proof](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L605) [Read the complete theorem](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L717)

The timed history records per-recipient proposal sends and the actual receive times for the selected quorums. A coordinator that crashes can send a proposal to only some recipients. The history accepts any strict majority of available tagged messages rather than recording the order in which an implementation chooses its waiting set. Decision notices use an abstract reliable-broadcast service with origin, per-round integrity and eventual delivery to correct processes. Ordinary messages use asynchronous point-to-point delivery. A process can stop doing round work after its first decision. A coordinator can enter another round after initiating reliable broadcast while its own delivery is pending. An acknowledgment updates the estimate and its stamp together. The coordinator keeps its selected proposal separate from that local estimate until adoption.

Lynch’s perfect-detector algorithm tracks known input values and known crashes. A process broadcasts its current pair. Matching pairs add the sender as a ratifier. Learning a new value or a crash changes the pair and invalidates earlier ratifications. A process decides on the input value at the smallest known index after every port is either ratified or known stopped. At the first decision, the processes outside the stopped set have all held the deciding pair. Their vectors can never acquire an input outside that pair, including through delayed broadcasts. This gives uniform agreement even when a decider later crashes. In a fair execution, the vectors and stopped sets stabilize. Correct processes exchange the stable pair and ratify it. Perfect detection accounts for the remaining ports. If all correct processes initialize, each decides, even if only one process survives. The model uses identified asynchronous broadcast occurrences, registers each direct crash report once per observer, and permits a decision only after the port initializes. [Lynch (1996), §21.4 and Theorem 21.8](https://www.educate.elsevier.com/book/details/9781558603486) [Read the ratification argument](../DistributedAlgorithms/IOA/AsyncPerfectFailureDetector.lean#L1250) · [Read the wait-free progress proof](../DistributedAlgorithms/IOA/AsyncPerfectFailureDetector.lean#L1572) · [Read the complete theorem](../DistributedAlgorithms/IOA/AsyncPerfectFailureDetector.lean#L1765)

<a id="section-21-5"></a>

## 21.5 · Asynchronous k-set agreement

Each actor broadcasts its own input on its first step and counts each sender at most once, with its own value already known. At its first step with at least n − f known inputs, it decides their minimum. If at most f actors stop and every other actor is scheduled cofinally, each cofinally scheduled actor eventually decides. In this model it eventually learns the input of every cofinally scheduled sender. If the greatest decision is v, each smaller decision came from an input excluded by the actor that chose v. At most f inputs were excluded, so the execution has at most f + 1 distinct decisions, including any decisions by actors that later stop. On every execution with f < k, all decisions are input values and there are at most k distinct decisions. The construction follows the asynchronous minimum-selection protocol of [Chaudhuri (1993)](https://groups.csail.mit.edu/tds/papers/Chaudhuri/InfoComp93.pdf). The model uses an atomic initial broadcast and allows unbounded announcement delays. [Check the minimum-selection upper bound](../DistributedAlgorithms/IOA/AsyncSetAgreement.lean#L152)

For positive k < n and at least k + 1 available input values, the opposite direction uses the Chapter 12 read/write lower bound. A sender appends its outgoing batch to its own log. Cyclic channel polls give every correct receiver repeated chances to take its next occurrence. In the projected FIFO run, empty polls disappear and actors scheduled only finitely often stop. Each observed decision keeps its actor and value. Hence for a crash budget f ≥ k, a deterministic FIFO protocol that always terminates at surviving actors on legal runs with at most f crashes, process fairness, and FIFO delivery fairness would yield a read/write solution, contradicting the lower bound. The transfer uses separate input-enabled deliveries and local send or decision steps. The direct FLP proof above uses a combined receive-and-compute step. [Check the deterministic FIFO lower bound](../DistributedAlgorithms/IOA/AsyncSetAgreementLowerBound.lean#L2093) The shared-memory impossibility traces to [Borowsky and Gafni (1993)](https://dl.acm.org/doi/10.1145/167088.167119), [Herlihy and Shavit (1993)](https://cris.tau.ac.il/en/publications/the-asynchronous-computability-theorem-for-t-resilient-tasks/), and [Saks and Zaharoglou (1993, journal version 2000)](https://courses.csail.mit.edu/6.852/08/papers/SaksZaharoglu.pdf).

<a id="section-21-6"></a>

## 21.6 · Asynchronous approximate agreement

In Lynch’s crash-only algorithm, each actor waits for the first n − f distinct broadcasts at each stage. For n > 3f, the initialization median of any such quorum lies inside the full initial view of every receiver that finishes initialization. Later updates sample ranks 0, f, 2f, and so on for positive f. The selected ranks in two views interleave, and averaging them contracts their difference by the reciprocal of the sample count. Each receiver sets its own deadline from the width of its initial view. The first terminal stage establishes an ε-wide common interval that subsequent updates preserve. The timestamp model treats broadcast as an atomic send with independent per-recipient arrival times. A crash suppresses future sends but preserves packets sent before it. Validity, agreement and decision integrity hold for every observed output. Termination assumes fair steps of surviving actors and at most f crashes. [solves_approximate_agreement](../DistributedAlgorithms/IOA/AsyncCrashApproximation.lean#L387) [Crash-only approximate agreement in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/21/DistributedAlgorithms.IOA.CrashApproximation.Protocol.solves_approximate_agreement)

For n > 2f, two sets of n − f distinct senders always overlap. With crash faults, a common sender supplies the same estimate to both receivers. Their observed ranges therefore intersect, so taking their midpoints at most halves the diameter in each round. The implementation first encodes real inputs into (−1, 1) by an increasing bijection. A process uses its current estimate and the global diameter bound for its round to enclose every later estimate. It decides when both endpoints decode to an interval of width at most ε. Each process can check this locally and continues broadcasting after deciding. The proof needs no input range announced in advance, since an interior compact interval exists for any finite set of inputs. This direct upper bound in the timed atomic-broadcast model gives safety for every output, including outputs of actors that later crash. Every survivor decides if at most f actors crash and each survivor is scheduled cofinally. Lynch derives the strict-majority threshold via shared-memory emulation. [Prove diameter contraction](../DistributedAlgorithms/IOA/AsyncCrashMajorityApproximation.lean#L138) · [Read the strict-majority theorem](../DistributedAlgorithms/IOA/AsyncCrashMajorityApproximation.lean#L355)

When 2 ≤ n ≤ 2f, a deterministic protocol can be tested by partitioning the actors into two nonempty groups of size at most f. Each group must decide with the other group stopped before its first step. Give the two solo runs unanimous inputs 0 and ε + 1. Replay their finite decision prefixes on mixed inputs, delivering messages only within each group until both decisions occur. The prefixes are valid in the same separate-action FIFO network, since cross-group packets remain queued. A crash-free continuation schedules every actor infinitely often and eventually serves each occurrence. The two correct deciders are already more than ε apart. [Half-population impossibility](../DistributedAlgorithms/IOA/AsyncCrashApproximationLowerBound.lean#L96)

Receivers in Dolev, Lynch, Pinter, Stark and Weihl's Algorithm A wait for n − f round-tagged reports from distinct authenticated senders. The static Byzantine budget is f and n > 5f. A receiver may see a different set or order of reports from another, and a Byzantine sender may equivocate. Correct broadcasts arrive after finite but unbounded delays, and correct receivers keep taking steps until they return. A terminal broadcast stands in for that sender in every subsequent round.

Initialization trims 2f values at each end and takes the mean of the remaining entries. It lies in the correct input range and inside the full initial view of every correct receiver. An ordinary update trims f values at each end and averages every 2f-th remaining rank when f > 0. Two views can lose up to 2f matching entries, from omissions and equivocation together, so these selected ranks interleave. Their mean difference is at most the current correct diameter divided by c = ⌈(n − 3f)/(2f)⌉. When the fault budget is f = 0 every receiver obtains the same mean, and their outputs are exactly equal.

Each receiver calculates its own stopping round from its untrimmed initial width and the desired ε. At the first correct stopping round all correct estimates are within ε, and every subsequent update stays in that interval. A finite quorum of correct broadcasts, including terminal substitutes, and local step fairness yield termination. Inputs are arbitrary real numbers. The round recurrence records delivery timestamps and uses packets in arrival order, breaking simultaneous ties by sender order. Its ingress interface accounts for authentication, duplicate suppression, and tag filtering. The output observation reads the result recorded at the terminal send. [Check the Byzantine algorithm](../DistributedAlgorithms/IOA/AsyncApproxAgreement.lean#L335)

The single-round lower bound gives two size-(n − f) views compatible with one correct multiset of diameter one, with exactly f occurrences in each view outside the common correct multiset, counting multiplicity. Any pair of cautious rules on quorum-sized multisets has outputs separated by at least 1/c in some such pair of views when f > 0 and n > 3f. The trimmed update used by Algorithm A is cautious. This lower bound concerns rules that use only the current multiset of values, even if receivers use different rules. [Check the cautious-rule lower bound](../DistributedAlgorithms/IOA/AsyncApproxAgreementLowerBound.lean#L190) The n > 5f threshold is for Algorithm A. The paper separately discusses the general Byzantine 3f + 1 resilience boundary and contrasts approximate agreement with the impossibility of exact consensus under a single crash. [Dolev et al. (1986), §§4, 5.2 and 7](https://groups.csail.mit.edu/tds/papers/Lynch/jacm86.pdf)

<a id="section-21-7"></a>

## 21.7 · Decision tasks and one-crash computability

For a fixed input vector, a decision mapping lists the allowed full output vectors. All outputs observed in a legal run, including those of processes that later crash, must agree with some allowed completion. Progress requires an output at every correct process on admissible runs. The same process indices and decision values occur on both sides of the FIFO projection. Cofinal register actors become correct network actors, and each queued occurrence is consumed at its FIFO position even if its sender has stopped. A crashed recipient discards the occurrence. Safety uses a legal projection of every schedule. [Check the fair FIFO projection](../DistributedAlgorithms/IOA/AsyncSetAgreementLowerBound.lean#L1967)

Chapter 12 then supplies one nonempty submapping for all inputs. Each output fiber is connected by single-coordinate changes, and inputs differing at one coordinate admit outputs in their respective fibers differing at most at one coordinate. This formalizes the necessary condition of Lynch §21.7 for deterministic protocols in the separate-action FIFO model and its atomic fan-out broadcast specialization. [Check the atomic fan-out specialization](../DistributedAlgorithms/IOA/AsyncDecisionComputability.lean#L178) Each atomic fan-out enqueues one copy per receiver, including the sender's own queue, before the sender can stop. The tagged relay in §21.1 supplies reliable broadcast over separate sends. The computability theorem here uses its existing atomic fan-out specialization. [Read the connected-submapping theorem](../DistributedAlgorithms/IOA/AsyncDecisionComputability.lean#L53)

Chapter 17’s FIFO trace simulation preserves external actions. The computability proof here additionally needs the explicit fair, occurrence-level schedule projection. In the opposite direction, the single-writer ABD register has a linearization for every finite well-formed client history, including histories with stopped ports and unfinished calls. The proof replays the FIFO prefix with stops omitted, completes calls in a fair extension without new inputs, and restricts the linearization to the original history. This restriction can retain a pending write when a reader has already observed it. Under fair register service with at most f stopped ports and n > 2f, each call at a surviving port receives a response with its own operation identifier. [Check finite register safety](../DistributedAlgorithms/IOA/AsyncABDClientHistory.lean#L778) · [Check progress at a surviving port](../DistributedAlgorithms/IOA/AsyncABDClientHistory.lean#L791)

The reverse compiler follows Lynch’s turn restriction for deterministic single-writer clients with one system task per port. A port can accept a user event or take a system command, and it suspends its continuation while its addressed register handles a call. Replica and FIFO service continue independently. Coherent cuts serialize the bank, preserving the user and decision word. The atomic replay may move a stopped port’s stop past the effect of its final pending write. The set of stopped ports is identical. [Check the atomic replay](../DistributedAlgorithms/IOA/AsyncTurnClientReplay.lean#L355) · [Check stopped-port preservation](../DistributedAlgorithms/IOA/AsyncTurnClientDecision.lean#L33)

The atomic replay preserves safety on every legal run in its client model, independently of fairness or a majority. For termination, take a failed set of size at most f containing every stopped port, with n > 2f. Under weak fairness of the register tasks, including replicas and FIFO service, and of the client tasks, every port outside that set receives matching replies and satisfies the original system task’s fairness condition. The bundled compiler theorem uses the majority assumption and transfers both decision-task safety and survivor termination. [Read the decision-task transfer](../DistributedAlgorithms/IOA/AsyncTurnClientDecision.lean#L288)

The register-emulation lower bound at n ≤ 2f is proved in the ABD paper. For the original characterization and the register emulation, see [Biran, Moran and Zaks (1990)](https://www.sciencedirect.com/science/article/pii/019667749090020F) and [Attiya, Bar-Noy and Dolev (1995)](https://groups.csail.mit.edu/tds/papers/Attiya/JACM95.pdf).

<a id="section-21-8"></a>

## 21.8 · Bibliographic notes

[Lynch’s chapter outline](https://www.educate.elsevier.com/book/details/9781558603486) groups these results around crash failures in asynchronous networks. Read the communication and progress assumptions with each theorem. For example, the occurrence network of §21.1, the separate-action FIFO network, and the timestamped broadcast model give different accounts of a send and its delivery.

[Fischer, Lynch and Paterson (1985), §§2–3](https://groups.csail.mit.edu/tds/papers/Lynch/jacm85.pdf) gives the valency argument behind §21.2. The checked direct proof schedules named occurrences and proves their eventual delivery to correct processes. Uniform agreement includes decisions by processes that later stop. The FIFO route in Chapter 17 uses a separate simulation. The relay used in §21.1 and the rotating-coordinator algorithm in §21.4 follow [Chandra and Toueg (1996), §§4 and 6.2](https://courses.csail.mit.edu/6.852/08/papers/CT96-JACM.pdf). The relay proves uniform agreement on separate FIFO channels. The rotating-coordinator theorem takes an abstract broadcast service and assumes fair execution, strong completeness, eventual weak accuracy and a correct majority. Lynch’s stable-vector algorithm in §21.4 uses perfect detection and can progress with a single survivor under fairness and initialization of every correct port.

[Ben-Or (1983), Protocol A](https://doi.org/10.1145/800221.806707) replaces a deterministic choice with private random bits. The checked n > 2f proof uses the two-round argument of [Aguilera and Toueg (2012), §5](https://doi.org/10.1007/s00446-012-0162-z). Section 21.3 separates safety on every tape from almost-sure progress for a scheduler that chooses the next request before seeing its bit. The tail bound counts trials. [Chaudhuri (1993)](https://groups.csail.mit.edu/tds/papers/Chaudhuri/InfoComp93.pdf) studies the gap between agreement and unconstrained choices. Section 21.5 checks minimum-selection safety for f < k, with termination under at most f stops and cofinal survivor scheduling. It transfers the deterministic read/write impossibility to FIFO when 0 < k ≤ f and k < n, with at least k + 1 input values.

Section 21.6 uses timestamped atomic broadcast for Lynch’s crash-only adaptation of the trimmed update at n > 3f and a direct midpoint construction at n > 2f. Lynch reaches the latter threshold by shared-memory emulation. The deterministic lower bound for 2 ≤ n ≤ 2f uses a separate-action FIFO partition. [Dolev et al. (1986)](https://groups.csail.mit.edu/tds/papers/Lynch/jacm86.pdf) is the source for the separately checked Byzantine algorithm and cautious single-round bound. Byzantine equivocation changes the comparison between two receiver views.

[Biran, Moran and Zaks (1990)](https://www.sciencedirect.com/science/article/pii/019667749090020F) characterizes one-failure solvability using the input and output graphs. Section 21.7 checks the connected-submapping necessity for deterministic one-crash solutions. The other direction studied here is an implementation transfer, using the single-writer register construction of [Attiya, Bar-Noy and Dolev (1995)](https://groups.csail.mit.edu/tds/papers/Attiya/JACM95.pdf). It preserves observable decisions and the stopped set for the specified turn-restricted clients. The safety replay is independent of a majority. The bundled safety and progress theorem requires a strict majority. Standalone §21.9 exercises are deferred.

## Supporting definitions and lemmas

#### close_progress

The receiver closes at a local step after all selected arrivals and its own transmission.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreementNetwork.lean#L175)

```lean
theorem close_progress (net : Network n f) (r : ℕ) (s : Frame n) (q : Fin n)
    (hq : q ∉ net.bad) :
    s.time q < net.close r s q hq ∧ net.actor (net.close r s q hq) = q ∧
    ∀ i : Fin (n-f), ∃ t < net.close r s q hq,
      net.packets r s q ((net.view r s q).sender i) = some (t, (net.view r s q).value i) := by
  have h := net.next_spec q hq (max (s.time q) (Finset.univ.sup fun i : Fin (n-f) =>
    ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1) + 1)
  have cut := h.1
  change _ ≤ net.close r s q hq at cut
  refine ⟨?_, h.2, ?_⟩
  · have := le_max_left (s.time q) (Finset.univ.sup fun i : Fin (n-f) =>
      ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1)
    omega
  · intro i
    have packet := net.view_packet r s q i
    have upper := Finset.le_sup (f := fun i : Fin (n-f) =>
      ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1) (Finset.mem_univ i)
    have high := le_max_right (s.time q) (Finset.univ.sup fun i : Fin (n-f) =>
      ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1)
    cases he : net.packets r s q ((net.view r s q).sender i) with
    | none => simp [he] at packet
    | some tv =>
      obtain ⟨t, v⟩ := tv
      have val : (net.view r s q).value i = v := by
        change ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).2 = _
        simp [he]
      simp only [he, Option.getD_some] at upper
      exact ⟨t, by omega, by rw [val]⟩
```

#### earliest_width

The earliest local deadline bounds all correct estimates before subsequent rounds preserve the hull.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreement.lean#L297)

```lean
/-- At the first terminal frame, the views have contracted far enough for the
receiver with the earliest deadline. All later updates keep that same hull. -/
theorem earliest_width : P.width (P.earliest + 1) ≤ P.epsilon := by
  by_cases hf : 0 < f
  · obtain ⟨q, _, hq⟩ := P.earliest_attained
    apply (P.iterated_contraction hf q le_rfl).trans
    have cpos : (0 : ℝ) < samples (n-f) f := by exact_mod_cast Nat.zero_lt_succ _
    apply (div_le_iff₀ (pow_pos cpos _)).mpr
    rw [hq]
    exact P.deadline_spec q hf
  · have z : f = 0 := by omega
    have t (q : Fin n) : P.deadline q = 1 := by simp [deadline, hf]
    obtain ⟨q, _, hq⟩ := P.earliest_attained
    have he : P.earliest = 1 := hq.trans (t q)
    obtain ⟨p, hp, p', hp', hw⟩ := P.width_pair 2
    rw [show P.earliest + 1 = 2 by omega, hw, P.value_update hp (by decide) (by rw [t]),
      P.value_update hp' (by decide) (by rw [t])]
    have b : P.net.bad.card ≤ 0 := by simpa [z] using P.net.budget
    have cap : n ≤ n-f := by omega
    have same := no_fault_approximate_eq _ _ P.waitingPositive
      (P.net.view_consistent 1 (P.frame 1) p)
      (P.net.view_consistent 1 (P.frame 1) p') b cap
    obtain rfl := z
    rw [same, sub_self]
    exact P.positive.le
```

#### receive_provenance

Terminal reuse retains the original sender step and payload across future rounds.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreement.lean#L143)

```lean
/-- A tagged round broadcast is replaced only by the same terminal
broadcast at its original send step, after the source's stopping round. -/
theorem receive_provenance {p : Fin n} (hp : p ∉ P.net.bad) (q : Fin n) (r : ℕ) :
    let r' := min r (P.deadline p + 1)
    let send := (P.frame r').time p
    ∃ t > send,
      P.net.actor send = p ∧
      P.net.packets r (P.frame r) q p = some (t, (P.frame r').value p) := by
  dsimp only
  obtain ⟨t, ht, packet⟩ := P.net.packet_of_good r (P.frame r) q p hp
  by_cases early : r ≤ P.deadline p + 1
  · simpa only [min_eq_left early] using
      (show ∃ t > (P.frame r).time p,
        P.net.actor ((P.frame r).time p) = p ∧
        P.net.packets r (P.frame r) q p = some (t, (P.frame r).value p) from
        ⟨t, ht, P.live_send_actor hp r, packet⟩)
  · have holds := P.terminal_persistence p (show P.deadline p + 1 ≤ r by omega)
    rw [min_eq_right (by omega)]
    rw [holds.1] at ht
    rw [holds.2] at packet
    exact ⟨t, ht, P.live_send_actor hp _, packet⟩
```

#### solves_approximate_agreement

For n > 5f every correct actor returns a value in the correct real input hull, and the output diameter is at most ε.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreement.lean#L335)

```lean
/-- Algorithm A terminates with pairwise ε-close outputs in the actual
correct input hull, even when correct actors return at different times. -/
theorem solves_approximate_agreement :
    (∀ q ∉ P.net.bad, ∃ lo ∉ P.net.bad, ∃ hi ∉ P.net.bad,
      P.input lo ≤ P.decision q ∧ P.decision q ≤ P.input hi ∧
      (∀ t < P.terminalTime q, P.observe q t = none) ∧
      (∀ t ≥ P.terminalTime q, P.observe q t = some (P.decision q))) ∧
    ∀ p ∉ P.net.bad, ∀ q ∉ P.net.bad, |P.decision p - P.decision q| ≤ P.epsilon := by
  refine ⟨?_, fun _ hp _ hq => P.outputs_close hp hq⟩
  intro q hq
  obtain ⟨lo, hlo, low⟩ := Finset.exists_mem_eq_inf' P.good_nonempty P.input
  obtain ⟨hi, hhi, high⟩ := Finset.exists_mem_eq_sup' P.good_nonempty P.input
  have bound (p : Fin n) (hp : p ∉ P.net.bad) : P.input lo ≤ P.input p ∧ P.input p ≤ P.input hi :=
    ⟨low ▸ Finset.inf'_le P.input (Network.mem_good.mpr hp),
      high ▸ Finset.le_sup' P.input (Network.mem_good.mpr hp)⟩
  exact ⟨lo, Network.mem_good.mp hlo, hi, Network.mem_good.mp hhi,
    (P.output_valid bound hq).1, (P.output_valid bound hq).2, (P.first_output hq).2⟩
```

#### rank_shift

At most f missing names and f Byzantine names can be lost when comparing two authenticated views.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreementRanks.lean#L56)

```lean
/-- An order statistic can move by at most the number of entries missing
or inconsistent across the two views. -/
theorem rank_shift (x y : View n m) {bad : Finset (Fin n)} {est : Fin n → ℝ}
    (hx : x.Consistent bad est) (hy : y.Consistent bad est)
    (budget : bad.card ≤ f) (size : n ≤ m + f)
    (i j : Fin m) (gap : i.val + 2 * f ≤ j.val) :
    ranked x.value i ≤ ranked y.value j := by
  classical
  by_contra! reversed
  let initialNames := y.sortedNames (Finset.Iic j)
  let good := x.names \ bad
  have lost : (initialNames \ good).card ≤ 2*f := by
    have sub : initialNames \ good ⊆ x.namesᶜ ∪ bad := by
      intro p hp
      simp only [Finset.mem_sdiff, good] at hp
      simpa only [Finset.mem_union, Finset.mem_compl, not_and_or, not_not] using hp.2
    have bound := Finset.card_le_card sub
    have union := Finset.card_union_le x.namesᶜ bad
    have c : x.namesᶜ.card = n - m := by simp [Finset.card_compl]
    omega
  have fit : initialNames ∩ good ⊆ x.sortedNames (Finset.Iio i) := by
    intro p hp
    obtain ⟨hy', hg⟩ := Finset.mem_inter.mp hp
    obtain ⟨sy, hsy, he⟩ := Finset.mem_map.mp hy'
    obtain ⟨inside, honest⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨sx, _, hsx⟩ := Finset.mem_map.mp inside
    let k := (Tuple.sort x.value).symm sx
    have hxs : Tuple.sort x.value k = sx := Equiv.apply_symm_apply ..
    have hys : y.sender (Tuple.sort y.value sy) = p := he
    apply Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr ?_, ?_⟩
    · by_contra! hk
      have hxval := Tuple.monotone_sort x.value hk
      have hyval := Tuple.monotone_sort y.value (Finset.mem_Iic.mp hsy)
      change ranked x.value i ≤ x.value (Tuple.sort x.value k) at hxval
      change y.value (Tuple.sort y.value sy) ≤ ranked y.value j at hyval
      have xg : x.sender sx ∉ bad := hsx ▸ honest
      have yg : y.sender (Tuple.sort y.value sy) ∉ bad := hys ▸ honest
      rw [hxs, hx sx xg, hsx] at hxval
      rw [hy _ yg, hys] at hyval
      exact (not_le_of_gt reversed) (hxval.trans hyval)
    · change x.sender (Tuple.sort x.value k) = p
      rw [hxs, hsx]
  have low := Finset.card_le_card fit
  have split := Finset.card_sdiff_add_card_inter initialNames good
  simp only [initialNames, sortedNames] at lost
  simp only [initialNames, sortedNames, Finset.card_map, Fin.card_Iic, Fin.card_Iio] at low split
  omega
```

#### approximate_sub_le

The 2f spacing interleaves selected ranks, leaving one end-to-end width after the sum cancellation.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreementRanks.lean#L149)

```lean
theorem approximate_sub_le (x y : View n m) (size : 4*f < m) (positive : 0 < f)
    {bad : Finset (Fin n)} {est : Fin n → ℝ} (hx : x.Consistent bad est)
    (hy : y.Consistent bad est) (budget : bad.card ≤ f) (population : n ≤ m+f)
    {lo hi : ℝ} (bounds : ∀ p ∉ bad, lo ≤ est p ∧ est p ≤ hi) :
    approximate size x.value - approximate size y.value ≤ (hi-lo) / samples m f := by
  have key := sum_sub_le_endpoints (sample size x.value) (sample size y.value)
    (fun i => by
      unfold sample
      apply x.rank_shift y hx hy budget population
      simp [Nat.add_mul, Nat.add_assoc])
  simp only [approximate, ite_eq_right positive.ne', mean, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact key.trans (sub_le_sub (sample_bounds x size hx budget bounds _).2
    (sample_bounds y size hy budget bounds _).1)
```

#### initialEstimate_in_cross_view

Trimming 2f entries at each end establishes the cross-view bound used to compute distinct local deadlines.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreementRanks.lean#L187)

```lean
theorem initialEstimate_in_cross_view (x y : View n m) (size : 4*f < m)
    {bad : Finset (Fin n)} {est : Fin n → ℝ} (hx : x.Consistent bad est)
    (hy : y.Consistent bad est) (budget : bad.card ≤ f) (population : n ≤ m+f) :
    y.lower (by omega) ≤ initialEstimate size x.value ∧
      initialEstimate size x.value ≤ y.upper (by omega) := by
  apply mean_mem (by omega)
  intro k
  have hk := k.isLt
  exact ⟨y.rank_shift x hy hx budget population ⟨0, by omega⟩ ⟨2*f+k.val, by omega⟩
      (by simp),
    x.rank_shift y hx hy budget population ⟨2*f+k.val, by omega⟩ ⟨m-1, by omega⟩
      (by simp; omega)⟩
```

#### waitingSet_packet

A quorum of delivered names keeps missing slots out of the first n − f positions.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreementNetwork.lean#L50)

```lean
/-- A finite quorum of delivered names suffices to exclude all absent entries
from the selected prefix. The sorted view therefore never uses a default. -/
theorem waitingSet_packet {packets : Fin n → Packet} {m : ℕ} (bound : m ≤ n)
    {available : Finset (Fin n)} (quorum : m ≤ available.card)
    (delivered : ∀ q ∈ available, (packets q).isSome) (i : Fin m) :
    (packets ((waitingSet packets bound).sender i)).isSome := by
  let j : Fin n := Fin.castLE bound i
  let order := Tuple.sort (stamp ∘ packets)
  change (packets (order j)).isSome
  by_contra missing
  have hm : packets (order j) = none := by
    cases h : packets (order j) <;> simp_all
  have subset : available ⊆ (Finset.Iio j).map order.toEmbedding := by
    intro p hp
    let k := order.symm p
    have hk : order k = p := Equiv.apply_symm_apply ..
    refine Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr ?_, hk⟩
    by_contra! later
    have sorted := Tuple.monotone_sort (stamp ∘ packets) later
    change stamp (packets (order j)) ≤ stamp (packets (order k)) at sorted
    rw [hm, hk] at sorted
    have some := delivered p hp
    cases h : packets p with
    | none => simp [h] at some
    | some a =>
      obtain ⟨t, x⟩ := a
      simp [stamp, h] at sorted
  have card := Finset.card_le_card subset
  simp only [Finset.card_map, Fin.card_Iio] at card
  have hi := i.isLt
  change available.card ≤ i.val at card
  omega
```

#### cautious_single_round_lower_bound

An alternating chain of binary views produces a compatible pair separated by at least 1/c even when the receivers use different rules.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreementLowerBound.lean#L190)

```lean
/-- Even receiver-dependent cautious rules have an admissible pair of
size-`n-f` observations whose updates differ by at least `1/c`. The single
correct estimate multiset lies in [0,1], with both endpoints attained.
Exactly `f` of either view's occurrences are absent from it. -/
theorem cautious_single_round_lower_bound {n f : ℕ} (positive : 0 < f) (size : 3 * f < n)
    (update other : Multiset ℝ → ℝ) (cu : Cautious (n-f) f update) (co : Cautious (n-f) f other) :
    ∃ x y u : Multiset ℝ,
      x.card = n-f ∧ y.card = n-f ∧ u.card = n-f ∧
      (∀ z ∈ u, 0 ≤ z ∧ z ≤ 1) ∧ (0 : ℝ) ∈ u ∧ (1 : ℝ) ∈ u ∧
      (x - u).card = f ∧ (y - u).card = f ∧
      1 / (contractionCount n f : ℝ) ≤ |update x - other y| := by
  classical
  let m := n - f
  let c := contractionCount n f
  have hc : 0 < c := Nat.zero_lt_succ _
  let pos : ℕ → ℕ := fun i => min (m-f) (f + i * (2*f))
  have pos_zero : pos 0 = f := by simp [pos, m]; omega
  have pos_cap (i : ℕ) : pos i ≤ m-f := min_le_left ..
  have pos_mono (i : ℕ) : pos i ≤ pos (i + 1) :=
    min_le_min_left _ (by rw [Nat.add_mul]; omega)
  have pos_step (i : ℕ) : pos (i + 1) ≤ pos i + 2*f := by
    dsimp [pos]
    rw [Nat.add_mul, one_mul]
    omega
  have pos_last : pos c = m-f := by
    have upper := Nat.lt_mul_div_succ (n - 3*f - 1) (by omega : 0 < 2*f)
    have hmul : (n - 3*f - 1) < c * (2*f) := by simpa [c, contractionCount, Nat.mul_comm] using upper
    dsimp [pos]
    omega
  let v : ℕ → ℝ := fun i =>
    (if i % 2 = 0 then update else other) (binary m (pos i))
  have hf_le : f ≤ m := by dsimp [m]; omega
  have start : v 0 = 0 := by
    have h := (binary_distance (m := m) (a := 0) (b := f) (by omega) (by dsimp [m]; omega)).2
    have hh := cu (binary m f) (binary m 0) 0 0 (binary_card hf_le) h.le (by
      intro x hx
      have hz : x ∈ replicate m (0 : ℝ) := by simpa [binary] using hx
      have he := (mem_replicate.mp hz).2
      simp [he])
    simpa [v, pos_zero] using (le_antisymm hh.2 hh.1)
  have finish_for (g : Multiset ℝ → ℝ) (hg : Cautious (n-f) f g) : g (binary m (pos c)) = 1 := by
    have h := (binary_distance (m := m) (a := m-f) (b := m) (by omega) (by omega)).1
    have hh := hg (binary m (m-f)) (binary m m) 1 1 (binary_card (Nat.sub_le ..)) (by omega) (by
      intro x hx
      have hz : x ∈ replicate m (1 : ℝ) := by simpa [binary] using hx
      have he := (mem_replicate.mp hz).2
      simp [he])
    rw [pos_last]
    exact le_antisymm hh.2 hh.1
  have finish : v c = 1 := by
    dsimp [v]
    split
    · exact finish_for update cu
    · exact finish_for other co
  obtain ⟨i, _hi, edge⟩ := chain_edge hc v start finish
  let a := pos i
  let b := pos (i+1)
  have hab : a ≤ b := pos_mono i
  have hb : b ≤ m-f := pos_cap _
  have hgap : b ≤ a + 2*f := pos_step _
  have hbf : f < b := by
    have increase : 0 < (i+1) * (2*f) := Nat.mul_pos (by omega) (by omega)
    dsimp [b, pos, m]
    omega
  obtain ⟨u, ucard, ubounds, ulo, uhi, da, db⟩ :=
    compatible_correct_values positive hab hb hbf hgap
  have ca : (binary m a).card = m := binary_card (by omega)
  have cb : (binary m b).card = m := binary_card (by omega)
  by_cases parity : i % 2 = 0
  · have other_parity : (i+1) % 2 ≠ 0 := by omega
    rw [show v i = update (binary m a) by simp [v, parity, a],
      show v (i+1) = other (binary m b) by simp [v, other_parity, b], abs_sub_comm] at edge
    exact ⟨binary m a, binary m b, u, ca, cb, ucard,
      ubounds, ulo, uhi, da, db, edge⟩
  · have other_parity : (i+1) % 2 = 0 := by omega
    rw [show v i = other (binary m a) by simp [v, parity, a],
      show v (i+1) = update (binary m b) by simp [v, other_parity, b]] at edge
    exact ⟨binary m b, binary m a, u, cb, ca, ucard,
      ubounds, ulo, uhi, db, da, edge⟩
```

#### multisetApproximate_cautious

Every value outside a candidate correct range consumes at least one unmatched occurrence. Trimming removes those outliers even when values coincide.

[Lean source](../DistributedAlgorithms/IOA/AsyncApproxAgreementLowerBound.lean#L40)

```lean
/-- Algorithm A is an inhabitant of the cautious-rule class. An observed
occurrence outside the candidate correct range must be among the unmatched
occurrences, even when the same value appears repeatedly. -/
theorem multisetApproximate_cautious {m f : ℕ} (size : 4*f < m) :
    Cautious m f (multisetApproximate size) := by
  classical
  intro observed correct lo hi hc diff contained
  let len : observed.toList.length = m := observed.length_toList.trans hc
  let vals : Fin m → ℝ := fun i => observed.toList.get (Fin.cast len.symm i)
  let bad : Finset (Fin m) := Finset.univ.filter fun i => vals i ∉ correct
  let v : View m m := ⟨Function.Embedding.refl _, vals⟩
  have enum : (Finset.univ : Finset (Fin m)).val.map vals = observed := by
    rw [Fin.univ_val_map]
    have he := (List.ofFn_congr len observed.toList.get).symm
    change List.ofFn vals = List.ofFn observed.toList.get at he
    rw [he, List.ofFn_get, Multiset.coe_toList]
  have sub : observed.filter (fun x => x ∉ correct) ≤ observed - correct := by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases notin : x ∉ correct
    · simp only [Multiset.count_filter, ite_eq_left notin, Multiset.count_sub,
        Multiset.count_eq_zero_of_notMem notin, Nat.sub_zero, le_refl]
    · simp only [Multiset.count_filter, ite_eq_right notin, Nat.zero_le]
  have hcard : bad.card ≤ f := by
    have same : (observed.filter (fun x => x ∉ correct)).card = bad.card := by
      rw [← enum, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      rfl
    rw [← same]
    exact (Multiset.card_le_card sub).trans diff
  have good : ∀ p ∉ bad, lo ≤ vals p ∧ vals p ≤ hi := by
    intro p hp
    apply contained
    simpa [bad] using hp
  change lo ≤ multisetApproximate size observed ∧ multisetApproximate size observed ≤ hi
  simpa only [multisetApproximate, dite_eq_left hc] using
    approximate_bounds v size (est := vals) (fun _ _ => rfl) hcard good
```

#### ben_or_consensus

For n > 2f, all decisions are valid and agree on every tape, and every correct process decides with probability one.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOrTermination.lean#L281)

```lean
/-- Ben-Or consensus with independent unbiased private coins. Uniform
agreement and validity hold on every tape; all correct actors decide outside
a set of measure zero. -/
theorem ben_or_consensus (hf : 2 * f < n) :
    (∀ ω r s p q a b, (P.trace ω).Decided r p a →
      (P.trace ω).Decided s q b → a = b) ∧
    (∀ ω r p v, (P.trace ω).Decided r p v → ∃ q, input q = v) ∧
    fairTape {ω | ¬ ∀ p ∈ P.correct ω, ∃ r v, (P.trace ω).Decided r p v} = 0 :=
  ⟨fun ω _ _ _ _ _ _ => uniform_agreement (P.valid ω) hf,
   fun ω _ _ _ => uniform_validity (P.valid ω) hf,
   almost_sure_termination P hf fairTape fairTape_fresh⟩
```

#### correct_completes_every_round

The correct senders supply a quorum in each phase. Eventual receipt and local progress let every correct process complete every round.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L227)

```lean
theorem correct_completes_every_round (V : Valid T f input coin) {C}
    (F : Fair T f C) (r : Nat) : ∀ p ∈ C, (T.finish r p).isSome := by
  have completes (r : Nat) (entry : ∀ p ∈ C, (T.entry r p).isSome) :
      ∀ p ∈ C, (T.finish r p).isSome := by
    have sent : ∀ p ∈ C, (T.report r p).isSome :=
      fun p hp => F.report r p hp (entry p hp)
    have proposed : ∀ p ∈ C, (T.propose r p).isSome := by
      intro p hp
      exact F.propose r p hp (sent p hp)
        ⟨C, F.enough, fun q hq => F.reportDelivery r q p hq hp (sent q hq)⟩
    intro p hp
    exact F.finish r p hp (proposed p hp)
      ⟨C, F.enough, fun q hq => F.proposalDelivery r q p hq hp (proposed q hq)⟩
  induction r with
  | zero =>
    exact completes 0 (fun p _ => by simp [V.initial p])
  | succ r ih =>
    apply completes
    intro p hp
    obtain ⟨⟨w, b, d⟩, hw⟩ := Option.isSome_iff_exists.mp (ih p hp)
    exact Option.isSome_iff_exists.mpr
      ⟨(w.time + 1, b), (V.next r p _ _).mpr ⟨w, d, hw, rfl⟩⟩
```

#### fairTape_fresh

The Bernoulli product measure splits every finite-prefix cylinder into two equal halves.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOrProbability.lean#L285)

```lean
theorem fairTape_fresh : Fresh fairTape := by
  intro h b
  have m (h : List Bool) (i : Nat) : MeasurableSet (coordinates h i) := by
    induction h with
    | nil => exact MeasurableSet.univ
    | cons b h ih =>
      by_cases he : i = h.length
      · subst i
        simp [coordinates]
      · simp [coordinates, Function.update_of_ne he]
  unfold Measure.real fairTape
  rw [cylinder_coordinates, cylinder_coordinates, Measure.infinitePi_pi _ (fun i _ => m _ i),
    Measure.infinitePi_pi _ (fun i _ => m _ i)]
  simp only [List.length_cons, Finset.range_add_one]
  rw [Finset.prod_insert (fun hi => Nat.lt_irrefl _ (Finset.mem_range.mp hi))]
  have rest : (∏ i ∈ Finset.range h.length, fairBit (coordinates (b :: h) i)) =
      ∏ i ∈ Finset.range h.length, fairBit (coordinates h i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [coordinates, Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hi))]
  rw [rest]
  simp [coordinates, fairBit_singleton, ENNReal.toReal_mul,
    div_eq_mul_inv, mul_comm]
```

#### lucky_epoch_locks

The second round resolves the case where a majority was still undetermined before the first coin. The chosen target may change for late first-round tosses.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L306)

```lean
theorem lucky_epoch_locks (V : Valid T f input coin) (hf : 2 * f < n)
    {r first second} (hsecond : T.FirstFinish (r + 1) second)
    (lucky : T.Lucky coin r first second) :
    (∃ v, T.Locked (r + 1) v) ∨ (∃ v, T.Locked (r + 2) v) := by
  have lock {s v} (hepoch : s = r ∨ s = r + 1)
      (proposals : ∀ p b, T.Proposed s p b → b = v)
      (coins : ∀ p w, T.Toss s p w → T.Target r first second w.time = v) :
      T.Locked (s + 1) v := by
    intro p t b h
    obtain ⟨w, d, hw, _⟩ := (V.next s p t b).mp h
    rcases finish_value V hw with ⟨q, _, hq⟩ | ⟨empty, hcoin⟩
    · exact proposals q b hq
    · have toss : T.Toss s p w := ⟨b, d, hw, empty⟩
      exact hcoin.trans ((lucky s p w hepoch toss).trans (coins p w toss))
  have fromMajority {s t v} (h : T.Majority s t v) :
      ∀ p b, T.Proposed s p b → b = v := by
    intro p b hb
    obtain ⟨u, hu⟩ := proposal_majority V hb
    exact majority_unique hu h
  by_cases hfalse : T.Majority r first false
  · exact Or.inl ⟨false, lock (Or.inl rfl) (fromMajority hfalse)
      (fun _ _ _ => by simp [Trace.Target, hfalse])⟩
  by_cases htrue : T.Majority r first true
  · exact Or.inl ⟨true, lock (Or.inl rfl) (fromMajority htrue)
      (fun _ _ _ => by simp [Trace.Target, hfalse, htrue])⟩
  by_cases hnext : T.Majority (r + 1) second false
  · exact Or.inr ⟨false, lock (Or.inr rfl) (fromMajority hnext)
      (fun _ _ _ => by simp [Trace.Target, hfalse, htrue, hnext])⟩
  obtain ⟨S, hcard, hS⟩ := finish_has_started_quorum V hf hsecond.1
  have one : ∃ p t, t < second ∧ T.entry (r + 1) p = some (t, true) := by
    by_contra! no
    apply hnext
    refine ⟨S, hcard, ?_⟩
    intro p hp
    obtain ⟨t, b, ht, he⟩ := hS p hp
    cases b
    · exact ⟨t, by omega, he⟩
    · exact (no p t ht he).elim
  obtain ⟨p, t, ht, he⟩ := one
  obtain ⟨w, d, hw, htime⟩ := (V.next r p t true).mp he
  have firstProposals : ∀ q b, T.Proposed r q b → b = true := by
    rcases finish_value V hw with ⟨q, _, hq⟩ | ⟨empty, hc⟩
    · exact fun _ _ hv => proposal_unique V hv hq
    · have luckyBit := lucky r p w (Or.inl rfl) ⟨true, d, hw, empty⟩
      have earlier : w.time < second := by omega
      simp [Trace.Target, hfalse, htrue, earlier, ← hc] at luckyBit
  have earlyZero {p t} (he : T.entry (r + 1) p = some (t, false)) : t ≤ second := by
    obtain ⟨w, d, hw, htime⟩ := (V.next r p t false).mp he
    rcases finish_value V hw with ⟨q, _, hq⟩ | ⟨empty, hc⟩
    · exact False.elim (Bool.false_ne_true (firstProposals q false hq))
    · by_contra! late
      have luckyBit := lucky r p w (Or.inl rfl) ⟨false, d, hw, empty⟩
      have notEarlier : ¬ w.time < second := by omega
      simp [Trace.Target, hfalse, htrue, hnext, notEarlier, ← hc] at luckyBit
  have secondProposals : ∀ q b, T.Proposed (r + 1) q b → b = true := by
    intro q b hq
    cases b with
    | true => rfl
    | false =>
      obtain ⟨u, A, large, hA⟩ := proposal_majority V hq
      exact (hnext ⟨A, large, fun p hp => by
        obtain ⟨t, _, ht⟩ := hA p hp
        exact ⟨t, earlyZero ht, ht⟩⟩).elim
  right
  refine ⟨true, lock (Or.inr rfl) secondProposals ?_⟩
  intro p w toss
  obtain ⟨b, d, hw, _⟩ := toss
  have notEarlier : ¬ w.time < second :=
    Nat.not_lt.mpr (hsecond.2 w.time ⟨p, w, b, d, hw, rfl⟩)
  simp [Trace.Target, hfalse, htrue, hnext, notEarlier]
```

#### target_observed

Before a relevant toss, the first completion and any majority used to select the target can be determined without the current coin.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L421)

```lean
theorem target_observed {U : Trace n} {time r first first' second second'}
    (h : T.ObservesSame U time)
    (hf : T.FirstFinish r first) (hf' : U.FirstFinish r first')
    (hs : T.FirstFinish (r + 1) second) (hs' : U.FirstFinish (r + 1) second')
    (hle : first ≤ time) :
    T.Target r first second time = U.Target r first' second' time := by
  have hmin {s t u} (hT : T.FirstFinish s t) (hU : U.FirstFinish s u)
      (ht : t ≤ time) : t = u := by
    have le := hU.2 t ((h.2 s t ht).mp hT.1)
    exact le_antisymm (hT.2 u ((h.2 s u (le.trans ht)).mpr hU.1)) le
  obtain rfl := hmin hf hf' hle
  have hfalse := propext (majority_observed h (r := r) (v := false) hle)
  have htrue := propext (majority_observed h (r := r) (v := true) hle)
  by_cases after : second ≤ time
  · obtain rfl := hmin hs hs' after
    have hnext := propext (majority_observed h (r := r + 1) (v := false) after)
    simp [Trace.Target, hfalse, htrue, hnext]
  · have after' : ¬ second' ≤ time := by
      intro contra
      exact after ((hs.2 second' ((h.2 (r + 1) second' contra).mpr hs'.1)).trans contra)
    have early := Nat.lt_of_not_ge after
    have early' := Nat.lt_of_not_ge after'
    simp [Trace.Target, hfalse, htrue, early, early']
```

#### trial_tail

Predictable trials with at most B binary guesses have a tail bounded by (1 − 2⁻ᴮ)ᵏ. The proof averages a finite-prefix potential and then takes the union over all horizons.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOrProbability.lean#L206)

```lean
theorem trial_tail (μ : Measure Tape) [IsProbabilityMeasure μ] (fresh : Fresh μ)
    (B : Nat) (target : List Bool → Nat → Option Bool) (k : Nat) :
    μ (everMiss B target k) ≤ ENNReal.ofReal (losing B ^ k) := by
  have hm : Monotone (atDepth (fun h => k ≤ (trial B target h).missed)) :=
    fun _ _ ht ω h => h.trans (missed_monotone B target ω ht)
  rw [everMiss, hm.measure_iUnion]
  apply iSup_le
  intro t
  have hf := finite_prefix_bound μ fresh (fun h => k ≤ (trial B target h).missed)
    (fun h => capital B k (trial B target h))
    (fun h => by
      unfold capital
      split
      · norm_num
      · exact mul_nonneg (losing_nonneg _) (pow_nonneg (losing_nonneg _) _))
    (fun h hh => by simp [capital, hh]) (capital_split B k target) [] t
  have hroot : cylinder [] = univ := by ext; simp [cylinder, history]
  rw [hroot, inter_univ, capital_initial, show μ.real univ = 1 by simp, mul_one] at hf
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
    (ENNReal.ofReal_le_ofReal hf)
```

#### uniform_agreement

Two decisions can only carry the same value, even across rounds and when a decider later stops.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L177)

```lean
theorem uniform_agreement (V : Valid T f input coin) (hf : 2 * f < n)
    {r s p q a b} (ha : T.Decided r p a) (hb : T.Decided s q b) : a = b := by
  have ordered : ∀ {r s p q a b}, r ≤ s → T.Decided r p a → T.Decided s q b → a = b := by
    intro r s p q a b hrs ha hb
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · obtain ⟨w, hw⟩ := ha
      obtain ⟨w', hw'⟩ := hb
      obtain ⟨A, _, hA, hAv⟩ := (V.finish hw).2.2.2.2.mp rfl
      obtain ⟨B, _, hB, hBb⟩ := (V.finish hw').2.2.2.2.mp rfl
      obtain ⟨p', hp'⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨q', hq'⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact proposal_unique V (hAv p' hp') (hBb q' hq')
    · obtain ⟨w, hw⟩ := hb
      exact (locked_finish V hf (locked_later V hf (decision_locks V ha) hlt) hw).1.symm
  rcases le_total r s with hrs | hsr
  · exact ordered hrs ha hb
  · exact (ordered hsr hb ha).symm
```

#### uniform_validity

Every value decided by any process was some process’s input. Unanimity locks the very first round.

[Lean source](../DistributedAlgorithms/IOA/AsyncBenOr.lean#L195)

```lean
theorem uniform_validity (V : Valid T f input coin) (hf : 2 * f < n)
    {r p v} (h : T.Decided r p v) : ∃ q, input q = v := by
  by_contra! no
  have hlock : T.Locked 0 (!v) := by
    intro q t b he
    have hb := congrArg Prod.snd (Option.some.inj (he.symm.trans (V.initial q)))
    cases v <;> cases hi : input q <;> simp_all
  obtain ⟨w, hw⟩ := h
  have bad := (locked_finish V hf (locked_later V hf hlock (Nat.zero_le r)) hw).1
  cases v <;> simp at bad
```

#### extend_all

Cofinal process and channel requests schedule every live actor and deliver each queued occurrence at its exact FIFO position.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximationSchedules.lean#L274)

```lean
/-- Legal finite crash-free prefixes can always be followed by a fair no-crash run. -/
theorem extend_all (N : AsyncNetProtocol n M V S) (q : Fin n)
    (steps : List (NetStep n)) (u : Fin n → V)
    (legal : N.AllEnabled (N.initConfig u) steps)
    (noCrash : ∀ p : Fin n, .crash p ∉ steps) :
    ∃ exec, N.LegalExec u exec ∧ ProcessFair exec ∧ N.DeliveryFair u exec ∧
      (∀ p, ¬ CrashedIn exec p) ∧
      (∀ t (ht : t < steps.length),
        exec t = steps[t] ∧ N.execConfig u exec t = N.runConfig (N.initConfig u) (steps.take t)) := by
  let g : Finset (Fin n) := Finset.univ
  have hq : q ∈ g := Finset.mem_univ _
  let exec := extend N q g steps u
  have hc (p : Fin n) : ¬ CrashedIn exec p :=
    fun h => noCrash p ((extend_crashed_iff N hq steps u p).mp h)
  have live (p : Fin n) : ¬ CrashedIn exec p ↔ p ∈ g := by simp [hc, g]
  obtain ⟨leg, pf, df⟩ := extend_fair N hq steps u legal live
  exact ⟨exec, leg, pf, df, hc, fun t ht =>
    ⟨extend_before N q g u ht, extend_prefix_state N q g steps u ht.le⟩⟩
```

#### no_approximate_agreement_at_half

At n ≤ 2f, two groups can each survive initial crashes of all actors in the other group. Delay inter-group deliveries in a no-crash run until both solo decisions have replayed.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximationLowerBound.lean#L96)

```lean
/-- When at least half of a population of two or more can crash, no
deterministic FIFO protocol solves approximate agreement over the reals.
The combined execution has no crashes and eventually delivers every queued
occurrence. In particular the two disagreeing decisions are by correct actors. -/
theorem no_approximate_agreement_at_half (N : AsyncNetProtocol n M ℝ S) {ε : ℝ}
    (hn : 2 ≤ n) (hbound : n ≤ 2*f) (positive : 0 < ε) : ¬ Solves N f ε := by
  classical
  intro sol
  obtain ⟨g,h,disj,⟨p,hp⟩,⟨q,hq⟩,budgetG,budgetH⟩ := half_partition hn hbound
  let u : Fin n → ℝ := fun i => if i ∈ g then 0 else ε+1
  obtain ⟨_,_,legalG,procG,crashG,decG⟩ := solo_decision N sol hp budgetG 0
  obtain ⟨_,_,legalH,procH,crashH,decH⟩ := solo_decision N sol hq budgetH (ε+1)
  have eqG : SameSide g (N.initConfig (fun _ => 0)) (N.initConfig u) :=
    sameSide_initConfig N (by intro i hi; simp [u, hi])
  have eqH : SameSide h (N.initConfig (fun _ => ε+1)) (N.initConfig u) :=
    sameSide_initConfig N (by
      intro i hi
      have hg : i ∉ g := fun hg => Finset.disjoint_left.mp disj hg hi
      simp [u, hg])
  obtain ⟨_,xs,legalXs,insideXs,enabledP,decP,_⟩ :=
    replay_solo_decision N legalG procG crashG eqG decG
  let left := xs ++ [.proc p]
  have insideLeft : ∀ a ∈ left, Internal g a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact insideXs a ha
    · have he : a = .proc p := by simpa using ha
      simpa [he, Internal] using hp
  have legalLeft : N.AllEnabled (N.initConfig u) left := by
    apply (allEnabled_append_local N _ _ _).mpr
    exact ⟨legalXs, enabledP, trivial⟩
  have rightStart :
      SameSide h (N.initConfig (fun _ => ε+1)) (N.runConfig (N.initConfig u) left) :=
    eqH.trans (sameSide_runConfig_of_disjoint N disj.symm _ insideLeft)
  obtain ⟨_,ys,legalYs,insideYs,enabledQ,decQ,_⟩ :=
    replay_solo_decision N legalH procH crashH rightStart decH
  let steps := (left ++ ys) ++ [.proc q]
  have legalSteps : N.AllEnabled (N.initConfig u) steps := by
    apply (allEnabled_append_local N _ _ _).mpr
    refine ⟨(allEnabled_append_local N _ _ _).mpr ⟨legalLeft,legalYs⟩, ?_, trivial⟩
    rwa [runConfig_append_local]
  have noCrash (i : Fin n) : .crash i ∉ steps := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact (insideLeft _ hm).elim
      · exact (insideYs _ hm).elim
    · simp at hm
  obtain ⟨exec,leg,pfair,dfair,correct,replay⟩ := extend_all N p steps u legalSteps noCrash
  have stepsP : steps = xs ++ .proc p :: (ys ++ [.proc q]) := by simp [steps, left, List.append_assoc]
  have first : N.execDecisionAt u exec xs.length = some (p,0) := by
    have ht : xs.length < steps.length := by rw [stepsP]; simp
    obtain ⟨act,pre⟩ := replay xs.length ht
    have act' : exec xs.length = .proc p := by
      rw [act]
      simpa only [steps, left, List.append_assoc, List.singleton_append] using
        marked_step xs (ys ++ [NetStep.proc q]) (.proc p)
    have pre' : N.execConfig u exec xs.length = N.runConfig (N.initConfig u) xs := by
      rw [pre, stepsP, take_marked]
    simpa [AsyncNetProtocol.execDecisionAt, act', pre'] using decP
  have second : N.execDecisionAt u exec (left ++ ys).length = some (q,ε+1) := by
    have ht : (left ++ ys).length < steps.length := by simp [steps]
    obtain ⟨act,pre⟩ := replay (left ++ ys).length ht
    have act' : exec (left ++ ys).length = .proc q := act.trans (marked_step _ [] _)
    have pre' : N.execConfig u exec (left ++ ys).length =
        N.runConfig (N.runConfig (N.initConfig u) left) ys := by
      rw [pre, show steps = (left ++ ys) ++ NetStep.proc q :: [] by rfl,
        take_marked, runConfig_append_local]
    rw [AsyncNetProtocol.execDecisionAt, act', pre']
    exact decQ
  have bound : AtMostKCrashes f exec := ⟨∅, by simp, fun i hi => (correct i hi).elim⟩
  have hag := sol.agrees u exec leg bound pfair dfair p q (correct p) (correct q)
    xs.length (left ++ ys).length 0 (ε+1) first second
  rw [sub_zero, abs_of_pos (by linarith)] at hag
  linarith
```

#### replay_solo_decision

Match local states and intra-group queues. Outbound messages may accumulate without changing either replay.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximationReplay.lean#L454)

```lean
/-- Decision replay corollary: if a solo execution of group `g` emits decision `some (i, v)`
at step `t`, then `i ∈ g` and from any configuration `d` side-equivalent to
`Net.initConfig inputs` there is a finite `g`-internal enabled prefix reaching a
configuration where `.proc i` is enabled and emits the same decision `some (i, v)`. -/
theorem replay_solo_decision {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) {g : Finset (Fin n)}
    {inputs : Fin n → V} {exec : ℕ → NetStep n}
    (hlegal : Net.LegalExec inputs exec)
    (hnoProcOut : ∀ t j, exec t = .proc j → j ∈ g)
    (hnoCrashIn : ∀ t j, exec t = .crash j → j ∉ g)
    {d : NetConfig n M State}
    (hd : SameSide g (Net.initConfig inputs) d)
    {t : ℕ} {i : Fin n} {v : V}
    (hdec : Net.execDecisionAt inputs exec t = some (i, v)) :
    i ∈ g ∧
    ∃ steps : List (NetStep n),
      Net.AllEnabled d steps ∧
      (∀ s ∈ steps, Internal g s) ∧
      Net.Enabled (Net.runConfig d steps) (.proc i) ∧
      Net.stepDecision (Net.runConfig d steps) (.proc i) = some (i, v) ∧
      SameSide g (Net.execConfig inputs exec t) (Net.runConfig d steps) := by
  have hproc : exec t = .proc i := stepDecision_eq_some_imp_proc Net hdec
  have hi : i ∈ g := hnoProcOut t i hproc
  rcases replay_solo_prefix Net hlegal hnoProcOut hnoCrashIn hd t with
    ⟨steps, hall, hint, hsame⟩
  have hInt : Internal g (.proc i) := hi
  have hen_c : Net.Enabled (Net.execConfig inputs exec t) (.proc i) := by
    simpa [hproc] using hlegal t
  have hen_d : Net.Enabled (Net.runConfig d steps) (.proc i) :=
    (enabled_iff_of_sameSide Net hsame hInt).mp hen_c
  have hdec_d : Net.stepDecision (Net.runConfig d steps) (.proc i) = some (i, v) := by
    rw [← stepDecision_eq_of_sameSide Net hsame hInt]
    simpa [AsyncNetProtocol.execDecisionAt, hproc] using hdec
  exact ⟨hi, steps, hall, hint, hen_d, hdec_d, hsame⟩
```

#### broadcast_eventually_delivered

Delivery fairness services the queued copy at its original FIFO ordinal.

[Lean source](../DistributedAlgorithms/IOA/AsyncDecisionComputability.lean#L124)

```lean
/-- Under full FIFO delivery fairness, every live atomic broadcast at step `t`
reaches the head of each destination queue at a strictly later delivery step `k`,
with `m` at the head of channel `(src, dst)` and delivery ordinal equal to
`deliveredCount exec src dst t` plus the pre-broadcast queue length. -/
theorem BroadcastProtocol.broadcast_eventually_delivered
    (P : BroadcastProtocol n M V State)
    (u : Fin n → V) (exec : Nat → NetStep n)
    (fair : P.toFIFO.DeliveryFair u exec)
    (t : Nat) (src : Fin n) (m : M) (next : State)
    (step : exec t = .proc src)
    (alive : (P.toFIFO.execConfig u exec t).crashed src = false)
    (broadcast : P.stepOp src ((P.toFIFO.execConfig u exec t).locals src) = .broadcast m next) :
    ∀ dst : Fin n,
      ∃ k : Nat,
        t < k ∧
        exec k = .deliver src dst ∧
        ((P.toFIFO.execConfig u exec k).queues (src, dst)).head? = some m ∧
        deliveredCount exec src dst k =
          deliveredCount exec src dst t +
            ((P.toFIFO.execConfig u exec t).queues (src, dst)).length := by
  intro dst
  have hq :
      (P.toFIFO.execConfig u exec (t + 1)).queues (src, dst) =
        (P.toFIFO.execConfig u exec t).queues (src, dst) ++ [m] := by
    change (P.toFIFO.stepConfig (P.toFIFO.execConfig u exec t) (exec t)).queues (src, dst) = _
    rw [step]
    exact P.broadcast_queues (P.toFIFO.execConfig u exec t) src dst m next alive broadcast
  have hp :
      ((P.toFIFO.execConfig u exec t).queues (src, dst)).length <
        ((P.toFIFO.execConfig u exec (t + 1)).queues (src, dst)).length := by
    rw [hq, List.length_append]
    exact Nat.lt_succ_self _
  have hat :
      ((P.toFIFO.execConfig u exec (t + 1)).queues (src, dst))[
        ((P.toFIFO.execConfig u exec t).queues (src, dst)).length]'hp = m := by
    have hget : ∀ (l₁ l₂ : List M) (h : l₁ = l₂) (i : Nat) (hi : i < l₁.length),
        l₁[i]'hi = l₂[i]'(h ▸ hi) := by
      intro _ _ h _ _
      cases h
      rfl
    have getElem_append_singleton (l : List M) (h : l.length < (l ++ [m]).length) :
        (l ++ [m])[l.length]'h = m := by
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih (Nat.lt_of_succ_lt_succ h)
    rw [hget _ _ hq _ hp]
    exact getElem_append_singleton _ _
  have hcount :
      deliveredCount exec src dst (t + 1) = deliveredCount exec src dst t := by
    simp [deliveredCount, step]
  obtain ⟨k, hk, hdeliver, hord, hhead⟩ :=
    fair src dst (t + 1) ((P.toFIFO.execConfig u exec t).queues (src, dst)).length hp
  exact ⟨k, hk, hdeliver, hat ▸ hhead, hcount ▸ hord⟩
```

#### broadcast_queues

Every atomic fan-out places a distinct occurrence in each destination FIFO.

[Lean source](../DistributedAlgorithms/IOA/AsyncDecisionComputability.lean#L116)

```lean
/-- Every broadcast appends exactly one occurrence to each receiver's queue. -/
theorem BroadcastProtocol.broadcast_queues (P : BroadcastProtocol n M V State)
    (c : NetConfig n M State) (src dst : Fin n) (m : M) (next : State)
    (alive : c.crashed src = false)
    (broadcast : P.stepOp src (c.locals src) = .broadcast m next) :
    ((P.toFIFO).stepConfig c (.proc src)).queues (src, dst) = c.queues (src, dst) ++ [m] := by
  simp [AsyncNetProtocol.stepConfig, BroadcastProtocol.toFIFO, alive, broadcast, msgsFor_finRange]
```

#### compile_solves

One-crash FIFO task safety and termination imply the corresponding scheduled atomic read/write contract.

[Lean source](../DistributedAlgorithms/IOA/AsyncDecisionComputability.lean#L31)

```lean
/-- Compile any one-crash FIFO decision task to atomic read/write memory.
The same allowed vector completes the observed decisions, with actor identities
unchanged. A cofinal actor stays correct in the fair network projection. -/
theorem compile_solves {D : DecisionMapping n V} {net : AsyncNetProtocol n M V State}
    (hn : 0 < n) (h : Solves D net 1) :
    SharedMemory.ReadWriteDecisionMapping.ScheduledSolution D (compileNetToRW net hn) := by
  constructor
  · intro u σ
    obtain ⟨exec, legal, obs⟩ := fifo_projection net hn u σ
    obtain ⟨y, allowed, decisions⟩ := h.safety u exec legal
    refine ⟨y, allowed, ?_⟩
    intro t v decision
    obtain ⟨k, hk⟩ := (obs (σ t) v).mp ⟨t, rfl, decision⟩
    exact decisions k (σ t) v hk
  · intro u σ stopped card cofinal i hi
    obtain ⟨exec, legal, crashes, fair, deliver, crash, obs⟩ :=
      fair_fifo_projection net hn u σ stopped card cofinal
    have correct : ¬ CrashedIn exec i := fun hc => (crash i).mp hc hi
    obtain ⟨t, v, ht⟩ := h.progress u exec legal crashes fair deliver i correct
    obtain ⟨r, hr, decision⟩ := (obs i v).mpr ⟨t, ht⟩
    exact ⟨r, hr, v, decision⟩
```

#### connected_submapping_of_broadcast_solution

Simulate atomic fan-out by a finite batch on the same set of participants.

[Lean source](../DistributedAlgorithms/IOA/AsyncDecisionComputability.lean#L178)

```lean
/-- The computability condition applies to the atomic fan-out specialization,
with no separate bound on batch size beyond its fixed finite population. -/
theorem connected_submapping_of_broadcast_solution
    {D : DecisionMapping n V} {P : BroadcastProtocol n M V State}
    (hn : 0 < n) (h : Solves D P.toFIFO 1) :
    ∃ D' : DecisionMapping n V,
      (∀ u y, D'.allowed u y → D.allowed u y) ∧
      (∀ u u', DiffersAtOne u u' →
        ∃ y y', D'.allowed u y ∧ D'.allowed u' y' ∧ DiffersAtMostOne y y') ∧
      (∀ u, VectorGraphConnected (D'.allowed u)) :=
  connected_submapping_of_one_crash_solution hn h
```

#### connected_submapping_of_one_crash_solution

A single nonempty submapping satisfies both Hamming-1 fiber connectivity and the adjacent-input condition.

[Lean source](../DistributedAlgorithms/IOA/AsyncDecisionComputability.lean#L53)

```lean
/-- Lynch §21.7's necessary condition in the separate-action FIFO model.
Both conclusions hold on a single nonempty submapping of the task. -/
theorem connected_submapping_of_one_crash_solution
    {D : DecisionMapping n V} {net : AsyncNetProtocol n M V State}
    (hn : 0 < n) (h : Solves D net 1) :
    ∃ D' : DecisionMapping n V,
      (∀ u y, D'.allowed u y → D.allowed u y) ∧
      (∀ u u', DiffersAtOne u u' →
        ∃ y y', D'.allowed u y ∧ D'.allowed u' y' ∧ DiffersAtMostOne y y') ∧
      (∀ u, VectorGraphConnected (D'.allowed u)) :=
  SharedMemory.ReadWriteDecisionMapping.scheduled_theorem_12_15 D _
    (compile_solves hn h)
```

#### eventualStrongAccuracy_iff_correct_processes

After stabilization every correct observer stops suspecting every correct process.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetector.lean#L82)

```lean
/-- After the last crash, eventual strong accuracy need only be tested
between correct processes. -/
theorem eventualStrongAccuracy_iff_correct_processes (h : History n) :
    h.EventualStrongAccuracy ↔
      ∃ T, ∀ t ≥ T, ∀ p, h.Correct p → ∀ q, h.Correct q → ¬ h.suspects t q p := by
  constructor
  · rintro ⟨T, haccurate⟩
    exact ⟨T, fun t ht p hp q hq => haccurate t ht p (hp t) q (hq t)⟩
  · rintro ⟨T, haccurate⟩
    obtain ⟨U, hstable⟩ := h.eventually_alive_iff_correct
    refine ⟨max T U, fun t ht p hp q hq => ?_⟩
    exact haccurate t ((le_max_left _ _).trans ht)
      p ((hstable t ((le_max_right _ _).trans ht) p).mp hp)
      q ((hstable t ((le_max_right _ _).trans ht) q).mp hq)
```

#### eventualWeakAccuracy_iff_correct_observers

After stabilization every correct observer stops suspecting one common correct process.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetector.lean#L97)

```lean
/-- The eventual weak accuracy tests at surviving observers and at then-live
observers are equivalent for a finite crash-stop population. -/
theorem eventualWeakAccuracy_iff_correct_observers (h : History n) :
    h.EventualWeakAccuracy ↔
      ∃ p, h.Correct p ∧ ∃ T, ∀ t ≥ T, ∀ q, h.Correct q → ¬ h.suspects t q p := by
  constructor
  · rintro ⟨p, hp, T, haccurate⟩
    exact ⟨p, hp, T, fun t ht q hq => haccurate t ht q (hq t)⟩
  · rintro ⟨p, hp, T, haccurate⟩
    obtain ⟨U, hstable⟩ := h.eventually_alive_iff_correct
    refine ⟨p, hp, max T U, fun t ht q hq => ?_⟩
    exact haccurate t ((le_max_left _ _).trans ht) q
      ((hstable t ((le_max_right _ _).trans ht) q).mp hq)
```

#### eventually_alive_iff_correct

After the last crash, each live actor is correct. Crash-stop monotonicity and finiteness supply the cutoff.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetector.lean#L68)

```lean
/-- A finite population has a time after which only correct actors are alive. -/
theorem eventually_alive_iff_correct (h : History n) :
    ∃ T, ∀ t ≥ T, ∀ p, h.alive t p ↔ h.Correct p := by
  classical
  have cutoff (p : Fin n) : ∃ t, h.alive t p → h.Correct p := by
    by_cases hp : h.Correct p
    · exact ⟨0, fun _ => hp⟩
    · obtain ⟨t, ht⟩ := not_forall.mp hp
      exact ⟨t, fun ha => (ht ha).elim⟩
  choose bound hbound using cutoff
  refine ⟨Finset.univ.sup bound, fun t ht p => ⟨?_, fun hc => hc t⟩⟩
  exact fun ha => hbound p
    (h.alive_mono ((Finset.le_sup (f := bound) (Finset.mem_univ p)).trans ht) ha)
```

#### strongCompleteness_iff_common_cutoff

A finite population has finitely many target-observer pairs, so one time bound works for them all.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetector.lean#L44)

```lean
/-- Per-pair completeness yields a single deadline for a finite population. -/
theorem strongCompleteness_iff_common_cutoff (h : History n) :
    h.StrongCompleteness ↔
      ∃ T, ∀ p, ¬ h.Correct p → ∀ q, h.Correct q →
        ∀ t ≥ T, h.suspects t q p := by
  constructor
  · intro hc
    classical
    have bound (pq : Fin n × Fin n) :
        ∃ T, ∀ t ≥ T, ¬ h.Correct pq.1 → h.Correct pq.2 →
          h.suspects t pq.2 pq.1 := by
      by_cases hp : h.Correct pq.1
      · exact ⟨0, fun _ _ hn _ => (hn hp).elim⟩
      by_cases hq : h.Correct pq.2
      · obtain ⟨T, hT⟩ := hc pq.1 hp pq.2 hq
        exact ⟨T, fun t ht _ _ => hT t ht⟩
      · exact ⟨0, fun _ _ _ hy => (hq hy).elim⟩
    choose cutoff hcutoff using bound
    refine ⟨Finset.univ.sup cutoff, fun p hp q hq t ht => ?_⟩
    exact hcutoff (p, q) t
      ((Finset.le_sup (f := cutoff) (Finset.mem_univ (p, q))).trans ht) hp hq
  · rintro ⟨T, hT⟩ p hp q hq
    exact ⟨T, hT p hp q hq⟩
```

#### all_correct_reach_round

A correct coordinator can obtain the two majorities. If the coordinator crashes, completeness lets each correct participant leave the round.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L605)

```lean
/-- **Unblocked-Rounds Progress Theorem**: Conditional on no correct process deciding,
strong completeness and a surviving majority imply every correct process enters every
round `r ≥ 1`. -/
theorem all_correct_reach_round (F : Fair e)
    (hComp : h.StrongCompleteness)
    (hMaj : CorrectMajority h)
    (hno : ∀ p, h.Correct p → ∀ v t, ¬ e.decided p v t) :
    ∀ r, 1 ≤ r → ∀ p, h.Correct p → ∃ v ts t, e.sentP1 p r v ts t := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro p hp
      exact F.fair_start hp (hno _ hp)
    | succ m =>
      exact e.correct_advance_round F hComp hMaj hno (by omega : 1 ≤ m + 1)
        (ih (by omega : 1 ≤ m + 1))
```

#### consensus_correctness

Strong completeness, eventual weak accuracy, a strict majority of correct processes, channel and broadcast delivery, and local fairness give termination in addition to uniform safety.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L717)

```lean
/-- Full Chandra–Toueg Theorem 3 / Lynch §21.4 correctness: uniform validity, uniform
agreement, one-shot integrity, and termination under ◇S (strong completeness + eventual
weak accuracy) and a strict majority of correct processes. -/
theorem consensus_correctness (F : Fair e)
    (hComp : h.StrongCompleteness)
    (hAcc : h.EventualWeakAccuracy)
    (hMaj : CorrectMajority h) :
    (∀ p v t, e.decided p v t → ∃ q : Fin n, v = input q) ∧
    (∀ p1 p2 v1 v2 t1 t2, e.decided p1 v1 t1 → e.decided p2 v2 t2 → v1 = v2) ∧
    (∀ p v1 v2 t1 t2, e.decided p v1 t1 → e.decided p v2 t2 → v1 = v2 ∧ t1 = t2) ∧
    (∀ p, h.Correct p → ∃ v t, e.decided p v t) :=
  ⟨fun _ _ _ hdec => e.uniform_validity hdec,
   fun _ _ _ _ _ _ h1 h2 => e.uniform_agreement h1 h2,
   fun _ _ _ _ _ h1 h2 => e.one_shot_integrity h1 h2,
   e.termination F hComp hAcc hMaj⟩
```

#### consensus_safety

Even processes that crash later decide at most once and agree on a process’s initial input value. The proof does not need reliable delivery, detector accuracy, or detector completeness.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L707)

```lean
/-- Safety package (independent of failure-detector accuracy, completeness, and correct
majority): uniform validity, uniform agreement, and one-shot integrity. -/
theorem consensus_safety :
    (∀ p v t, e.decided p v t → ∃ q : Fin n, v = input q) ∧
    (∀ p1 p2 v1 v2 t1 t2, e.decided p1 v1 t1 → e.decided p2 v2 t2 → v1 = v2) ∧
    (∀ p v1 v2 t1 t2, e.decided p v1 t1 → e.decided p v2 t2 → v1 = v2 ∧ t1 = t2) :=
  ⟨fun _ _ _ hdec => e.uniform_validity hdec,
   fun _ _ _ _ _ _ h1 h2 => e.uniform_agreement h1 h2,
   fun _ _ _ _ _ h1 h2 => e.one_shot_integrity h1 h2⟩
```

#### locked_forces_proposals

The old ACK quorum intersects each later input quorum. A shared participant reports a stamp at least as high as the lock, so the maximal report carries the locked value.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L436)

```lean
/-- **Locking Theorem**: If round `r0` is locked on `v0`, then every proposal in every
round `r ≥ r0` equals `v0`. -/
theorem locked_forces_proposals {r0 r : ℕ} {v0 v : V} {t : ℕ}
    (hlock : e.Locked r0 v0) (hle : r0 ≤ r) (hprop : e.proposed r v t) :
    v = v0 := by
  let P : ℕ → Prop := fun r => r0 ≤ r → ∀ v t, e.proposed r v t → v = v0
  suffices hP : P r from hP hle v t hprop
  refine Nat.strongRecOn (motive := P) r ?_
  intro r ih hle v t hprop
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · obtain ⟨⟨t0, hprop0⟩, _⟩ := hlock
    exact (e.proposed_unique hprop hprop0).1
  · obtain ⟨⟨t0, hprop0⟩, Q_ack, hQ_ack_card, hQ_ack⟩ := hlock
    have hr0_pos : 1 ≤ r0 := (e.proposed_spec hprop0).1
    obtain ⟨_, _, _, Q1, val, st, hQ1_card, hQ1_recv, qstar, hqstar, hval, hmax⟩ :=
      e.proposed_spec hprop
    obtain ⟨q0, hq0_ack, hq0_Q1⟩ := quorum_inter_nonempty hQ_ack_card hQ1_card
    obtain ⟨t_rep0, hack0⟩ := hQ_ack q0 hq0_ack
    obtain ⟨tq0, _, hrecv0⟩ := hQ1_recv q0 hq0_Q1
    obtain ⟨_, _, ts0, _, hsp0⟩ := e.recvP1_origin hrecv0
    have hst0_ge : r0 ≤ st q0 := e.sentP1_ts_ge_of_ack hack0 hlt hsp0
    have hst_star_ge : r0 ≤ st qstar := Nat.le_trans hst0_ge (hmax q0 hq0_Q1)
    obtain ⟨tqs, _, hrecvs⟩ := hQ1_recv qstar hqstar
    obtain ⟨_, _, tss, _, hsps⟩ := e.recvP1_origin hrecvs
    have hst_star_lt : st qstar < r := e.sentP1_ts_lt hsps
    rcases e.sentP1_provenance hsps with ⟨hst_zero, _⟩ | ⟨_, t', hprop'⟩
    · omega
    · rw [← hval]
      exact ih (st qstar) hst_star_lt hst_star_ge (val qstar) t' hprop'
```

#### no_nack_in_accurate_round

A sufficiently late round with the protected coordinator cannot receive a NACK, including from a participant that will crash later.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L625)

```lean
/-- **No-NACK Guard in an Accurate Round**: Once `r ≥ T` and `coord r = cstar` is never
suspected by any alive process at times `t ≥ T`, no process (not even one that crashes
later) can send a `NACK` in round `r`, because every reply in round `r` occurs at `t ≥ r ≥ T`
while the sender is alive. -/
lemma no_nack_in_accurate_round
    {cstar : Fin n} {T r : ℕ}
    (hacc : ∀ t ≥ T, ∀ q, h.alive t q → ¬ h.suspects t q cstar)
    (hrT : T ≤ r) (hrc : coord hpos r = cstar) :
    ∀ q t, ¬ e.sentReply q r false t := by
  intro q t hnack
  have hge : r ≤ t := e.sentReply_time_ge hnack
  obtain ⟨_, halive, _, hsusp⟩ := e.sentReply_spec hnack
  rw [hrc] at hsusp
  exact hacc t (Nat.le_trans hrT hge) q halive hsusp
```

#### quorum_inter_nonempty

Two sets containing more than half the population share a process. Their members are distinct sender identities.

[Lean source](../DistributedAlgorithms/IOA/AsyncFailureDetectorConsensus.lean#L56)

```lean
/-- Any two strict-majority quorums over `Fin n` have a common member. -/
lemma quorum_inter_nonempty {n : ℕ} {Q1 Q2 : Finset (Fin n)}
    (h1 : 2 * Q1.card > n) (h2 : 2 * Q2.card > n) :
    ∃ q : Fin n, q ∈ Q1 ∧ q ∈ Q2 := by
  by_contra h
  have hdisj : Disjoint Q1 Q2 :=
    Finset.disjoint_left.mpr (fun q hq1 hq2 => h ⟨q, hq1, hq2⟩)
  have hunion : (Q1 ∪ Q2).card = Q1.card + Q2.card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (Q1 ∪ Q2).card ≤ n := by
    have hsub : (Q1 ∪ Q2).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hsub
    exact hsub
  omega
```

#### decide_known_upper_bound

Before each ratification witness, monotonicity bounds the actor's known inputs. After the witness, old broadcasts from known stopped senders are ignored, and all other broadcasts obey the same bound.

[Lean source](../DistributedAlgorithms/IOA/AsyncPerfectFailureDetector.lean#L1250)

```lean
/-- **Key safety bound**: if actor `i₁` decides at time `t₁` with pair
`P₁ = (W₁, S₁)`, then for every time `t` and every actor `p ∉ S₁`,
`(E.state t p).known ⊆ W₁`.

Proof by strong induction on absolute time `t`:
- Before or at `p`'s ratification witness time `w ≤ t₁`, monotonicity bounds
  `p`'s knowledge by `W₁`.
- At and after `w`, `S₁ ⊆ (E.state t p).stopped`, so `p` ignores all messages
  from senders in `S₁`, while messages from senders outside `S₁` were broadcast
  strictly earlier and are bounded by the strong induction hypothesis; a local
  `init p` cannot add anything outside `W₁` since `p ∈ W₁` already holds from
  `p`'s witness. -/
lemma decide_known_upper_bound (E : Execution n V) {t₁ : ℕ} {i₁ : Fin n}
    (hdec : E.act t₁ = Action.decide i₁) :
    ∀ t, ∀ p, p ∉ (E.state t₁ i₁).stopped →
      (E.state t p).known ⊆ (E.state t₁ i₁).known := by
  have hstep₁ := E.step t₁
  rw [hdec] at hstep₁
  rcases hstep₁ with ⟨_, _, _, hcov₁, _⟩
  have hwit : ∀ p, p ∉ (E.state t₁ i₁).stopped →
      ∃ w ≤ t₁, (E.state w p).pair = (E.state t₁ i₁).pair ∧
        p ∈ (E.state t₁ i₁).known := by
    intro p hp
    have hmem_union : p ∈ (E.state t₁ i₁).stopped ∪ (E.state t₁ i₁).ratified := by
      rw [hcov₁]
      exact Finset.mem_univ p
    have hrat : p ∈ (E.state t₁ i₁).ratified := by
      rcases Finset.mem_union.mp hmem_union with h | h
      · exact (hp h).elim
      · exact h
    rcases E.ratified_time_witness hrat with ⟨w, hwle, hwpair, _, hpknown⟩
    exact ⟨w, hwle, hwpair, hpknown⟩
  intro t
  refine Nat.strongRecOn t fun t ih p hp => ?_
  cases t with
  | zero =>
    rw [E.init_state]
    exact Finset.empty_subset _
  | succ t =>
    rcases hwit p hp with ⟨w, _, hwpair, hpknown⟩
    by_cases htw : t + 1 ≤ w
    · have hsub : (E.state (t + 1) p).known ⊆ (E.state w p).known := E.known_mono htw p
      have hwk : (E.state w p).known = (E.state t₁ i₁).known :=
        congrArg InfoPair.known hwpair
      rwa [hwk] at hsub
    · have hwt : w ≤ t := by omega
      have hih_t : (E.state t p).known ⊆ (E.state t₁ i₁).known :=
        ih t (Nat.lt_succ_self t) p hp
      have hstep := E.step t
      cases hact : E.act t with
      | init k =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk
          simp only [setProc_self]
          exact Finset.insert_subset_iff.mpr ⟨hpknown, hih_t⟩
        · simp only [setProc_ne _ hpk]; exact hih_t
      | informStopped k l =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk; simp only [setProc_self]; exact hih_t
        · simp only [setProc_ne _ hpk]; exact hih_t
      | broadcast k m =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']; exact hih_t
      | receive k q sendTime m =>
        rw [hact] at hstep; rcases hstep with ⟨_, hprior, hauth, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk
          simp only [setProc_self]
          by_cases hq : q ∈ (E.state t₁ i₁).stopped
          · have hws : (E.state t₁ i₁).stopped = (E.state w p).stopped :=
              (congrArg InfoPair.stopped hwpair).symm
            have hq_stop : q ∈ (E.state t p).stopped :=
              E.stopped_mono hwt p (hws ▸ hq)
            rw [recvUpdate_of_mem_stopped hq_stop]
            exact hih_t
          · have hbq := E.broadcast_spec hauth
            have hm_sub : m.known ⊆ (E.state t₁ i₁).known := by
              have hmk : m.known = (E.state sendTime q).known :=
                congrArg InfoPair.known hbq.2.2
              rw [hmk]
              exact ih sendTime (by omega) q hq
            exact recvUpdate_known_subset_union.trans (Finset.union_subset hih_t hm_sub)
        · simp only [setProc_ne _ hpk]; exact hih_t
      | decide k =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk; simp only [setProc_self]; exact hih_t
        · simp only [setProc_ne _ hpk]; exact hih_t
      | stop k =>
        rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk; simp only [setProc_self]; exact hih_t
        · simp only [setProc_ne _ hpk]; exact hih_t
      | stutter =>
        rw [hact] at hstep; rw [hstep]; exact hih_t
```

#### theorem_21_8

Every decision is valid and uniform, each port decides at most once, and every correct initialized port decides in a fair execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncPerfectFailureDetector.lean#L1765)

```lean
/-- **Lynch (1996), Theorem 21.8**: `PerfectFDAgreement` solves uniform
wait-free consensus in the asynchronous crash-stop model with a perfect failure
detector `P` for any finite `Fin n` actors and any value type `V`. -/
theorem theorem_21_8 (E : Execution n V)
    (hfair : E.Fair) (hinit : E.AllCorrectInitialized) :
    E.Validity ∧
    E.UnanimousValidity ∧
    E.DecisionIntegrity ∧
    E.UniformAgreement ∧
    E.WaitFreeTermination ∧
    E.detectorHistory.StrongCompleteness ∧ E.detectorHistory.StrongAccuracy :=
  ⟨E.validity, E.unanimous_validity, E.decision_integrity,
   E.uniform_agreement, E.wait_free_termination hfair hinit,
   E.detectorHistory_perfect hfair⟩
```

#### wait_free_termination

Fair delivery makes stable information pairs converge among correct ports. Exact matches ratify the pair, and perfect reports account for crashed ports.

[Lean source](../DistributedAlgorithms/IOA/AsyncPerfectFailureDetector.lean#L1572)

```lean
theorem wait_free_termination (E : Execution n V)
    (hfair : E.Fair) (hinitAll : E.AllCorrectInitialized) :
    E.WaitFreeTermination := by
  classical
  obtain ⟨T_crash, hcrash⟩ := E.eventually_alive_iff_correct
  obtain ⟨T_init, hinit⟩ := E.eventually_all_correct_inited hinitAll
  obtain ⟨T_noinf, hnoinf⟩ := E.eventually_no_informStopped
  obtain ⟨T_pair, hpair⟩ := E.eventually_pair_stable
  let T_stab := max (max T_crash T_init) (max T_noinf T_pair)
  have hT_init : T_init ≤ T_stab := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_noinf : T_noinf ≤ T_stab := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_pair : T_pair ≤ T_stab := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Properties holding throughout the stable suffix `t ≥ T_stab`:
  have hinit_stab : ∀ t ≥ T_stab, ∀ p, E.Correct p → (E.state t p).inited = true :=
    fun t ht p hp => hinit t (le_trans hT_init ht) p hp
  have hnoinf_stab : ∀ t ≥ T_stab, ∀ i j, E.act t ≠ Action.informStopped i j :=
    fun t ht i j => hnoinf t (le_trans hT_noinf ht) i j
  have hpair_stab : ∀ t ≥ T_stab, ∀ p, (E.state t p).pair = (E.state T_stab p).pair := by
    intro t ht p
    have h1 := hpair t (le_trans hT_pair ht) p
    have h2 := hpair T_stab hT_pair p
    exact h1.trans h2.symm
  -- (1) In the stable suffix, `ratified` never shrinks at any correct actor.
  have hrat_step : ∀ t ≥ T_stab, ∀ i, E.Correct i →
      (E.state t i).ratified ⊆ (E.state (t + 1) i).ratified := by
    intro t ht i hi
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hnotInit, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik
        have hin := hinit_stab t ht i hi
        rw [hin] at hnotInit
        exact Bool.noConfusion hnotInit
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | informStopped k l =>
      exact (hnoinf_stab t ht k l hact).elim
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    | receive k j sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self]
        have hpeq : (recvUpdate i j m (E.state t i)).pair = (E.state t i).pair := by
          have h1 := hpair_stab (t + 1) (by omega) i
          have h2 := hpair_stab t ht i
          have hnext : (E.state (t + 1) i).pair = (E.state t i).pair := h1.trans h2.symm
          rwa [hs', setProc_self] at hnext
        exact recvUpdate_ratified_subset_of_pair_eq hpeq
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik; simp only [setProc_self]; exact Finset.Subset.rfl
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik; simp only [setProc_self]; exact Finset.Subset.rfl
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | stutter =>
      rw [hact] at hstep; rw [hstep]
  have hrat_mono : ∀ {s t : ℕ}, T_stab ≤ s → s ≤ t → ∀ i, E.Correct i →
      (E.state s i).ratified ⊆ (E.state t i).ratified := by
    intro s t hTs hst i hi
    induction hst with
    | refl => exact Finset.Subset.rfl
    | step hle ih => exact ih.trans (hrat_step _ (le_trans hTs hle) i hi)
  -- (2) Mutual broadcast and reliable delivery imply all correct peers share
  -- the exact same stable `(known, stopped)` pair.
  have hpair_le_peer : ∀ i j, E.Correct i → E.Correct j →
      (E.state T_stab j).pair ≤ (E.state T_stab i).pair := by
    intro i j hi hj
    have hena_j : ∀ t ≥ T_stab, (E.state t j).alive = true ∧ (E.state t j).inited = true :=
      fun t ht => ⟨hj t, hinit_stab t ht j hj⟩
    obtain ⟨s, hs_ge, hbs⟩ := hfair.broadcast j T_stab hena_j
    have hms : (E.state s j).pair = (E.state T_stab j).pair := hpair_stab s hs_ge j
    rw [hms] at hbs
    obtain ⟨t, hts, hrecv⟩ := hfair.reliable_delivery s j (E.state T_stab j).pair hbs i hi
    have ht_ge : T_stab ≤ t := le_trans hs_ge (Nat.le_of_lt hts)
    have hstep := E.step t; rw [hrecv] at hstep
    rcases hstep with ⟨_, _, _, hs'⟩
    have hj_not_stop : j ∉ (E.state t i).stopped := by
      intro hmem
      have hdead := E.stopped_sound t i j hmem
      have halive := hj t
      rw [hdead] at halive
      exact Bool.noConfusion halive
    have hle := le_recvUpdate_pair (i := i) (m := (E.state T_stab j).pair) hj_not_stop
    have hnext_eq : (recvUpdate i j (E.state T_stab j).pair (E.state t i)).pair =
        (E.state T_stab i).pair := by
      have h1 := hpair_stab (t + 1) (by omega) i
      rwa [hs', setProc_self] at h1
    rwa [hnext_eq] at hle
  have hpair_eq_peer : ∀ i j, E.Correct i → E.Correct j →
      (E.state T_stab j).pair = (E.state T_stab i).pair :=
    fun i j hi hj => InfoPair.le_antisymm (hpair_le_peer i j hi hj) (hpair_le_peer j i hj hi)
  -- (3) Every failed port is already in every correct port's `stopped` set by `T_stab`.
  have hfailed_stopped : ∀ i j, E.Correct i → ¬ E.Correct j →
      ∀ t ≥ T_stab, j ∈ (E.state t i).stopped := by
    intro i j hi hj t ht
    obtain ⟨s, hs⟩ := hfair.detector_completeness j hj i hi
    have hs_lt : s < T_stab := by
      by_cases hlt : s < T_stab
      · exact hlt
      · exact (hnoinf_stab s (by omega) i j hs).elim
    have hstep := E.step s; rw [hs] at hstep
    rcases hstep with ⟨_, _, _, hs'⟩
    have hmem : j ∈ (E.state (s + 1) i).stopped := by
      rw [hs', setProc_self]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    exact E.stopped_mono (by omega : s + 1 ≤ t) i hmem
  -- (4) Every correct peer `j` eventually enters and stays in every correct port `i`'s `ratified`.
  have hcorrect_ratified : ∀ i j, E.Correct i → E.Correct j →
      ∃ u ≥ T_stab, ∀ t ≥ u, j ∈ (E.state t i).ratified := by
    intro i j hi hj
    have hena_j : ∀ t ≥ T_stab, (E.state t j).alive = true ∧ (E.state t j).inited = true :=
      fun t ht => ⟨hj t, hinit_stab t ht j hj⟩
    obtain ⟨s, hs_ge, hbs⟩ := hfair.broadcast j T_stab hena_j
    have hms : (E.state s j).pair = (E.state T_stab j).pair := hpair_stab s hs_ge j
    rw [hms] at hbs
    obtain ⟨t, hts, hrecv⟩ := hfair.reliable_delivery s j (E.state T_stab j).pair hbs i hi
    have ht_ge : T_stab ≤ t := le_trans hs_ge (Nat.le_of_lt hts)
    have hstep := E.step t; rw [hrecv] at hstep
    rcases hstep with ⟨_, _, _, hs'⟩
    have hj_not_stop : j ∉ (E.state t i).stopped := by
      intro hmem
      have hdead := E.stopped_sound t i j hmem
      have halive := hj t
      rw [hdead] at halive
      exact Bool.noConfusion halive
    have hmeq : (E.state T_stab j).pair = (E.state t i).pair :=
      (hpair_eq_peer i j hi hj).trans (hpair_stab t ht_ge i).symm
    have hmem : j ∈ (E.state (t + 1) i).ratified := by
      rw [hs', setProc_self, recvUpdate_of_eq hj_not_stop hmeq]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    refine ⟨t + 1, by omega, fun u hu => ?_⟩
    exact hrat_mono (by omega) hu i hi hmem
  -- (5) Combine across all `j : Fin n` to obtain permanent full coverage for `i`,
  -- then apply weak fairness of `decide`.
  intro i hi
  have hcov_each : ∀ j : Fin n,
      ∃ u ≥ T_stab, ∀ t ≥ u, j ∈ (E.state t i).stopped ∪ (E.state t i).ratified := by
    intro j
    by_cases hj : E.Correct j
    · obtain ⟨u, hu_ge, hu⟩ := hcorrect_ratified i j hi hj
      exact ⟨u, hu_ge, fun t ht => Finset.mem_union.mpr (Or.inr (hu t ht))⟩
    · exact ⟨T_stab, le_refl _, fun t ht =>
        Finset.mem_union.mpr (Or.inl (hfailed_stopped i j hi hj t ht))⟩
  choose rtime hrtime using hcov_each
  let T_cov := max T_stab (Finset.univ.sup rtime)
  have hTcov_ge : T_stab ≤ T_cov := le_max_left _ _
  have hcov : ∀ t ≥ T_cov, (E.state t i).stopped ∪ (E.state t i).ratified = Finset.univ := by
    intro t ht
    refine Finset.ext fun j => ⟨fun _ => Finset.mem_univ j, fun _ => ?_⟩
    have hj_le : rtime j ≤ t :=
      le_trans (le_trans (Finset.le_sup (f := rtime) (Finset.mem_univ j)) (le_max_right _ _)) ht
    exact (hrtime j).2 t hj_le
  exact Classical.byContradiction fun hno => by
    have hnone : ∀ t, (E.state t i).decided = none := by
      intro t
      cases hd : (E.state t i).decided with
      | none => rfl
      | some v => exact (hno ⟨t, v, hd⟩).elim
    have hena : ∀ t ≥ T_cov, DecideEnabled (E.state t i) := by
      intro t ht
      have hts : T_stab ≤ t := le_trans hTcov_ge ht
      refine ⟨hi t, hnone t, ?_, hcov t ht⟩
      exact ⟨i, E.inited_imp_self_known (hinit_stab t hts i hi)⟩
    obtain ⟨t, _, hdec⟩ := hfair.decide_weak_fairness i T_cov hena
    have hstep := E.step t; rw [hdec] at hstep
    rcases hstep with ⟨_, _, hne, _, hs'⟩
    have hsome : (E.state (t + 1) i).decided =
        some (E.input (leastMem (E.state t i).known hne)) := by
      rw [hs', setProc_self]
    rw [hnone (t + 1)] at hsome
    contradiction
```

#### decision_cardinality

A smaller decision must be an input absent from the quorum that chose the greatest decision. The excluded senders bound the number of smaller outputs.

[Lean source](../DistributedAlgorithms/IOA/AsyncSetAgreement.lean#L79)

```lean
/-- Any set of decisions, including those by actors that later stop,
is confined to the first `f + 1` input ranks. -/
theorem decision_cardinality (e : Execution n) (inputs : Fin n → V)
    (values : Finset V) (actual : ∀ v ∈ values, ∃ q t, Decides e f inputs q t v) :
    values.card ≤ f + 1 := by
  by_contra! hlarge
  have hne : values.Nonempty := Finset.card_pos.mp (by omega)
  let v := values.max' hne
  obtain ⟨q, t, hd⟩ := actual v (Finset.max'_mem _ _)
  let earlier := values.erase v
  have inclusion : earlier ⊆ ((Finset.univ : Finset (Fin n)) \ heard e q t).image inputs := by
    intro w hw
    have different := (Finset.mem_erase.mp hw).1
    have member := (Finset.mem_erase.mp hw).2
    have less : w < v := lt_of_le_of_ne (Finset.le_max' values w member) different
    obtain ⟨a, s, ha⟩ := actual w member
    obtain ⟨p, _, rfl⟩ := decision_valid ha
    refine Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact fun hp => (not_le_of_gt less) (hd.2.2.2 p hp)
  have hcard := (Finset.card_le_card inclusion).trans Finset.card_image_le
  have hdiff := Finset.card_sdiff_add_card_eq_card
    (show heard e q t ⊆ (Finset.univ : Finset (Fin n)) from Finset.subset_univ _)
  have hready := hd.1.2
  have hearlier : earlier.card = values.card - 1 :=
    Finset.card_erase_of_mem (Finset.max'_mem _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hdiff
  omega
```

#### min_announcement_solves

Distinct-sender reception and eventual delivery provide termination. The uniform output bound includes decisions by actors that subsequently stop.

[Lean source](../DistributedAlgorithms/IOA/AsyncSetAgreement.lean#L152)

```lean
/-- The minimum-announcement protocol solves uniform `k`-set agreement
when the crash bound is strictly less than `k`. -/
theorem min_announcement_solves {k : Nat} (resilience : f < k)
    (e : Execution n) (inputs : Fin n → V) :
    (∀ q t v, Decides e f inputs q t v → ∃ p, inputs p = v) ∧
    (∀ values : Finset V, (∀ v ∈ values, ∃ q t, Decides e f inputs q t v) →
      values.card ≤ k) ∧
    (∀ stopped : Finset (Fin n), stopped.card ≤ f →
      (∀ p ∉ stopped, Cofinal e.actor p) →
      ∀ q, Cofinal e.actor q → ∃ t v, Decides e f inputs q t v) := by
  refine ⟨?_, ?_, fun stopped budget live q => decision_termination e inputs q stopped budget live⟩
  · intro q t v h
    obtain ⟨p, _, hp⟩ := decision_valid h
    exact ⟨p, hp⟩
  · intro values actual
    exact (decision_cardinality e inputs values actual).trans resilience
```

#### async_k_set_agreement_impossible_of_le

The k-crash runs alone yield a contradiction for positive k < n and k + 1 distinct input labels.

[Lean source](../DistributedAlgorithms/IOA/AsyncSetAgreementLowerBound.lean#L2093)

```lean
/-- Any larger failure budget includes the runs with at most `k` crashes
used by the lower bound. -/
theorem async_k_set_agreement_impossible_of_le {n k f : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hk : 0 < k) (hkn : k < n) (hfk : k ≤ f)
    (labels : Fin (k + 1) ↪ V) : ¬ NetKSetAgreement Net k f := by
  intro solves
  apply async_crash_k_set_agreement_impossibility Net hk hkn labels
  refine ⟨solves.consistent, solves.validity, solves.agreement, ?_⟩
  intro inputs exec legal crashes processFair deliveryFair i live
  obtain ⟨stopped, budget, covers⟩ := crashes
  exact solves.termination inputs exec legal ⟨stopped, budget.trans hfk, covers⟩
    processFair deliveryFair i live
```

#### compileNetToRW_scheduledSolution

Sender logs and receiver cursors realize FIFO queues. Cyclic polls and the projection of finitely scheduled actors give a legal fair run with the same decisions.

[Lean source](../DistributedAlgorithms/IOA/AsyncSetAgreementLowerBound.lean#L2002)

```lean
/-- **Simulation Transport Theorem**: if an asynchronous FIFO network protocol `Net` solves
`k`-set agreement tolerating `k` crash failures (`NetKSetAgreement Net k`), then its compiled
shared-memory read/write program `compileNetToRW Net hn` satisfies §12.5's
`ReadWriteSetAgreement.ScheduledSolution`. -/
theorem compileNetToRW_scheduledSolution
    {n k : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State)
    (hk : 0 < k) (hkn : k < n)
    (hSol : NetKSetAgreement Net k) :
    ReadWriteSetAgreement.ScheduledSolution (compileNetToRW Net (Nat.zero_lt_of_lt hkn)) hk := by
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  refine ⟨?_, ?_⟩
  · intro u σ
    obtain ⟨exec, hLegal, hObs⟩ := fifo_projection Net hn u σ
    have hCons := hSol.consistent u exec hLegal
    have hVal := hSol.validity u exec hLegal
    obtain ⟨S, hScard, hAgr⟩ := hSol.agreement u exec hLegal
    classical
    by_cases hAny : ∃ m i v, Net.execDecisionAt u exec m = some (i, v)
    · rcases hAny with ⟨m₀, i₀, v₀, hv₀⟩
      let d : Fin n → V := fun i =>
        if h : ∃ v, ∃ m, Net.execDecisionAt u exec m = some (i, v) then
          Classical.choose h
        else
          v₀
      have hd_dec : ∀ i, ∃ m j, Net.execDecisionAt u exec m = some (j, d i) := by
        intro i
        by_cases h : ∃ v, ∃ m, Net.execDecisionAt u exec m = some (i, v)
        · have hd_eq : d i = Classical.choose h := dite_eq_left h
          obtain ⟨m, hm⟩ := Classical.choose_spec h
          exact ⟨m, i, hd_eq.symm ▸ hm⟩
        · have hd_eq : d i = v₀ := dite_eq_right h
          exact ⟨m₀, i₀, hd_eq.symm ▸ hv₀⟩
      refine ⟨d, ⟨?_, ?_⟩, ?_⟩
      · intro i
        obtain ⟨m, j, hm⟩ := hd_dec i
        exact hVal m j (d i) hm
      · have hSub : SetAgreement.vectorImage d ⊆ S := by
          intro v hv
          obtain ⟨i, rfl⟩ := SetAgreement.mem_vectorImage.mp hv
          obtain ⟨m, j, hm⟩ := hd_dec i
          exact hAgr m j (d i) hm
        exact (Finset.card_le_card hSub).trans hScard
      · intro r v hr
        obtain ⟨m, hm⟩ := (hObs (σ r) v).mp ⟨r, rfl, hr⟩
        have hex : ∃ w, ∃ m', Net.execDecisionAt u exec m' = some (σ r, w) := ⟨v, m, hm⟩
        have hd_eq : d (σ r) = Classical.choose hex := dite_eq_left hex
        obtain ⟨m', hm'⟩ := Classical.choose_spec hex
        rw [hd_eq]
        exact hCons m' m (σ r) (Classical.choose hex) v hm' hm
    · let i₀ : Fin n := ⟨0, hn⟩
      let d : Fin n → V := fun _ => u i₀
      refine ⟨d, ⟨fun _ => ⟨i₀, rfl⟩, ?_⟩, ?_⟩
      · have hSub : SetAgreement.vectorImage d ⊆ {u i₀} := by
          intro v hv
          obtain ⟨_, rfl⟩ := SetAgreement.mem_vectorImage.mp hv
          exact Finset.mem_singleton_self (u i₀)
        have hLe : (SetAgreement.vectorImage d).card ≤ 1 := by
          simpa using Finset.card_le_card hSub
        omega
      · intro r v hr
        obtain ⟨m, hm⟩ := (hObs (σ r) v).mp ⟨r, rfl, hr⟩
        exact absurd ⟨m, σ r, v, hm⟩ hAny
  · intro u σ stopped hcard hcof i hi
    obtain ⟨exec, hlegal, hcrashes, hprocess, hdelivery, hcrash, hobs⟩ :=
      fair_fifo_projection Net hn u σ stopped hcard hcof
    have hcorrect : ¬ CrashedIn exec i := fun hc => (hcrash i).mp hc hi
    obtain ⟨m, v, hm⟩ := hSol.termination u exec hlegal hcrashes hprocess hdelivery i hcorrect
    obtain ⟨r, hr, hdec⟩ := (hobs i v).mpr ⟨m, hm⟩
    exact ⟨r, hr, v, hdec⟩
```

#### fair_fifo_projection

The projection preserves the crash bound, delivers exact occurrences, and preserves actor-indexed decisions in both directions.

[Lean source](../DistributedAlgorithms/IOA/AsyncSetAgreementLowerBound.lean#L1967)

```lean
/-- The same process IDs and inputs are kept in the legal FIFO projection.
The exact crash set consists of the noncofinal register actors. Every queued
occurrence is delivered, including sends made before the sender crashed. -/
theorem fair_fifo_projection {n f : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (stopped : Finset (Fin n))
    (hcard : stopped.card ≤ f) (hcof : ∀ i, i ∉ stopped → Cofinal σ i) :
    ∃ exec, Net.LegalExec u exec ∧ AtMostKCrashes f exec ∧
      ProcessFair exec ∧ Net.DeliveryFair u exec ∧
      (∀ i, CrashedIn exec i ↔ ¬ Cofinal σ i) ∧ SameDecisions Net hn u σ exec := by
  classical
  let dead := Finset.univ.filter (fun i : Fin n => ¬ Cofinal σ i)
  have hdead (i : Fin n) : i ∈ dead ↔ ¬ Cofinal σ i := by simp [dead]
  have hsub : dead ⊆ stopped := by
    intro i hi
    by_contra h
    exact (hdead i).mp hi (hcof i h)
  let cutoff := dead.sup (stopBound σ)
  have hStop : ∀ i ∈ dead, ∀ t ≥ cutoff, σ t ≠ i := by
    intro i hi t ht
    exact stopBound_spec σ i ((hdead i).mp hi) t ((Finset.le_sup hi).trans ht)
  let exec := projExec Net hn u σ dead cutoff
  have hlegal := projExec_legal Net hn u σ dead cutoff hStop
  have hcrash i := projExec_crashedIn_iff Net hn u σ dead cutoff hStop i
  have hlive i (hi : i ∉ dead) : Cofinal σ i := by
    by_contra hncof
    exact hi ((hdead i).mpr hncof)
  exact ⟨exec, hlegal, ⟨dead, (Finset.card_le_card hsub).trans hcard,
      fun i hi => (hcrash i).mp hi⟩,
    projExec_processFair Net hn u σ dead cutoff hStop hlive,
    channelDeliveryFair_imp_deliveryFair Net u exec hlegal
      (projExec_channelDeliveryFair Net hn u σ dead cutoff hStop hlive),
    fun i => (hcrash i).trans (hdead i),
    projExec_sameDecisions Net hn u σ dead cutoff hStop⟩
```

#### blockingReplay

A client issues one register call during its system turn and suspends its continuation until the addressed register responds. User actions and further commands are unavailable while it waits.

[Lean source](../DistributedAlgorithms/IOA/AsyncTurnClient.lean#L799)

```lean
/-- The concrete steps induce the blocking client executions used by
atomic-object substitution. Repeated physical stops are inert at the client. -/
def Run.blockingReplay (r : Run P value) (i : Fin n) :
    WordReplay (BlockingStep i (visible P i) (invokes P i) (returns P i))
      (.running (P.initial i)) r.word := by
  refine ⟨fun j => ((r.state j).client i).blocking, ?_, ?_, ?_⟩
  · rw [r.initial.1 i]; rfl
  · intro j a present
    have label : r.labelAt j = a := Option.some.inj present
    subst a
    cases event : r.emit j with
    | none =>
      have quiet : r.portEmit i j = none := by simp [Run.portEmit, event]
      rw [r.portIdle i j quiet]
      exact BlockingStep.remote (by simp [Run.labelAt, event, ImplEvent.portOf])
    | some e =>
      cases e with
      | send x edge msg | receive x edge msg =>
        have quiet : r.portEmit i j = none := by simp [Run.portEmit, event]
        rw [r.portIdle i j quiet]
        exact BlockingStep.remote (by simp [Run.labelAt, event, Event.label, ImplEvent.portOf])
      | client p a =>
        by_cases same : i = p
        · subst p
          have owned := (r.portEmit_eq_some i j a).mpr event
          by_cases dead : (r.state j).client i = .stopped
          · have localStep := r.portStep i j owned
            rw [dead] at localStep
            obtain ⟨rfl, after⟩ := Action.step_after_stop localStep
            rw [after, dead]
            exact BlockingStep.remote (by simp [Run.labelAt, event, dead, ImplEvent.portOf])
          · have localStep := r.blockingLocal i j owned dead
            cases a <;> try simpa [Run.labelAt, event, Event.label] using localStep
            cases phase : (r.state j).client i <;>
              simp_all [Run.labelAt, Action.label]
        · have quiet : r.portEmit i j = none := by simp [Run.portEmit, event, same]
          rw [r.portIdle i j quiet]
          apply BlockingStep.remote
          cases a <;> try simp [Run.labelAt, event, Event.label, Action.label, ImplEvent.portOf, Ne.symm same]
          cases phase : (r.state j).client p <;>
            simp [Ne.symm same]
  · intro j empty
    cases empty
```

#### cutRows_replay

The sequential register state is threaded through each cut in the order supplied by the witness.

[Lean source](../DistributedAlgorithms/IOA/AsyncTurnClientCuts.lean#L247)

```lean
theorem Run.cutRows_replay (r : Run P value) (x : Addr) :
    Nonempty (WordReplay (cellStep (User := User) (Decision := Decision) x) (value x)
      (flattenBlocks fun k => (r.cutRows x k).map AccessRow.event)) := by
  let rows (k : Nat) := (r.cutRows x k).map (AccessRow.step (User := User) (Decision := Decision))
  have legal k j a t (hit : (rows k)[j]? = some (a, t)) :
      cellStep x ((Path.ofList (r.cutState x k) (rows k)).stateAt j) a t := by
    cases k with
    | zero => simp [rows, Run.cutRows] at hit
    | succ k => exact (r.evaluateRows_legal x (r.cutState x (k + 1)) _).1 j a t hit
  have ends k : (Path.ofList (r.cutState x k) (rows k)).stateAt (rows k).length =
      r.cutState x (k + 1) := by
    cases k with
    | zero => rfl
    | succ k =>
      have endPoint := (r.evaluateRows_legal x (r.cutState x (k + 1)) ((r.witness x).blocks (k + 1))).2
      change _ = (sparseReplayThrough transition (r.historyEmit x) (value x)
        (r.witness x).blocks (k + 1)).2
      rw [sparseReplayThrough_succ]
      exact endPoint.trans (congrArg Prod.snd (r.evaluateRows_history x
        (r.cutState x (k + 1)) ((r.witness x).blocks (k + 1))))
  have sameRows : (fun k => (rows k).map Prod.fst) = fun k => (r.cutRows x k).map AccessRow.event := by
    funext k
    rw [List.map_map]
    rfl
  rw [← sameRows]
  exact ⟨replayFromBlocks (cellStep x) (r.cutState x) rows legal ends⟩
```

#### fairOriginalReplay

At a surviving port the same system task has arbitrarily late steps or is arbitrarily late disabled in the reconstructed atomic run. The argument uses concrete FIFO task fairness and matching ABD replies.

[Lean source](../DistributedAlgorithms/IOA/AsyncTurnClientDecision.lean#L220)

```lean
/-- A fair physical run has an atomic replay fair at every port outside the
specified crash set. Safety replay itself requires neither fairness nor a
strict surviving majority. -/
theorem Run.fairOriginalReplay (r : Run P value) (registerFair : r.RegisterFair)
    (clientFair : r.ClientFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed) :
    ∃ replay : WordReplay (originalStep P) (rebuiltInitial P.initial value) r.atomicWord,
      ∀ i ∉ failed, PortFair P i r.atomicWord replay.state := by
  obtain ⟨replay, _, synchronized⟩ := r.originalReplay
  refine ⟨replay, ?_⟩
  intro i correct
  by_cases acts : UnboundedlyOften (fun j => ∃ a, r.portEmit i j = some a ∧ a.system)
  · exact Or.inl (r.cofinalSystem_projection registerFair bound majority stops correct acts)
  · right
    have noStop j (h : r.emit j = some (.client i .stop)) : False := correct (stops j i h)
    unfold UnboundedlyOften at acts
    push Not at acts
    obtain ⟨begin, quiet⟩ := acts
    unfold UnboundedlyOften
    by_contra! noDisabled
    obtain ⟨threshold, on⟩ := noDisabled
    let blocks := abstractBlock r.retimedWord r.chosen
    let clock j := Word.blockOffset blocks (origTick n j)
    have mono : Monotone clock := fun _ _ le => Word.blockOffset_mono blocks (origTick_le_origTick.mpr le)
    have covering k (seen : (replay.path.events.get? k).isSome) : ∃ j, k < clock j := by
      have present : (r.atomicWord.get? k).isSome := by
        simpa [WordReplay.path] using seen
      obtain ⟨a, aHit⟩ := Option.isSome_iff_exists.mp present
      have hit : (flattenBlocks blocks).get? k = some a := by
        simpa only [Run.atomicWord, contractWord_eq_flatten] using aHit
      obtain ⟨stage, full⟩ := flattenBlocks_clock_covers blocks hit
      exact ⟨stage, full.trans_le (Word.blockOffset_mono blocks (origTick_ge n stage))⟩
    have eventuallyOn : ∀ k ≥ threshold, ¬ systemDisabled P i (replay.path.stateAt k) := by
      intro k hk
      rw [replay.path_stateAt]
      exact on k hk
    obtain ⟨m, always⟩ := eventual_at_covering_clock replay.path clock mono covering
      (fun s => ¬ systemDisabled P i s) eventuallyOn
    obtain ⟨j, hj, s, ready⟩ := r.readyOften registerFair bound majority stops correct (max m begin)
    obtain ⟨running, waiting⟩ := r.atomicReady noStop ready
    have state := synchronized i (origTick n j) s waiting running
    have enabled := always j ((Nat.le_max_left _ _).trans hj)
    rw [replay.path_stateAt] at enabled
    have active : P.command i s ≠ none := by
      change ¬ systemDisabled P i (replay.state (Word.blockOffset blocks (origTick n j))) at enabled
      simpa [blocks, systemDisabled, state] using enabled
    obtain ⟨l, hl, a, hit, system⟩ := r.enabledCommandActs clientFair noStop ready
      (by simpa [nextAction] using active)
    exact quiet l ((Nat.le_max_right _ _).trans (hj.trans hl)) a hit system
```

#### originalReplay

The combined client and register run is legal after hidden FIFO actions are erased. The witness also aligns the original and compiled client states at ready boundaries.

[Lean source](../DistributedAlgorithms/IOA/AsyncTurnClientReplay.lean#L355)

```lean
theorem Run.originalReplay (r : Run P value) :
    ∃ replay : WordReplay (originalStep P) (rebuiltInitial P.initial value) r.atomicWord,
      (r.atomicWord.filterMap SpecEvent.toExtern =
        r.retimedWord.filterMap ImplEvent.toExtern) ∧
      ∀ i k s, ¬ Awaiting r.retimedWord (InvokesAt i) (RepliesAt i) k →
        (r.retimedClients i).state k = .running s →
          replay.state (Word.blockOffset (abstractBlock r.retimedWord r.chosen) k) (.inl i) =
            .active s := by
  have records := records_of_wrapper r.entries_valid r.retimedClients
  exact substitution_with_full_ready_states r.entries_valid r.retimedClients
    RegisterAccess.request RegisterAccess.reply r.clientObjectContract
    (retimeWord_full id () r.stopCut r.word (fun _ => rfl))
    RegisterAccess.address r.chosen (fun k => IndexedCuts.sameCalls r.retimedCuts_valid records k)
    cellStep value (fun x => Classical.choice (r.cellReplay x))
```

#### originalStopped

A stop may move past an already-issued access that takes effect later. The port has no further physical client events, and the same port stops in the atomic replay.

[Lean source](../DistributedAlgorithms/IOA/AsyncTurnClientDecision.lean#L33)

```lean
theorem Run.originalStopped (r : Run P value) (i : Fin n) :
    (∃ k, r.atomicWord.get? k = some (.stop i ())) ↔
      (∃ k, r.emit k = some (.client i .stop)) := by
  obtain ⟨_, eq, _⟩ := r.originalReplay
  have stoppedSpec : (∃ k, r.atomicWord.get? k = some (.stop i ())) ↔
      ∃ k, (r.atomicWord.filterMap SpecEvent.toExtern).get? k = some (.stop i ()) := by
    constructor
    · rintro ⟨k, hit⟩
      have mapped : (r.atomicWord.get? k).bind SpecEvent.toExtern = some (.stop i ()) := by
        rw [hit]; rfl
      exact ⟨_, Word.filterMap_at_count _ _ mapped⟩
    · rintro ⟨k, hit⟩
      obtain ⟨j, _, preimage⟩ := (Word.filterMap_get?_iff _ _ k _).mp hit
      obtain ⟨event, he, eq⟩ := Option.bind_eq_some_iff.mp preimage
      cases event <;> simp [SpecEvent.toExtern] at eq
      rename_i p label
      cases label
      exact ⟨j, eq ▸ he⟩
  have stoppedImpl : (∃ k, r.retimedWord.get? k = some (.stop i ())) ↔
      ∃ k, (r.retimedWord.filterMap ImplEvent.toExtern).get? k = some (.stop i ()) := by
    constructor
    · rintro ⟨k, hit⟩
      have mapped : (r.retimedWord.get? k).bind ImplEvent.toExtern = some (.stop i ()) := by
        rw [hit]; rfl
      exact ⟨_, Word.filterMap_at_count _ _ mapped⟩
    · rintro ⟨k, hit⟩
      obtain ⟨j, _, preimage⟩ := (Word.filterMap_get?_iff _ _ k _).mp hit
      obtain ⟨event, he, eq⟩ := Option.bind_eq_some_iff.mp preimage
      cases event <;> simp [ImplEvent.toExtern] at eq
      rename_i p label
      cases label
      exact ⟨j, eq ▸ he⟩
  rw [stoppedSpec, eq, ← stoppedImpl]
  exact (retimeWord_exists_stop_iff (fun _ => rfl) (fun _ => rfl) (r.blockingReplay i) ()).trans
    r.word_stop_exists
```

#### registerSerialization

Coherent cuts extend finite interval witnesses. Completed calls retain their actual results, and an effective pending write can survive in a serialization.

[Lean source](../DistributedAlgorithms/IOA/AsyncTurnClientHistory.lean#L42)

```lean
theorem Run.registerSerialization (r : Run P value) (x : Addr) :
    Nonempty (AmbientInfiniteWitness transition (value x) (r.historyEmit x)) := by
  apply ambientInfiniteWitness_of_prefixes (stepRel := registerStep) (fun _ _ _ _ h => h)
  intro j
  rw [r.historyPrefix_eq]
  exact abd_swmr_crash_prefix_interval (r.registerExecution x) (r.registerWellFormed x)
    (r.registerRank x j)
```

#### compile_solves

Safety transfers on every physical run. Fair runs with at most f stopped ports and n > 2f inherit the termination contract at each surviving port.

[Lean source](../DistributedAlgorithms/IOA/AsyncTurnClientDecision.lean#L288)

```lean
/-- Turn-restricted decision-task transfer through a bank of concrete FIFO
SWMR ABD registers. Safety applies to every physical execution. Every
surviving port meets the same termination obligation under a fair physical
execution and the strict-majority crash bound. -/
theorem compile_solves {D : Task n User Decision} {f : Nat} (solution : Solves D P value f)
    (majority : 2 * f < n) (r : Run P value) :
    D.safe (r.word.filterMap ImplEvent.toUser) ∧
      ∀ (failed : Finset (Fin n)), failed.card ≤ f →
        (∀ j i, r.emit j = some (.client i .stop) → i ∈ failed) →
        r.RegisterFair → r.ClientFair →
        ∀ i ∉ failed, D.completeAt (r.word.filterMap ImplEvent.toUser) i := by
  constructor
  · obtain ⟨replay, _, _⟩ := r.originalReplay
    rw [← r.originalObservation]
    exact solution.safety _ replay
  · intro failed bound stops regFair clientFair i correct
    obtain ⟨replay, fair⟩ := r.fairOriginalReplay regFair clientFair bound majority stops
    rw [← r.originalObservation]
    refine solution.termination _ replay failed bound ?_ fair i correct
    intro j p h
    obtain ⟨k, physical⟩ := (r.originalStopped p).mp ⟨j, h⟩
    exact stops k p physical
```

#### close_spec

The completing actor takes a step after its own broadcast and after every distinct sender in the selected quorum arrives.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximationWait.lean#L112)

```lean
theorem close_spec {F : Frame n} {q : Fin n} {t : ℕ} (h : N.close F q f = some t) :
    N.actor t = q ∧ (t : WithTop ℕ) < N.cutoff q ∧
      (∃ s < t, F.time q = some s) ∧
      ∀ j, ∃ a < t, N.packet F q ((N.view F q f).sender j) =
        some (a, (N.view F q f).value j) := by
  have ready := N.close_ready h
  cases he : F.time q with
  | none => simp [close, ready, he] at h
  | some s =>
    have hs := N.next_spec (show N.next q (max s (N.latest F q f) + 1) = some t by
      simpa [close, ready, he] using h)
    refine ⟨hs.2.1, hs.2.2, ⟨s, by omega, rfl⟩, ?_⟩
    intro j
    have hj := ready j
    let p := (N.view F q f).sender j
    change (N.packet F q p).isSome at hj
    have bound := Finset.le_sup (f := fun j : Fin (n-f) =>
      ((N.packet F q ((N.view F q f).sender j)).getD (0, 0)).1) (Finset.mem_univ j)
    change ((N.packet F q p).getD (0, 0)).1 ≤ N.latest F q f at bound
    change ∃ a < t, N.packet F q p = some (a, ((N.packet F q p).getD (0, 0)).2)
    cases hp : N.packet F q p with
    | none => simp [hp] at hj
    | some pair =>
      obtain ⟨a, x⟩ := pair
      simp only [hp, Option.getD_some] at bound
      exact ⟨a, by omega, by simp⟩
```

#### contraction

For positive f, every f-th order statistic is sampled. Interleaving bounds the difference of the means by one diameter divided by the sample count.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximation.lean#L277)

```lean
/-- §21.6, Lemma 21.11. The contraction requires only that the two
broadcasts are ordinary updates. Earlier terminal broadcasts may supply
inputs to either update. -/
theorem contraction {r : ℕ} {d : ℝ} (hr : 0 < r) (diam : P.Diameter r d)
    {p q : Fin n} (ap : r ≤ P.deadline p) (aq : r ≤ P.deadline q)
    (hp : ((P.frame (r+1)).time p).isSome) (hq : ((P.frame (r+1)).time q).isSome) :
    |(P.frame (r+1)).value p - (P.frame (r+1)).value q| ≤ d / factor (n-f) f := by
  have pr := P.round_ready ap hp
  have qr := P.round_ready aq hq
  have hsome := (P.net.ready_provenance pr ⟨0, P.quorum_pos⟩).1
  obtain ⟨lo, hi, box, width⟩ :=
    P.hull_of_diameter diam ⟨_, P.mem_senders.mpr hsome⟩
  rw [P.frame_value_update hr ap, P.frame_value_update hr aq]
  apply le_trans _ (div_le_div_of_nonneg_right width (le_of_lt (by linarith [P.factor_gt_one])))
  by_cases hf : f = 0
  · subst f
    have identical := no_fault_approximate_eq _ _ P.quorum_pos
      (P.view_consistent pr) (P.view_consistent qr) (by simp)
    rw [identical, sub_self, abs_zero]
    exact div_nonneg (sub_nonneg.mpr
      ((P.view_in_hull box pr ⟨0, P.quorum_pos⟩).1.trans
        (P.view_in_hull box pr ⟨0, P.quorum_pos⟩).2))
      (le_of_lt (by linarith [P.factor_gt_one]))
  · have dir := approximate_sub_le_of_bounds _ _ f P.quorum_pos
      (Nat.pos_of_ne_zero hf) (P.view_consistent pr) (P.view_consistent qr)
      P.quorum_population (P.view_in_hull box pr) (P.view_in_hull box qr)
    have rev := approximate_sub_le_of_bounds _ _ f P.quorum_pos
      (Nat.pos_of_ne_zero hf) (P.view_consistent qr) (P.view_consistent pr)
      P.quorum_population (P.view_in_hull box qr) (P.view_in_hull box pr)
    simp only [factor, ite_eq_right hf]
    change |approximate f P.quorum_pos _ - approximate f P.quorum_pos _| ≤
      (hi-lo) / samples (n-f) f
    exact abs_le.mpr ⟨by linarith, dir⟩
```

#### solves_approximate_agreement

All recorded decisions satisfy validity, agreement and integrity. The failure budget and fair actor steps are used to prove termination.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximation.lean#L387)

```lean
/-- Lynch §21.6 for `n > 3f`. Safety includes every decision in
the run. The stopping budget and actor fairness occur only in the
termination conjunct. -/
theorem solves_approximate_agreement :
    (∀ lo hi, (∀ p, lo ≤ P.input p ∧ P.input p ≤ hi) →
      ∀ q t v, P.output q t = some v → lo ≤ v ∧ v ≤ hi) ∧
    (∀ p q tp tq v w, P.output p tp = some v → P.output q tq = some w →
      |v-w| ≤ P.tolerance) ∧
    (∀ p tp tq v w, P.output p tp = some v → P.output p tq = some w →
      tp = tq ∧ v = w) ∧
    (∀ (_ : (Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤).card ≤ f),
      (∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p) →
      ∀ q, P.net.cutoff q = ⊤ → ∃ t, P.output q t = some (P.decision q)) := by
  refine ⟨fun _ _ bounds _ _ _ out => P.valid bounds out,
    fun _ _ _ _ _ _ hp hq => P.agreement hp hq, ?_,
    fun budget fair _ live => P.terminates budget fair live⟩
  intro p tp tq v w hp hq
  by_cases ht : P.terminalTime p = some tp
  · by_cases hu : P.terminalTime p = some tq
    · refine ⟨Option.some.inj (ht.symm.trans hu), ?_⟩
      simp only [output, ite_eq_left ht] at hp
      simp only [output, ite_eq_left hu] at hq
      exact Option.some.inj (hp.symm.trans hq)
    · simp [output, hu] at hq
  · simp [output, ht] at hp
```

#### lowerMedian_in_cross_view

With n > 3f the lower median is at least f ranks from either endpoint.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximationRanks.lean#L92)

```lean
/-- When `2 * f < m` and `n ≤ m + f`, the lower median of any view lies within
every peer's full view `[y.lower, y.upper]`. -/
theorem lowerMedian_in_cross_view (x y : View n m) {f : ℕ} (size : 2 * f < m)
    {est : Fin n → ℝ} (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    (population : n ≤ m + f) :
    y.lower (by omega) ≤ lowerMedian (by omega) x.value ∧
      lowerMedian (by omega) x.value ≤ y.upper (by omega) :=
  ⟨rank_shift y x hy hx population ⟨0, by omega⟩ ⟨(m - 1) / 2, by omega⟩ (by dsimp; omega),
   rank_shift x y hx hy population ⟨(m - 1) / 2, by omega⟩ ⟨m - 1, by omega⟩ (by dsimp; omega)⟩
```

#### rank_shift

Missing senders can shift a rank by f. A sender whose message arrives keeps the same value at every receiver.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashApproximationRanks.lean#L41)

```lean
/-- In a crash-only system with `n ≤ m + f` and globally consistent sender
values, an order statistic shifts by at most `f` across two views. -/
theorem rank_shift (x y : View n m) {f : ℕ} {est : Fin n → ℝ}
    (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    (size : n ≤ m + f)
    (i j : Fin m) (gap : i.val + f ≤ j.val) :
    ranked x.value i ≤ ranked y.value j := by
  classical
  by_contra! reversed
  let initialNames := sortedNames y (Finset.Iic j)
  have lost : (initialNames \ x.names).card ≤ f := by
    have sub : initialNames \ x.names ⊆ x.namesᶜ := by
      intro p hp
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hp).2
    have bound := Finset.card_le_card sub
    have c : x.namesᶜ.card = n - m := by simp [Finset.card_compl]
    omega
  have fit : initialNames ∩ x.names ⊆ sortedNames x (Finset.Iio i) := by
    intro p hp
    obtain ⟨hy', inside⟩ := Finset.mem_inter.mp hp
    obtain ⟨sy, hsy, he⟩ := Finset.mem_map.mp hy'
    obtain ⟨sx, _, hsx⟩ := Finset.mem_map.mp inside
    let k := (Tuple.sort x.value).symm sx
    have hxs : Tuple.sort x.value k = sx := Equiv.apply_symm_apply ..
    have hys : y.sender (Tuple.sort y.value sy) = p := he
    apply Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr ?_, ?_⟩
    · by_contra! hk
      have hxval := Tuple.monotone_sort x.value hk
      have hyval := Tuple.monotone_sort y.value (Finset.mem_Iic.mp hsy)
      change ranked x.value i ≤ x.value (Tuple.sort x.value k) at hxval
      change y.value (Tuple.sort y.value sy) ≤ ranked y.value j at hyval
      rw [hxs, hx sx (by simp), hsx] at hxval
      rw [hy (Tuple.sort y.value sy) (by simp), hys] at hyval
      exact (not_le_of_gt reversed) (hxval.trans hyval)
    · change x.sender (Tuple.sort x.value k) = p
      rw [hxs, hsx]
  have low := Finset.card_le_card fit
  have split := Finset.card_sdiff_add_card_inter initialNames x.names
  simp only [initialNames, sortedNames] at lost
  simp only [initialNames, sortedNames, Finset.card_map, Fin.card_Iic, Fin.card_Iio] at low split
  omega
```

#### admissible_omitting

A cofinal enumeration schedules every other actor and services each pending occurrence addressed to one of those actors.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L583)

```lean
/-- From any configuration there is a legal suffix in which a designated actor
never steps, every other actor takes infinitely many steps, and every pending
message to those actors is delivered. The sender may be the omitted actor. -/
theorem admissible_omitting (hn : 2 ≤ n) (c : Config n M S) (p : Fin n) :
    ∃ σ : Schedule n, P.Admissible c σ ∧ (∀ t, (σ t).actor ≠ p) := by
  obtain ⟨q, hq⟩ := other_actor hn p
  have serve (s : Config n M S) (_ : True) (e : Event n) (ha : e.actor ≠ p)
      (he : e.Enabled s) : Nonempty (P.Stage (· ≠ p) (fun _ => True) s e) :=
    ⟨⟨[], P.step s e, P.run_one he, by simpa using ha, trivial⟩⟩
  obtain ⟨σ, hl, ha, hp, hf, _⟩ :=
    P.fair_construction (allowed := (· ≠ p)) (fallback := q)
      (good := fun _ => True) (by omega) hq serve (c := c) trivial
  exact ⟨σ, ⟨hl, ⟨some p, fun _ h => hp _ (by simpa using h)⟩, hf⟩, ha⟩
```

#### asynchronous_crash_flp

Every deterministic partially correct protocol for at least two processes has an admissible infinite execution with at most one stopping process and no decision anywhere.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L990)

```lean
/-- Direct FLP impossibility with uniform agreement, nontriviality, and reliable
asynchronous delivery. The witness takes infinitely many steps, has at most
one stopping process, and contains no decision by any process. -/
theorem asynchronous_crash_flp (hn : 2 ≤ n) (pc : P.PartialCorrect) :
    P.NoDecisionExecution := by
  rcases P.omission_progress_or_nondecision hn with progress | counterexample
  · obtain ⟨inputs, σ, hl, hp, hf, hd⟩ := P.fair_bivalent_execution hn pc progress
    exact ⟨inputs, σ, ⟨hl, ⟨none, fun p _ => hp p⟩, hf⟩, hd⟩
  · exact counterexample
```

#### bivalent_after_event

Among paths avoiding the target event, append it to compare possible decisions. Any first change of the resulting unique value contradicts commutation or omission replay.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L935)

```lean
/-- An enabled event can be serviced by a finite legal block ending in that
event while leaving a bivalent configuration at the block boundary. -/
theorem bivalent_after_event (hagree : P.Agreement) (progress : P.OmissionProgress)
    {inputs : Fin n → Bool} {c : Config n M S} {e : Event n}
    (hr : P.Reach (P.initial inputs) c) (hb : P.Bivalent c) (he : e.Enabled c) :
    ∃ xs d, P.Run c xs d ∧ e ∉ xs ∧ e.Enabled d ∧ P.Bivalent (P.step d e) := by
  classical
  by_contra hno
  have all xs u (hu : P.Run c xs u) (havoid : e ∉ xs) :
      ∃ v, P.Univalent (P.step u e) v := by
    have hen := P.enabled_after_avoiding hu he havoid
    have hu' := Reach.trans P (Reach.trans P hr ⟨xs, hu⟩) (P.step_reach hen)
    obtain ⟨v, hv⟩ := P.decide_from_reachable progress hu' e.actor
    rcases P.univalent_or_bivalent ⟨v, hv⟩ with ⟨b, hb⟩ | hbiv
    · exact ⟨b, hb⟩
    · exact (hno ⟨xs, u, hu, havoid, hen, hbiv⟩).elim
  obtain ⟨b, hb0⟩ := all [] c (.nil _) (by simp)
  have hother : P.CanDecide c (!b) := by cases b; exact hb.2; exact hb.1
  obtain ⟨z, ⟨zs, hzs⟩, hz⟩ := hother
  obtain ⟨xs, d, hd, ha, hval⟩ := P.post_event_canDecide hzs he hz
  have hcontra := (P.post_event_color_along hagree progress hr he all hd ha hb0).2 (!b) hval
  cases b <;> simp at hcontra
```

#### bivalent_initial

A chain of binary input assignments changes one actor’s input at a time. An omission path gives the same decision on either side of each change between univalent assignments.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L801)

```lean
/-- The two decision values supplied by nontriviality can be joined by a path of
input assignments changing one process at a time. An execution omitting the
changed process is indistinguishable at every other process. -/
theorem bivalent_initial (hn : 2 ≤ n) (pc : P.PartialCorrect)
    (progress : P.OmissionProgress) : ∃ inputs, P.Bivalent (P.initial inputs) := by
  classical
  by_contra hnone
  obtain ⟨x, hx⟩ := pc.nontrivial false
  obtain ⟨y, hy⟩ := pc.nontrivial true
  let changed (k : Nat) (p : Fin n) := if p.val < k then y p else x p
  have initial_color : ∀ inputs, ∃ b, P.Univalent (P.initial inputs) b := by
    intro inputs
    have h := P.decide_from_reachable progress (Reach.refl P (P.initial inputs))
      (⟨0, by omega⟩ : Fin n)
    exact (P.univalent_or_bivalent h).resolve_right (fun hb => hnone ⟨inputs, hb⟩)
  have same (k : Nat) (hk : k < n) :
      ∀ b, P.Univalent (P.initial (changed k)) b →
        P.Univalent (P.initial (changed (k + 1))) b := by
    intro b hb
    let p : Fin n := ⟨k, hk⟩
    let c := P.initial (changed k)
    let c' := P.initial (changed (k + 1))
    have hlocal : ExtendsOutside p c c' := by
      apply P.initial_extendsOutside
      intro q hq
      have hv : q.val ≠ k := fun he => hq (Fin.ext he)
      have hh : (q.val < k) = (q.val < k + 1) := propext (by omega)
      simp [changed, hh]
    obtain ⟨es, d, v, hd, ha, q, hq⟩ := progress (changed k) c (Reach.refl P c) p
    have hqp : q ≠ p := by
      intro he
      subst q
      rw [Run.eq_at_of_omits P hd ha] at hq
      exact hq
    obtain ⟨d', hd', hout⟩ := Run.replay P hd hlocal ha
    have hv : v = b := hb.2 v ⟨d, ⟨es, hd⟩, q, hq⟩
    obtain ⟨bv, hbv⟩ := initial_color (changed (k + 1))
    have hv' : v = bv := hbv.2 v ⟨d', ⟨es, hd'⟩, q, hout.1 q hqp ▸ hq⟩
    exact (hv.symm.trans hv') ▸ hbv
  have hzero : changed 0 = x := by funext p; simp [changed]
  have hend : changed n = y := by funext p; simp [changed, p.isLt]
  have allFalse : ∀ k ≤ n, P.Univalent (P.initial (changed k)) false := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hzero]
      obtain ⟨b, hb⟩ := initial_color x
      exact (hb.2 false hx).symm ▸ hb
    | succ k ih =>
      intro hk
      exact same k (by omega) false (ih (by omega))
  have hfinal := allFalse n (Nat.le_refl _)
  rw [hend] at hfinal
  exact Bool.noConfusion (hfinal.2 true hy)
```

#### fair_bivalent_execution

Every request occurs cofinally, including empty receives and each named delivery. Every finite stage ends bivalent, and the permanence of decisions prevents a decision inside any stage.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L958)

```lean
/-- Under the finite omission-progress premise the bivalent construction never
decides, even though every process runs forever and every pending message is
eventually received. -/
theorem fair_bivalent_execution (hn : 2 ≤ n) (pc : P.PartialCorrect)
    (progress : P.OmissionProgress) :
    ∃ inputs σ, P.Legal (P.initial inputs) σ ∧ (∀ p, Correct σ p) ∧
      P.DeliveryFair (P.initial inputs) σ ∧
      ∀ t b, ¬ Decided (P.state (P.initial inputs) σ t) b := by
  obtain ⟨inputs, hi⟩ := P.bivalent_initial hn pc progress
  let start := P.initial inputs
  let good := fun c => P.Reach start c ∧ P.Bivalent c
  have serve (c) (hc : good c) (e : Event n) (_ : True) (he : e.Enabled c) :
      Nonempty (P.Stage (fun _ => True) good c e) := by
    obtain ⟨xs, d, hd, _, he', hbd⟩ := P.bivalent_after_event pc.agreement progress hc.1 hc.2 he
    have hr := Run.append P hd (P.run_one he')
    exact ⟨⟨xs, P.step d e, hr, fun _ _ => trivial, Reach.trans P hc.1 ⟨_, hr⟩, hbd⟩⟩
  obtain ⟨σ, hl, _, hp, hf, hb⟩ :=
    P.fair_construction (fallback := (⟨0, by omega⟩ : Fin n))
      (allowed := fun _ => True) (good := good) (by omega) trivial serve
      (c := start) ⟨Reach.refl P start, hi⟩
  refine ⟨inputs, σ, hl, fun p => hp p trivial, hf, ?_⟩
  intro t b hd
  obtain ⟨p, hdp⟩ := hd
  obtain ⟨u, hu, hgood⟩ := hb t
  have persist {v} (htv : t ≤ v) : (P.state start σ v p).decided b := by
    induction htv with
    | refl => exact hdp
    | step _ ih =>
      rw [state_succ]
      exact P.decided_persists ih _
  exact P.no_decision_of_bivalent pc.agreement hgood.1 hgood.2 b ⟨p, persist hu⟩
```

#### no_duplicate_delivery

Replaying a receive for the same index at the recipient is illegal. Initialized histories record a receipt exactly when its named delivery has occurred.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L360)

```lean
theorem no_duplicate_delivery {inputs : Fin n → Bool} {σ : Schedule n}
    (hl : P.Legal (P.initial inputs) σ) {p : Fin n} {m : Occurrence n}
    {i j : Nat} (hi : σ i = ⟨p, some m⟩) (hj : σ j = ⟨p, some m⟩) :
    i = j := by
  have prior {u v} (hu : σ u = ⟨p, some m⟩) (hv : σ v = ⟨p, some m⟩) (hlt : u < v) :
      False := by
    have hen := hl v
    rw [hv] at hen
    obtain ⟨packet, hp⟩ := hen
    exact hp.2 ((P.taken_iff_delivered inputs σ v p m).mpr ⟨u, hlt, hu⟩)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (prior hi hj h).elim
  · exact h
  · exact (prior hj hi h).elim
```

#### nontrivial_of_unanimity

Under progress, the two unanimous input assignments force the two possible decision values.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L1000)

```lean
/-- Unanimity and any-decision termination would supply FLP nontriviality.
Unanimity alone permits a protocol that never decides. -/
theorem nontrivial_of_unanimity (hn : 2 ≤ n) (h : P.Unanimity) (p : P.OmissionProgress) :
    ∀ b, ∃ inputs, P.CanDecide (P.initial inputs) b := by
  intro b
  let inputs : Fin n → Bool := fun _ => b
  obtain ⟨v, hv⟩ := P.decide_from_reachable p (Reach.refl P (P.initial inputs))
    (⟨0, by omega⟩ : Fin n)
  exact ⟨inputs, h inputs b (fun _ => rfl) v hv ▸ hv⟩
```

#### omission_progress_or_nondecision

If finite decision progress fails from a reachable state while one actor is omitted, the reaching prefix followed by a fair omission run is a nondeciding admissible execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L734)

```lean
/-- If some reachable state cannot decide along any continuation omitting an
actor, extend the reaching prefix with a fair run that omits that actor. -/
theorem omission_progress_or_nondecision (hn : 2 ≤ n) :
    P.OmissionProgress ∨ P.NoDecisionExecution := by
  classical
  by_cases progress : P.OmissionProgress
  · exact Or.inl progress
  right
  have failure : ∃ inputs c, P.Reach (P.initial inputs) c ∧ ∃ p,
      ¬ ∃ es d b, P.Run c es d ∧ (∀ e ∈ es, e.actor ≠ p) ∧ Decided d b := by
    by_contra hFailure
    apply progress
    intro inputs c hr p
    by_contra h
    exact hFailure ⟨inputs, c, hr, p, h⟩
  obtain ⟨inputs, c, hr, p, hfailure⟩ := failure
  obtain ⟨pre, hprefix⟩ := hr
  obtain ⟨σ, hσ, havoid⟩ := P.admissible_omitting hn c p
  have ha := P.prepend_admissible hprefix hσ
  refine ⟨inputs, Schedule.prepend pre σ, ha, ?_⟩
  intro t b hd
  have endDecision (u : Nat) (hu : t ≤ pre.length + u) :
      Decided (P.state c σ u) b := by
    obtain ⟨p', hp'⟩ := hd
    have persist {v : Nat} (hv : t ≤ v) :
        (P.state (P.initial inputs) (Schedule.prepend pre σ) v p').decided b := by
      induction hv with
      | refl => exact hp'
      | step _ ih =>
        rw [state_succ]
        exact P.decided_persists ih _
    exact ⟨p', P.prepend_state hprefix σ u ▸ persist hu⟩
  apply hfailure
  refine ⟨σ.prefix t, P.state c σ t, b, Legal.finiteRun P hσ.legal t, ?_, endDecision t (by omega)⟩
  intro e hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  exact havoid i
```

#### same_actor_post_event_color

Replay a deciding path that omits that actor after each candidate prefix. Extra sends by the actor leave old occurrence indices intact.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L880)

```lean
/-- When both events have the same actor, replay a finite decision path omitting
that actor after each of the two candidate prefixes. The replay uses the original
occurrences even if either prefix has added new sends. -/
theorem same_actor_post_event_color (hagree : P.Agreement) (progress : P.OmissionProgress)
    {inputs : Fin n → Bool} {c : Config n M S} {e f : Event n} {x y : Bool}
    (hr : P.Reach (P.initial inputs) c)
    (he : e.Enabled c) (hf : f.Enabled c) (hfe : f ≠ e) (hactor : f.actor = e.actor)
    (hx : P.Univalent (P.step c e) x) (hy : P.Univalent (P.step (P.step c f) e) y) :
    x = y := by
  by_contra hxy
  have hx' := P.canDecide_before (P.step_reach he) hx.1
  have hy' := P.canDecide_before
    (Reach.trans P (P.step_reach hf) (P.step_reach (P.enabled_persists he f hfe))) hy.1
  have hb : P.Bivalent c := by
    cases x <;> cases y <;> first | contradiction | exact ⟨hx', hy'⟩ | exact ⟨hy', hx'⟩
  obtain ⟨es, d, b, hd, ha, q, hq⟩ := progress inputs c hr e.actor
  have hqp : q ≠ e.actor := by
    intro h
    subst q
    rw [Run.eq_at_of_omits P hd ha] at hq
    exact P.no_decision_of_bivalent hagree hr hb b ⟨e.actor, hq⟩
  have hfext : ExtendsOutside e.actor c (P.step c f) :=
    hactor ▸ P.extendsOutside_step c f
  obtain ⟨u, hu, huView⟩ := Run.replay P hd (P.extendsOutside_step c e) ha
  obtain ⟨v, hv, hvView⟩ := Run.replay P hd
    (extendsOutside_trans hfext (P.extendsOutside_step (P.step c f) e)) ha
  exact hxy ((hx.2 b ⟨u, ⟨es, hu⟩, q, huView.1 q hqp ▸ hq⟩).symm.trans
    (hy.2 b ⟨v, ⟨es, hv⟩, q, hvView.1 q hqp ▸ hq⟩))
```

#### sent_to_correct_is_delivered

Every message ever sent to a correct process is eventually received. The proof uses the receiver’s infinite activity and makes no progress assumption about the sender.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L375)

```lean
/-- Reliability applies to every send to a correct process, including when the
sender later stops. Receipt is unique by no_duplicate_delivery. -/
theorem sent_to_correct_is_delivered {inputs : Fin n → Bool} {σ : Schedule n}
    (hf : P.DeliveryFair (P.initial inputs) σ) {p : Fin n}
    (hc : Correct σ p) {m : Occurrence n} {payload : M} {t : Nat}
    (hs : (P.state (P.initial inputs) σ t m.sender).sent[m.index]? = some (p, payload)) :
    ∃ u, σ u = ⟨p, some m⟩ := by
  classical
  by_cases h : (P.state (P.initial inputs) σ t p).taken m
  · obtain ⟨u, _, hu⟩ := (P.taken_iff_delivered inputs σ t p m).mp h
    exact ⟨u, hu⟩
  · obtain ⟨u, _, hu⟩ := hf t p m payload hc ⟨hs, h⟩
    exact ⟨u, hu⟩
```

#### steps_commute

Each step changes only its actor’s history. Appending sends preserves all older send positions, so each enabled receive sees the same input in either order.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashFLP.lean#L130)

```lean
theorem steps_commute {c : Config n M S} {e f : Event n}
    (he : e.Enabled c) (hf : f.Enabled c) (hne : e.actor ≠ f.actor) :
    P.step (P.step c e) f = P.step (P.step c f) e := by
  funext p
  by_cases hpe : p = e.actor
  · subst p
    rw [step_other _ _ _ hne, step_actor, step_actor, step_other _ _ _ hne,
      P.received_persists he f]
  by_cases hpf : p = f.actor
  · subst p
    rw [step_other _ _ _ hne.symm, step_actor, step_actor, step_other _ _ _ hne.symm,
      P.received_persists hf e]
  simp [step_other, hpe, hpf]
```

#### diameter

Only estimates with actual broadcasts enter the hull. The next midpoint uses a complete waiting set of such estimates. Empty rounds place no obligation on the bound.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashMajorityApproximation.lean#L138)

```lean
theorem diameter (r : ℕ) : P.Diameter r := by
  induction r with
  | zero =>
    intro p q _ _
    change (scale (P.input p)).val - (scale (P.input q)).val ≤ radius 0
    have hp := (scale (P.input p)).property.2
    have hq := (scale (P.input q)).property.1
    norm_num [radius]
    linarith
  | succ r ih =>
    intro p q hp hq
    have rp := P.ready hp
    have rq := P.ready hq
    have prior := (P.net.ready_provenance rp ⟨0, P.quorum_pos⟩).1
    obtain ⟨lo, hi, hull, width⟩ := P.hull_of_diameter ih ⟨_, prior⟩
    have resilient := P.majority
    have contraction := midpoint_sub_le _ _ P.quorum_pos
      (show f < n - f by omega) (show n ≤ n - f + f by omega)
      (P.view_consistent rp) (P.view_consistent rq)
      (P.view_in_hull hull rp) (P.view_in_hull hull rq)
    change midpoint P.quorum_pos (P.net.view (P.frame r) p f).value -
      midpoint P.quorum_pos (P.net.view (P.frame r) q f).value ≤ radius (r + 1)
    rw [show radius (r + 1) = radius r / 2 by unfold radius; rw [pow_succ]; ring]
    linarith
```

#### solves_approximate_agreement

Every observed output lies in the input range and any two outputs are within the tolerance, even when a decider later crashes. Each process decides at most once. Every surviving, cofinally scheduled process eventually decides when at most f processes crash.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashMajorityApproximation.lean#L355)

```lean
/-- Safety applies to every output, including those of actors which crash
later. Progress requires cofinal scheduling of survivors and the crash budget. -/
theorem solves_approximate_agreement :
    (∀ q t v lo hi, (∀ p, lo ≤ P.input p ∧ P.input p ≤ hi) →
      P.output q t = some v → lo ≤ v ∧ v ≤ hi) ∧
    (∀ p q t u v w, P.output p t = some v → P.output q u = some w → |v - w| ≤ P.tolerance) ∧
    (∀ q t u v w, P.output q t = some v → P.output q u = some w → t = u ∧ v = w) ∧
    ((Finset.univ.filter fun p => P.net.cutoff p ≠ ⊤).card ≤ f →
      (∀ p, P.net.cutoff p = ⊤ → Cofinal P.net.actor p) →
      ∀ q, P.net.cutoff q = ⊤ → ∃ t v, P.output q t = some v) :=
  ⟨fun _ _ _ _ _ => P.valid, fun _ _ _ _ _ _ => P.agreement,
    fun _ _ _ _ _ => P.integrity, fun budget fair _ => P.terminates budget fair⟩
```

#### midpoint_sub_le

The views retain distinct sender identities. A strict majority forces the minimum of either view below the maximum of the other. The two opposite extreme ranks then bound the midpoint difference by half the diameter.

[Lean source](../DistributedAlgorithms/IOA/AsyncCrashMajorityApproximationRanks.lean#L29)

```lean
/-- A strict majority forces two views' ranges to overlap even if their
senders differ. Opposite extremes then bound the midpoint difference. -/
theorem midpoint_sub_le (x y : View n m) {f : ℕ} {est : Fin n → ℝ}
    (positive : 0 < m) (size : f < m) (population : n ≤ m + f)
    (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    {lo hi : ℝ} (bx : ∀ i, lo ≤ x.value i ∧ x.value i ≤ hi)
    (by' : ∀ i, lo ≤ y.value i ∧ y.value i ≤ hi) :
    midpoint positive x.value - midpoint positive y.value ≤ (hi - lo) / 2 := by
  have cross := CrashApproximation.rank_shift x y hx hy population
    (first positive) (last positive) (by
      change 0 + f ≤ m - 1
      omega)
  have high := (CrashApproximation.ranked_bounds x.value bx (last positive)).2
  have low := (CrashApproximation.ranked_bounds y.value by' (first positive)).1
  unfold midpoint
  linarith
```

#### broadcast_unique

The origin’s counter advances on each application request, even when the next request carries the same value.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L199)

```lean
theorem broadcast_unique (r : Run n M) {t1 t2 : Nat} {p1 p2 : Fin n} {m1 m2 : Packet n M}
    (ha1 : r.action t1 = .broadcast p1 m1) (ha2 : r.action t2 = .broadcast p2 m2)
    (htag : m1.1 = m2.1) :
    t1 = t2 ∧ m1 = m2 := by
  have ht := r.broadcast_time_unique ha1 ha2 htag
  refine ⟨ht, ?_⟩
  rw [ht] at ha1
  rw [ha1] at ha2
  injection ha2 with _ hm
```

#### deliver_of_correct_origin

Fair local service propagates the tagged packet to the recipient, which finishes its own relay and delivers.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L782)

```lean
/-- A correct origin initiates propagation to every correct recipient. -/
theorem deliver_of_correct_origin (r : Run n M) (fair : r.Fair)
    {p q : Fin n} {m : Packet n M} {t : Nat}
    (origin : r.Correct p) (recipient : r.Correct q)
    (issued : r.action t = .broadcast p m) :
    ∃ k, r.action k = .deliver q m :=
  r.eventually_deliver_of_known fair q m recipient
    (r.known_of_sent fair (p, q) m recipient
      (r.eventually_send fair (p, q) m (t + 1) origin (r.broadcast_known issued)))
```

#### deliver_of_delivery

The deliverer has already enqueued a copy for every recipient. Each correct recipient can complete the relay.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L792)

```lean
/-- Delivery by any process guarantees delivery by every correct process,
even when the delivering process crashes immediately afterward. -/
theorem deliver_of_delivery (r : Run n M) (fair : r.Fair)
    {p q : Fin n} {m : Packet n M} {t : Nat}
    (recipient : r.Correct q) (delivered : r.action t = .deliver p m) :
    ∃ k, r.action k = .deliver q m := by
  obtain ⟨j, _, sent⟩ := r.forwarded_history (r.deliver_forwarded delivered q)
  exact r.eventually_deliver_of_known fair q m recipient
    (r.known_of_sent fair (p, q) m recipient ⟨j, sent⟩)
```

#### deliver_provenance

Relaying and FIFO reception only copy packets already introduced by an application broadcast.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L549)

```lean
theorem deliver_provenance (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .deliver p m) :
    ∃ j < t, r.action j = .broadcast m.1.1 m :=
  r.known_provenance (r.deliver_known ha)
```

#### deliver_unique

One origin owns the payload for each tag, and a delivered entry persists across later steps.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L554)

```lean
theorem deliver_unique (r : Run n M) {t1 t2 : Nat} {p : Fin n} {m1 m2 : Packet n M}
    (ha1 : r.action t1 = .deliver p m1) (ha2 : r.action t2 = .deliver p m2)
    (htag : m1.1 = m2.1) :
    t1 = t2 ∧ m1 = m2 := by
  have ⟨_, _, hb1⟩ := r.deliver_provenance ha1
  have ⟨_, _, hb2⟩ := r.deliver_provenance ha2
  have hm : m1 = m2 := (r.broadcast_unique hb1 hb2 htag).2
  refine ⟨?_, hm⟩
  by_cases h1 : t1 < t2
  · have hd := r.delivered_mono (Nat.succ_le_of_lt h1) (r.deliver_delivered ha1)
    rw [hm] at hd
    exact False.elim (r.deliver_fresh ha2 hd)
  · by_cases h2 : t2 < t1
    · have hd := r.delivered_mono (Nat.succ_le_of_lt h2) (r.deliver_delivered ha2)
      rw [← hm] at hd
      exact False.elim (r.deliver_fresh ha1 hd)
    · omega
```

#### eventually_receive

The next receive removes a head, while sends can only add packets behind the current one.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L701)

```lean
/-- Channel fairness serves each particular FIFO occurrence in finitely many
steps. Later sends append behind the occurrence and cannot increase its rank. -/
theorem eventually_receive (r : Run n M) (hfair : r.Fair) (e : Port n)
    (hq : r.Correct e.2) {t : Nat} {m : Packet n M}
    (pending : m ∈ (r.state t).queue e) :
    ∃ k ≥ t, r.action k = .receive e m := by
  classical
  obtain ⟨before, after, queue⟩ := List.append_of_mem pending
  suffices aux : ∀ (rank : Nat) (t : Nat) (before after : List (Packet n M)),
      before.length = rank → (r.state t).queue e = before ++ m :: after →
      ∃ k ≥ t, r.action k = .receive e m by
    exact aux before.length t before after rfl queue
  intro rank
  induction rank using Nat.strong_induction_on with
  | ind rank ih =>
    intro t before after hlen hqueue
    have someReceive := exists_receive r hfair e hq (t := t) (by simp [hqueue])
    let first := Nat.find someReceive
    obtain ⟨hf, x, hx⟩ := Nat.find_spec someReceive
    obtain ⟨added, hadded⟩ := queue_extension r e (t := first) hf (by
      intro j hj hjf hm
      exact (Nat.find_min someReceive hjf) ⟨hj, hm⟩)
    have hpop := receive_queue (hx ▸ r.step first)
    rw [hqueue, List.append_assoc] at hadded
    cases before with
    | nil =>
      have hx' : m = x := by simpa [hadded] using congrArg List.head? hpop
      exact ⟨first, hf, hx' ▸ hx⟩
    | cons y rest =>
      have tail : (r.state (first + 1)).queue e = rest ++ m :: (after ++ added) := by
        have h := List.cons.inj (hadded.symm.trans hpop)
        exact h.2.symm
      obtain ⟨k, hk, hm⟩ := ih rest.length (by simp at hlen; omega)
        (first + 1) rest (after ++ added) rfl tail
      exact ⟨k, by omega, hm⟩
```

#### reliable_broadcast

The visible events satisfy integrity, correct-origin validity and uniform agreement.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L816)

```lean
/-- Separate FIFO sends implement tagged reliable broadcast, with no majority
requirement. The sending or delivering process may subsequently crash. -/
theorem reliable_broadcast (r : Run n M) (fair : r.Fair) : r.ReliableBroadcast where
  prior_broadcast := r.deliver_provenance
  at_most_once := r.deliver_unique
  validity := r.deliver_of_correct_origin fair
  uniform_agreement := r.deliver_of_delivery fair
```

#### project_port

A send appends one packet and a receive pops the head. Other actions leave this port unchanged.

[Lean source](../DistributedAlgorithms/IOA/AsyncTaggedReliableBroadcast.lean#L79)

```lean
/-- Each physical port is the Chapter 8 FIFO channel. Other actions stutter
on this port, including either endpoint's crash. -/
theorem Step.project_port {s s' : State n M} {a : Action n M}
    (step : Step s a s') (e : Port n) :
    match a.onPort e with
    | some wire => (SerialFIFO.single (Packet n M)).step (s.queue e) wire (s'.queue e)
    | none => s'.queue e = s.queue e := by
  cases step with
  | send port m _ _ _ =>
    by_cases he : e = port
    · subst port
      simp [Action.onPort, SerialFIFO.single, SerialFIFO.channel]
    · simp [Action.onPort, he]
  | receive port m tail _ head =>
    by_cases he : e = port
    · subst port
      simpa [Action.onPort, SerialFIFO.single, SerialFIFO.channel] using head
    · simp [Action.onPort, he]
  | broadcast | deliver | crash | idle => rfl
```

#### retimeReplay

Reinsert stops at dedicated clock slots after the marked cut. Each stopped port has already stopped issuing original actions, so the delay preserves every client replay.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicSubstitution/RetimedStops.lean#L1015)

```lean
/-- Explicit retimed `BlockingStep` replay for port `p` over `retimeWord`:
if `p` stopped at `t₀`, it stutters in its saved pre-stop phase `run.state t₀` until
`stopTick n (retime p) (slotOf p)`, then transitions to `.stopped`. -/
noncomputable def retimeReplay
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    (hSlotPort : ∀ i, slotOf (portOf i) = i)
    (pad : H) (retime : P → Nat)
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    (hretime : ∀ t s, w.get? t = some (.stop p s) → t ≤ retime p) :
    WordReplay (BlockingStep p visibleStep invokes returns) (.running initial)
      (retimeWord portOf pad retime w) := by
  classical
  exact
    if h : ∃ t₀ s, w.get? t₀ = some (.stop p s) then
      retimeReplayStop hPortSlot hSlotPort pad retime run
        h.choose_spec.choose_spec
        (hretime h.choose h.choose_spec.choose h.choose_spec.choose_spec)
    else
      retimeReplayNoStop portOf pad retime run (fun t s ht => h ⟨t, s, ht⟩)
```

#### ambientInfiniteWitness_of_prefixes

Compactness over finite invocation indices and cuts yields one serialization on the full physical clock, including silent transport steps and quiescent tails.

[Lean source](../DistributedAlgorithms/SharedMemory/SparseAmbientHistory.lean#L935)

```lean
/-- Direct lift from finite-prefix `IntervalWitness` (such as `abd_swmr_crash_prefix_interval`)
to a coherent ambient-time `AmbientInfiniteWitness`. -/
theorem ambientInfiniteWitness_of_prefixes
    {stepRel : State → Input → Output → State → Prop}
    {step : State → Input → Output × State}
    (det : ∀ s inp out s', stepRel s inp out s' → step s inp = (out, s'))
    {initial : State} {ev : SparseStream Input Output}
    (prefixes : ∀ N, ∃ points : List (Placed (sparsePrefix ev N)),
      IntervalWitness stepRel initial (sparsePrefix ev N) points) :
    Nonempty (AmbientInfiniteWitness step initial ev) := by
  have wf : SparseWellFormed ev := sparseWellFormed_of_prefixes fun N => by
    obtain ⟨_, hw⟩ := prefixes N
    exact hw.1.1
  obtain ⟨w, _, _⟩ := ambientInfiniteWitness_of_allowed_nodes (allowed := fun _ => True) wf fun N => by
    obtain ⟨points, hw⟩ := prefixes N
    exact ⟨ambientPlacement ev N points, ambientNode_of_intervalWitness det hw⟩
  exact ⟨w⟩
```

#### abd_swmr_client_progress

Deduct the bounded failure set from the population to get a strict surviving majority. Every invocation at an excluded-from-failure port obtains a response with the matching operation identifier.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDClientHistory.lean#L791)

```lean
/-- Under the strict-majority bound, every well-formed call at a nonfailed
port receives its matching reply. The failure set may include a port only
once, irrespective of how often its stop input is delivered. -/
theorem abd_swmr_client_progress
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (fair : r.IsFairExecution (tasks v0 writer))
    (client : SWMRWellFormedClient writer r) {failed : Finset (Fin n)} {f : Nat}
    (bound : failed.card ≤ f) (majority : 2 * f < n)
    (containsStops : ∀ j i t, r.events.get? j = some (.stop i, t) → i ∈ failed)
    {k i inp t} (correct : i ∉ failed) (call : r.events.get? k = some (.invoke i inp, t)) :
    ∃ j > k, ∃ out cfg, r.events.get? j = some (.respond i out, cfg) ∧
      (node (r.stateAt j) i).opSeq = (node (r.stateAt k) i).opSeq := by
  let alive := (Finset.univ : Finset (Fin n)) \ failed
  have count : alive.card = n - failed.card := by
    simp [alive, Finset.card_sdiff_of_subset (Finset.subset_univ failed)]
  have live j (member : j ∈ alive) : j ∉ failed := (Finset.mem_sdiff.mp member).2
  have survivor : AliveSet r alive := fun j member =>
    alive_without_stop fair.1 (fun l cfg hit => live j member (containsStops l j cfg hit))
  exact abd_swmr_invocation_eventually_matched fair client
    (by rw [count]; omega) survivor (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, correct⟩) call
```

#### abd_swmr_crash_prefix_interval

Complete the stop-free replay without issuing further calls, then restrict its linearization. The resulting witness may retain a pending write exposed by a read.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDClientHistory.lean#L778)

```lean
/-- Every finite client history of SWMR ABD is linearizable, including a
history with an unfinished write that has already been observed by a reader.
Only the continuation of the stop-free replay uses fairness. -/
theorem abd_swmr_crash_prefix_interval
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (run : r.IsExecution (network v0 writer))
    (client : SWMRWellFormedClient writer r) (N : Nat) :
    ∃ points : List (Placed (prefixHistory r N)),
      IntervalWitness registerStep v0 (prefixHistory r N) points := by
  obtain ⟨xs, replay, replayClient, stops, history⟩ := abd_swmr_stop_free_history run client N
  obtain ⟨h, ops, linear, initialSegment⟩ := completed_extension replay replayClient stops
  rw [← history, List.prefix_iff_eq_take.mp initialSegment]
  exact intervalWitness_take (interval_complete linear) _
```

#### abd_swmr_invocation_eventually_matched

Take the first reply after the invocation, so its operation identifier has not yet changed.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDClientHistory.lean#L358)

```lean
/-- Every invocation at a surviving port has a later response with its own
operation identifier. The first response after the invocation witnesses
the claim, under the majority and network fairness hypotheses. -/
theorem abd_swmr_invocation_eventually_matched
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer)) (client : SWMRWellFormedClient writer r)
    {alive : Finset (Fin n)} (majority : n < 2 * alive.card) (survive : AliveSet r alive)
    {k i inp s'} (live : i ∈ alive) (invoke : r.events.get? k = some (.invoke i inp, s')) :
    ∃ j > k, ∃ out cfg, r.events.get? j = some (.respond i out, cfg) ∧
      (node (r.stateAt j) i).opSeq = (node (r.stateAt k) i).opSeq := by
  have eventually := abd_swmr_eventually_responds fair majority survive live
    (invoke_active fair.1 client invoke)
  let replyAt j := k + 1 ≤ j ∧ ∃ out cfg, r.events.get? j = some (.respond i out, cfg)
  have existsReply : ∃ j, replyAt j := eventually
  classical
  let j := Nat.find existsReply
  obtain ⟨later, out, cfg, hit⟩ := Nat.find_spec existsReply
  refine ⟨j, later, out, cfg, hit, seq_preserved_until_reply fair.1 i (Nat.le_of_lt later) ?_⟩
  intro m _ before out' cfg' response
  have strictlyLater : k + 1 ≤ m := by
    by_contra! notLater
    have eq : m = k := by omega
    subst m
    rw [invoke] at response
    cases response
  exact (Nat.find_min existsReply before) ⟨strictlyLater, out', cfg', response⟩
```

#### abd_swmr_prefix_wellFormed

Calls and responses each use unique local operation identifiers, every reply has an earlier call, and consecutive calls on a port have an intervening reply.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDClientHistory.lean#L492)

```lean
/-- The operation identifiers in an executable, well-formed ABD client
history uniquely match responses to calls and enforce sequential use at
each port. -/
theorem abd_swmr_prefix_wellFormed
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (run : r.IsExecution (network v0 writer))
    (client : SWMRWellFormedClient writer r) (N : Nat) :
    WellFormed (prefixHistory r N) := by
  let h := prefixHistory r N
  have inv {i : Fin h.length} {key inp} (event : h.get i = .invoke key inp) :=
    (histEvent_at_stepOfIdx r N i).1 key inp event
  have resp {i : Fin h.length} {key out} (event : h.get i = .respond key out) :=
    (histEvent_at_stepOfIdx r N i).2 key out event
  have strict : StrictMono (stepOfIdx r N) := fun _ _ lt => stepOfIdx_strictMono r N lt
  have inj := strict.injective
  refine ⟨?_, ?_, ?_⟩
  · intro i j same kind
    change (h.get i).key = (h.get j).key at same
    change (h.get i).isInvocation = (h.get j).isInvocation at kind
    cases ei : h.get i with
    | invoke ki a =>
        cases ej : h.get j with
        | respond kj b => rw [ei, ej] at kind; cases kind
        | invoke kj b =>
            simp only [ei, ej, Event.key] at same
            subst kj
            obtain ⟨p, x, hp, idp, call₁⟩ := inv ei
            obtain ⟨q, y, hq, idq, call₂⟩ := inv ej
            have eq : q = p := Fin.ext (hq.trans hp.symm)
            subst q
            exact inj (invoke_opSeq_unique run client call₁ call₂ (idp.trans idq.symm))
    | respond ki a =>
        cases ej : h.get j with
        | invoke kj b => rw [ei, ej] at kind; cases kind
        | respond kj b =>
            simp only [ei, ej, Event.key] at same
            subst kj
            obtain ⟨p, x, hp, idp, reply₁⟩ := resp ei
            obtain ⟨q, y, hq, idq, reply₂⟩ := resp ej
            have eq : q = p := Fin.ext (hq.trans hp.symm)
            subst q
            exact inj (respond_opSeq_unique run reply₁ reply₂ (idp.trans idq.symm))
  · intro j kind
    change (h.get j).isInvocation = false at kind
    cases ej : h.get j with
    | invoke => rw [ej] at kind; cases kind
    | respond key out =>
        obtain ⟨p, cfg, process, sequence, reply⟩ := resp ej
        obtain ⟨k, before, inp, t, call, seq⟩ := matching_invoke_of_respond run reply
        obtain ⟨i, index, ei⟩ := exists_idx_of_invoke r (before.trans (stepOfIdx_lt r N j)) call
        have equalKey : (⟨p.val, (node (r.stateAt k) p).opSeq⟩ : Key) = key := by
          cases key
          simp_all
        refine ⟨i, (stepOfIdx_lt_iff r N).mp (index ▸ ?_), ?_, ?_⟩
        · exact before
        · rw [ei, equalKey]; rfl
        · rw [ei]; rfl
  · rintro i j ⟨order, kind₁, kind₂, process⟩
    change (h.get i).isInvocation = true at kind₁
    change (h.get j).isInvocation = true at kind₂
    change (h.get i).key.process = (h.get j).key.process at process
    cases ei : h.get i with
    | respond => rw [ei] at kind₁; cases kind₁
    | invoke key₁ a =>
        cases ej : h.get j with
        | respond => rw [ej] at kind₂; cases kind₂
        | invoke key₂ b =>
            simp only [ei, ej, Event.key] at process
            obtain ⟨p, x, hp, idp, call₁⟩ := inv ei
            obtain ⟨q, y, hq, _, call₂⟩ := inv ej
            have eq : q = p := Fin.ext (hq.trans (process.symm.trans hp.symm))
            subst q
            obtain ⟨k, lo, hi, out, t, reply, seq⟩ :=
              first_reply_between_invokes run client (stepOfIdx_strictMono r N order) call₁ call₂
            obtain ⟨l, index, el⟩ := exists_idx_of_respond r (hi.trans (stepOfIdx_lt r N j)) reply
            have matching : (⟨p.val, (node (r.stateAt k) p).opSeq⟩ : Key) = key₁ := by
              cases key₁
              simp_all
            refine ⟨l, (stepOfIdx_lt_iff r N).mp ?_, (stepOfIdx_lt_iff r N).mp ?_, ?_⟩
            · rwa [index]
            · rwa [index]
            · unfold ObservedResponse
              rw [el, matching]
              exact ⟨rfl, rfl⟩
```

#### abd_swmr_stop_free_history

Retain the same FIFO deliveries. Live endpoints agree with the original states, while the replay uses input-enabled reception at ports that had stopped. The register call and response log is identical.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDClientHistory.lean#L225)

```lean
/-- Stops can be omitted from a finite well-formed SWMR ABD prefix without
changing its invocation/reply history. FIFO deliveries stay in order even
if their destination had stopped in the original execution. This replay
claims equality of the register history, with stop events omitted. -/
theorem abd_swmr_stop_free_history
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (run : r.IsExecution (network v0 writer)) (client : SWMRWellFormedClient writer r)
    (k : Nat) :
    ∃ xs : List (ABDAct n Val × ABDConfig n Val),
      let p := Path.ofList r.start xs
      p.IsExecution (network v0 writer) ∧
      SWMRWellFormedClient writer p ∧
      (∀ j i t, p.events.get? j ≠ some (.stop i, t)) ∧
      prefixHistory p xs.length = prefixHistory r k := by
  let P k := ∃ xs : List (ABDAct n Val × ABDConfig n Val),
    let p := Path.ofList r.start xs
    p.IsExecution (network v0 writer) ∧ SWMRWellFormedClient writer p ∧
    (∀ j i t, p.events.get? j ≠ some (.stop i, t)) ∧
    prefixHistory p xs.length = prefixHistory r k ∧
    ReplayAgreement (r.stateAt k) (p.stateAt xs.length)
  suffices result : P k by
    obtain ⟨xs, valid, wf, stops, hist, _⟩ := result
    exact ⟨xs, valid, wf, stops, hist⟩
  induction k with
  | zero =>
      refine ⟨[], ⟨run.1, ?_⟩, ?_, ?_, rfl, ?_⟩
      · intro j a t hit; cases j <;> cases hit
      · intro j i inp t hit; cases j <;> cases hit
      · intro j i t hit; cases j <;> cases hit
      · refine ⟨?_, fun _ _ => rfl, fun _ => rfl⟩
        intro i
        have init := run.1 (.inl i)
        change node r.start i = initState v0 at init
        change (node r.start i).stopped = false
        rw [init]
        rfl
  | succ k ih =>
      obtain ⟨xs, valid, wf, stops, hist, agree⟩ := ih
      let p := Path.ofList r.start xs
      cases hit : r.events.get? k with
      | none =>
          refine ⟨xs, valid, wf, stops, ?_, ?_⟩
          · simp [prefixHistory, historyAt, hit, hist]
          · simpa only [Path.stateAt, hit] using agree
      | some pair =>
          obtain ⟨a, s'⟩ := pair
          have step := run.2 k a s' hit
          have state : r.stateAt (k + 1) = s' := by simp [Path.stateAt, hit]
          by_cases isStop : ∃ i, a = .stop i
          · obtain ⟨i, rfl⟩ := isStop
            refine ⟨xs, valid, wf, stops, ?_, ?_⟩
            · simp [prefixHistory, historyAt, hit, hist]
            · rw [state]
              exact replay_stop step agree
          · have accepted : AcceptedInvoke (writer := writer) (r.stateAt k) a := by
              cases a with
              | invoke i inp => exact client k i inp s' hit
              | stop | send | receive | internal | respond => trivial
            obtain ⟨t', lifted, relation⟩ :=
              replay_nonstop step agree accepted (fun j h => isStop ⟨j, h⟩)
            let q := Path.ofList r.start (xs ++ [(a, t')])
            have same j (before : j < xs.length) : q.events.get? j = p.events.get? j :=
              List.getElem?_append_left before
            have last : q.events.get? xs.length = some (a, t') :=
              by change (xs ++ [(a, t')])[xs.length]? = _; simp
            have atLast : q.stateAt xs.length = p.stateAt xs.length := Path.stateAt_eq_of_prefix (r := q) (q := p) rfl xs.length same
            have atEnd : q.stateAt (xs ++ [(a, t')]).length = t' := by
              simp [q, Path.stateAt, last]
            have eqLast {j : Nat} {e : ABDAct n Val} {t : ABDConfig n Val}
                (caught : q.events.get? j = some (e, t)) (bound : xs.length ≤ j) :
                j = xs.length ∧ a = e := by
              have within : j < (xs ++ [(a, t')]).length :=
                (List.getElem?_eq_some_iff.mp caught).1
              have eq : j = xs.length := by simp at within; omega
              subst j
              exact ⟨rfl, congrArg Prod.fst (Option.some.inj (last.symm.trans caught))⟩
            refine ⟨xs ++ [(a, t')], append_legal_step valid lifted, ?_, ?_, ?_, ?_⟩
            · intro j i inp t caught
              by_cases before : j < xs.length
              · rw [Path.stateAt_eq_of_prefix (r := q) (q := p) rfl j fun l hl => same l (hl.trans before)]
                exact wf j i inp t ((same j before).symm.trans caught)
              · obtain ⟨rfl, eq⟩ := eqLast caught (Nat.le_of_not_gt before)
                subst a
                rw [atLast, ← agree.2.1 i accepted.2.1]
                exact accepted
            · intro j i t caught
              by_cases before : j < xs.length
              · exact stops j i t ((same j before).symm.trans caught)
              · exact isStop ⟨i, (eqLast caught (Nat.le_of_not_gt before)).2⟩
            · have observed := replay_eventHistory step agree accepted
              change prefixHistory q ((xs ++ [(a, t')]).length) = _
              simp only [List.length_append, List.length_singleton, prefixHistory]
              rw [history_prefix_eq (p := q) (q := p) rfl same, hist]
              congr 1
              cases a <;> simp [historyAt, last, hit, atLast, EventHistory] at observed ⊢
              all_goals exact observed.symm
            · change ReplayAgreement (r.stateAt (k + 1))
                (q.stateAt (xs ++ [(a, t')]).length)
              rw [atEnd, state]
              exact relation
```
