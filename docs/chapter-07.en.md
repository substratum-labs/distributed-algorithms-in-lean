# Chapter 7 · Variants of agreement

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Weaker decision requirements change solvability. Atomic commitment adds constraints on votes.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/7"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 344 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[7.3.1 · Atomic commitment](#section-7-1) · [7.3.2 · TwoPhaseCommit](#section-7-2) · [7.3.3 · ThreePhaseCommit](#section-7-3) · [Chapter 7 · Atomic commitment checklist](#section-7-4) · [7.3.1 and 7.3.4 · Atomic commitment lower bounds](#section-7-5) · [7.1.1 · What does k-agreement require?](#section-7-6) · [7.1.2 · FloodMin on a complete network](#section-7-7) · [7.1.3 · Which views can coexist after one crash round?](#section-7-8) · [7.1.3 · Why must some survivor still be undecided on a carried chain?](#section-7-9) · [7.1.3 · Filling a cycle of views after one crash round](#section-7-10) · [7.1.3 · When crash-round images share a face](#section-7-11) · [7.1.3 · Which observations can survive several rounds?](#section-7-12) · [Attaching the outcomes of a crash round](#section-7-13) · [Filling cycles across successive crash rounds](#section-7-14) · [How input choices change the observation complex](#section-7-15) · [The round lower bound for k-set agreement](#section-7-16) · [7.2 · Approximate agreement by parallel consensus](#section-7-17) · [7.2 · Iteration with local stopping](#section-7-18) · [§7.4 · Sources and results](#section-7-19) · [§7.5 · Exercise evidence](#section-7-20) · [Chapter 7 · Section-to-proof map](#section-7-21)

<a id="section-7-1"></a>

## 7.3.1 · Atomic commitment

A participant votes on whether a transaction may commit. One no vote rules out commit, including when its owner stops before sending. Every pair of recorded decisions must agree, even if the records are read at different boundaries after either process has stopped. In a failure-free execution everyone must decide, and unanimous yes must lead to commit. With failures a yes voter may remain undecided. [Agreement across boundaries](../DistributedAlgorithms/TwoPhaseCommit.lean#L194) · [Commit validity](../DistributedAlgorithms/TwoPhaseCommit.lean#L199) · [Failure-free outcome](../DistributedAlgorithms/TwoPhaseCommit.lean#L212)

The formal network has n participants and a distinguished coordinator in Fin n, so choosing the coordinator guarantees n ≥ 1. Each process has an immutable, unsigned binary vote. A directed port identifies its sender. On a stopping transition the sender may release any subset of its offered packets and skips its update. This can leave a decided or an undecided state frozen. [Frozen state](../DistributedAlgorithms/TwoPhaseCommit.lean#L62) · [Persistence](../DistributedAlgorithms/TwoPhaseCommit.lean#L79) · [Follow the two wire rounds](#section-7-2)

<a id="section-7-2"></a>

## 7.3.2 · TwoPhaseCommit

Boundary 0 precedes every send. At wire index 0 each peer offers its vote to the coordinator. The coordinator adds its own vote locally and needs a yes in every position to commit. An absent vote forces abort. A peer with a no vote aborts on this first update, even if no notification will follow. A yes peer waits. The timing follows the printed first-round update on p. 184. [Peer at boundary one](../DistributedAlgorithms/TwoPhaseCommit.lean#L121) · [Missing vote](../DistributedAlgorithms/TwoPhaseCommit.lean#L139)

At wire index 1 the coordinator offers its recorded bit to each peer. A live peer with an empty record can now adopt that bit. Every later round leaves the states fixed. Theorem 7.21 gives the correctness result for this protocol. The Lean model also counts each occupied directed wire, including a packet sent to a stopped receiver. Every prefix has at most 2(n−1) sends. A failure-free run reaches exactly that total at boundary 2, with zero sends for n = 1. [Theorem 7.21](../DistributedAlgorithms/TwoPhaseCommit.lean#L232) · [Silence from index two](../DistributedAlgorithms/TwoPhaseCommit.lean#L286) · [Every prefix](../DistributedAlgorithms/TwoPhaseCommit.lean#L314) · [Exact total](../DistributedAlgorithms/TwoPhaseCommit.lean#L322)

If the coordinator stops at index 0 it never records a decision. If it stops at index 1 and releases nothing, its decision from boundary 1 survives. Change only its vote while all peers vote yes and remain live. The peers receive the same empty inboxes in both runs and stay undecided forever, while the coordinator retains opposite decisions. This ambiguity concerns TwoPhaseCommit. [Follow the rotating coordinators in ThreePhaseCommit](#section-7-3). [Stop before tallying](../DistributedAlgorithms/TwoPhaseCommit.lean#L332) · [Permanent blocking](../DistributedAlgorithms/TwoPhaseCommit.lean#L366) · [Equal local histories](../DistributedAlgorithms/TwoPhaseCommit.lean#L393) · [Read the proof and a split-delivery trace](#two-phase-commit)

Sources. [Nancy A. Lynch, Distributed Algorithms (1996), §§7.3.1–7.3.2, Theorem 7.21, pp. 183–185](https://www.educate.elsevier.com/book/details/9781558603486) · [Lynch, MIT 6.852J, Class 6, pp. 39–44](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0628b22125dc0598ad8b1f27422a4f2c_MIT6_852JF09_lec06.pdf#page=39)

<a id="section-7-3"></a>

## 7.3.3 · ThreePhaseCommit

There are n ≥ 1 indexed voters with fixed Boolean votes on a complete, reliable synchronous network. A process that stops during a wire round can send to any subset of peers. It skips the update and then remains silent. A surviving sender reaches even a stopped receiver, whose record stays frozen. [Round program](../DistributedAlgorithms/ThreePhaseCommit.lean#L102) · [Correspondence with Chapter 6](../DistributedAlgorithms/ThreePhaseCommit.lean#L137) · [Skipped update](../DistributedAlgorithms/ThreePhaseCommit.lean#L152)

The initial triple has three phases. (1) Vote. Peers send their votes to 0. A live no voter aborts. Participant 0 counts its own vote locally and becomes ready only if it has every yes, aborting otherwise. (2) Announce abort or ready. A ready coordinator commits after sending if it completes this round. (3) Announce commit if committed. A live peer adopts the announcement and a decided peer keeps its decision. [Rotation and phases](../DistributedAlgorithms/ThreePhaseCommit.lean#L49) · [First update](../DistributedAlgorithms/ThreePhaseCommit.lean#L347) · [Broadcast updates](../DistributedAlgorithms/ThreePhaseCommit.lean#L283)

The termination protocol gives each remaining participant one triple in index order. Its first phase collects statuses from every peer, including both kinds of decided voter. The coordinator counts its own status and ignores empty slots. It keeps an existing decision or adopts a reported decision. With only uncertain and ready statuses, any ready report gives ready and only uncertain gives abort. The two broadcast phases follow the same rules as before. [Recovery choice](../DistributedAlgorithms/ThreePhaseCommit.lean#L80) · [Trace two successive partial broadcasts](#three-phase-commit)

Lemma 7.22 explains the difference between a decision and a frozen ready record. Ready or commit anywhere requires unanimous yes. An abort excludes commit everywhere and ready at every live process. A commit excludes abort everywhere and uncertainty at every live process. Decisions persist, so agreement also holds between different times. [Provenance](../DistributedAlgorithms/ThreePhaseCommit.lean#L392) · [Abort exclusion](../DistributedAlgorithms/ThreePhaseCommit.lean#L399) · [Commit exclusion](../DistributedAlgorithms/ThreePhaseCommit.lean#L407) · [Uniform agreement](../DistributedAlgorithms/ThreePhaseCommit.lean#L421)

If participant 0 completes its triple, every process live at boundary 3 has decided, even if other participants failed (Lemma 7.23). Without failures the decision equals the conjunction of the votes. In any triple that its coordinator completes, every participant completing it has decided. A permanent survivor completes its own triple, hence decides by boundary 3n (Theorem 7.24). If all processes stop, there is no survivor to wait for. [First triple](../DistributedAlgorithms/ThreePhaseCommit.lean#L509) · [Any rotating coordinator](../DistributedAlgorithms/ThreePhaseCommit.lean#L479) · [Strong atomic commitment](../DistributedAlgorithms/ThreePhaseCommit.lean#L547)

Count one message per nonempty directed nonself port, even when the receiver has stopped. Each wire round costs at most n−1 sends. Through boundary 3 the bound is 3(n−1), and through halt at boundary 3n it is 3n(n−1). Without failures, all yes costs exactly 3(n−1) through the first deadline and 3n(n−1) through halt. With any no the corresponding counts are 2(n−1) and 2n(n−1). The later coordinators keep polling and broadcasting after decision. Page 189’s additional termination detector for linear total failure-free traffic remains open. [First bound](../DistributedAlgorithms/ThreePhaseCommit.lean#L625) · [Total bound](../DistributedAlgorithms/ThreePhaseCommit.lean#L632) · [Exact clean prefix](../DistributedAlgorithms/ThreePhaseCommit.lean#L686) · [Exact clean total](../DistributedAlgorithms/ThreePhaseCommit.lean#L690)

[Lynch, Distributed Algorithms (1996), §7.3.3, pp. 185–189](https://www.educate.elsevier.com/book/details/9781558603486) · [MIT 6.852J, Class 6, slides 45–51](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0628b22125dc0598ad8b1f27422a4f2c_MIT6_852JF09_lec06.pdf#page=45)

<a id="section-7-4"></a>

## Chapter 7 · Atomic commitment checklist

§7.1 now includes [the FloodMin upper bound](#section-7-7). [The zero-round lower bound](#section-7-8) matches it for f < k. [The positive-round proof](#section-7-16) covers f ≥ k. The two §7.2 constructions appear below. The table records the atomic commitment results. See [Chapter 7 proof map](#section-7-21).

| Scope | Status | Evidence |
| --- | --- | --- |
| §§7.3.1–7.3.2 · TwoPhaseCommit | Formalized | [Theorem 7.21 and a blocking execution](#section-7-2) |
| §7.3.3 · ThreePhaseCommit | Base protocol formalized | [Theorem 7.24](../DistributedAlgorithms/ThreePhaseCommit.lean#L547) |
| p. 189 · Early termination detector | Unimplemented | Linear total failure-free traffic needs the extension. |
| §7.3.4 · Message lower bound | Formalized | [Lemma 7.26 · Each vote reaches each decider](../DistributedAlgorithms/CommitLowerBounds.lean#L200) · [Lemma 7.27 · Disseminating m origins](../DistributedAlgorithms/CommitTemporal.lean#L140) · [Theorem 7.25 · Failure-free message cost](../DistributedAlgorithms/CommitLowerBounds.lean#L246) |
| §7.3.1 · Round lower bound | Formalized | [The n−1 round bound](../DistributedAlgorithms/CommitLowerBounds.lean#L64) |

The protocol rows give costs for specific implementations. The lower bounds quantify over deterministic programs in the stopping model.

<a id="section-7-5"></a>

## 7.3.1 and 7.3.4 · Atomic commitment lower bounds

Take an arbitrary deterministic synchronous program with n ≥ 1 private votes. Agreement compares decision events across times, even if a decider later stops. Any no vote forbids commit on every stop schedule. With no failures and all yes, a decision must be commit. Weak termination requires everyone to decide in failure-free runs. Strong termination requires every permanent survivor to decide. [Agreement and the two validity rules](../DistributedAlgorithms/CommitLowerBounds.lean#L20) · [Progress without failures](../DistributedAlgorithms/CommitLowerBounds.lean#L29) · [Progress for every permanent survivor](../DistributedAlgorithms/CommitLowerBounds.lean#L32)

For the message bound, allow unrestricted stopping, including all but the observer. Count an actual nonempty point-to-point emission once per recipient and round in the failure-free all-yes run. Boundary zero carries only private votes. In one round a packet carries influence from its sender’s old state, and waiting preserves influence. [Read the actual all-yes wires](../DistributedAlgorithms/CommitLowerBounds.lean#L74) · [Origins at a receiver](../DistributedAlgorithms/CommitTemporal.lean#L26)

Suppose one input has no path to an observer by its decision. Flip that vote to no. Set each reached process’s stop time to the first boundary at which the original traffic reaches it, and suppress all its sends starting on that transition. At an outside observer, every old state and every inbox slot agrees with the yes run. This includes silence, even when changing the vote alone would trigger an extra message. Thus the observer would commit despite the no vote. Exercise 7.20 supplies this witness inside Lemma 7.26. [Flip one vote and stop the cone](../DistributedAlgorithms/CommitLowerBounds.lean#L86) · [Exercise 7.20 witness for Lemma 7.26](../DistributedAlgorithms/CommitLowerBounds.lean#L181) · [Lemma 7.26 · Each vote reaches each decider](../DistributedAlgorithms/CommitLowerBounds.lean#L200)

For Lemma 7.27, order the packets within each round and allow immediate forwarding. Every synchronous path survives this relaxation. With m distinct origins, a receiver that knows all of them needs at least m−1 earlier sends, since every other origin must have sent. After the first full receiver, each of the other n−1 receivers needs another packet. Thus the prefix costs at least n+m−2 point-to-point packets. For m = 1 the source is full at boundary zero. The formal count removes the last packet and its receiver until one full receiver remains. [Embed synchronous paths](../DistributedAlgorithms/CommitTemporal.lean#L80) · [Count sources and receivers](../DistributedAlgorithms/CommitTemporal.lean#L99) · [Lemma 7.27 · Disseminating m origins](../DistributedAlgorithms/CommitTemporal.lean#L140)

Weak termination supplies a decision time for each voter. A finite maximum gives a common horizon. Already by the last first decision all n inputs reach everyone, so at least 2n−2 packets have been sent. A singleton can decide at boundary zero with zero packets. [A finite common decision boundary](../DistributedAlgorithms/CommitLowerBounds.lean#L218) · [Packets by the last first decision](../DistributedAlgorithms/CommitLowerBounds.lean#L234) · [Theorem 7.25 · Failure-free message cost](../DistributedAlgorithms/CommitLowerBounds.lean#L246) · [Why must every yes vote reach every decider?](#commit-message-bound)

For rounds, strong termination supplies survivor progress and uniform agreement supplies survivor agreement. The §6.7 validity condition uses only the two failure-free constant inputs. A faulty all-yes execution may abort. For f+2 ≤ n some execution with at most f stops has a survivor still undecided through boundary f. Its first decision comes no earlier than boundary f+1. Taking f = n−2 gives at least n−1 rounds when n ≥ 2. [The stopping-agreement premises](../DistributedAlgorithms/CommitLowerBounds.lean#L35) · [A survivor still waiting after f rounds](../DistributedAlgorithms/CommitLowerBounds.lean#L49) · [The n−1 round bound](../DistributedAlgorithms/CommitLowerBounds.lean#L64) · [When can a survivor first decide in the slow execution?](#commit-round-bound)

[Nancy A. Lynch, Distributed Algorithms (1996), §7.3.1 p. 183 and §7.3.4 pp. 190–192](https://www.educate.elsevier.com/book/details/9781558603486)

<a id="section-7-6"></a>

## 7.1.1 · What does k-agreement require?

Each of n processes starts with a private input in a totally ordered domain. Up to f processes may stop. For k ≥ 1, k-agreement allows at most k distinct values among all decisions. Each decision must be someone’s initial input. Every process that survives to FloodMin’s boundary R = ⌊f/k⌋+1 decides there. A process that stopped earlier has no decision. One that stops later still contributes its decision to the count. [When a record appears](../DistributedAlgorithms/FloodMin.lean#L188) · [Termination at R](../DistributedAlgorithms/FloodMin.lean#L192) · [Stopping before R](../DistributedAlgorithms/FloodMin.lean#L197) · [Input validity](../DistributedAlgorithms/FloodMin.lean#L200) · [The bound on actual decisions](../DistributedAlgorithms/FloodMin.lean#L216)

At k = 1 this is consensus and the deadline is f+1. At k > f the deadline is one round. For example, take k = 2, f = 1 and inputs (0, 3, 4). Process 0 stops after sending only to process 1. Processes 1 and 2 decide 0 and 3 respectively. Including both crash-round and ordinary sends, the round costs five packets.

Assume n ≥ f+k+1 and at least k+1 possible input values. For f < k, an arbitrary deterministic solution needs one round in the worst case. [The proof at boundary zero](#section-7-8) uses only a failure-free execution. [The positive-round proof](#section-7-16) covers the remaining budgets. The section map below links both §7.2 constructions and the chapter’s remaining main-text results. [Nancy A. Lynch, Distributed Algorithms (1996), §§7.1.1–7.1.2](https://www.educate.elsevier.com/book/details/9781558603486)

<a id="section-7-7"></a>

## 7.1.2 · FloodMin on a complete network

Every live sender offers its old minimum to every other process. A sender that stops during this round may reach any subset of its neighbors and skips its update. A survivor compares its remembered minimum with the scalars on its incoming ports. A stopped process keeps its old value. Without failures, all processes see the global input minimum after one round, including when several inputs attain it. [Scalar packet](../DistributedAlgorithms/FloodMin.lean#L20) · [Synchronous update](../DistributedAlgorithms/FloodMin.lean#L30) · [Frozen state](../DistributedAlgorithms/FloodMin.lean#L39)

Let Aₜ be the set of distinct live minima after t rounds. Every value in Aₜ₊₁ has an old live holder, so Aₜ₊₁ ⊆ Aₜ. Suppose Aₜ₊₁ is nonempty and its largest element is m. For each a < m in that set, an old holder of a must have stopped during this round. If it had completed the round, the receiver holding m would have compared against a, by delivery or local memory. Distinct smaller values require distinct old holders. With d new crashes this gives at most d+1 values. An empty survivor set satisfies the same bound. [Trace one value back](../DistributedAlgorithms/FloodMin.lean#L63) · [Nested live-value sets](../DistributedAlgorithms/FloodMin.lean#L86) · [Find the crashed holder](../DistributedAlgorithms/FloodMin.lean#L114) · [The d+1 bound](../DistributedAlgorithms/FloodMin.lean#L128)

Each identity crashes in at most one round. If every round had k or more new crashes, then Rk > f identities would have to crash. Hence one round loses at most k−1 processes. At its end there are at most k live values, and nesting preserves the bound through decision. [Sum of disjoint crashes](../DistributedAlgorithms/FloodMin.lean#L148) · [Find a round with fewer than k crashes](../DistributedAlgorithms/FloodMin.lean#L171) · [Apply the bound at R](../DistributedAlgorithms/FloodMin.lean#L216)

One occupied directed port costs one packet, even if the receiver has stopped. There are at most R n(n−1) packets in total. An injective code from the input alphabet into b-bit words gives exactly b payload bits per emitted value and at most R n(n−1)b in total. Headers and addresses are separate. [Actual payloads](../DistributedAlgorithms/FloodMin.lean#L225) · [Chapter 6 emission count](../DistributedAlgorithms/FloodMin.lean#L248) · [Packet bound](../DistributedAlgorithms/FloodMin.lean#L261) · [Exact encoded cost](../DistributedAlgorithms/FloodMin.lean#L273) · [Payload-bit bound](../DistributedAlgorithms/FloodMin.lean#L281)

[Trace two partial sends across all three boundaries](#floodmin). Reader exercise (unproved here). For k ≥ 2, take f = k−1 and n = 2k−1. Construct inputs and a first-round fragment that give exactly k distinct decisions.

[Nancy A. Lynch, Distributed Algorithms (1996), §§7.1.1–7.1.2](https://www.educate.elsevier.com/book/details/9781558603486) · [Lynch, MIT 6.852J Class 6, FloodMin correctness](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0628b22125dc0598ad8b1f27422a4f2c_MIT6_852JF09_lec06.pdf)

<a id="section-7-8"></a>

## 7.1.3 · Which views can coexist after one crash round?

Give each live process a vertex (identity, old state) in the predecessor S. A full successor records every survivor, so an absent row means that process has stopped. The old vertices of the survivors form a face F of S. The row at p records its old state and the labeled vertices Vₚ it knows. Each other survivor sends to p over a wire. Process p retains its own state in memory. An earlier stop stays silent, and a sender crashing on this transition may select its recipients independently. [Fill one sender slot](../DistributedAlgorithms/SetAgreementRounds.lean#L40) · [Take one full-information step](../DistributedAlgorithms/SetAgreementRounds.lean#L46) · [A joint schedule witness](../DistributedAlgorithms/SetAgreementRounds.lean#L49)

With at most ℓ new crashes, a schedule deletes at most ℓ vertices and gives F ⊆ Vₚ ⊆ S for every survivor p. Conversely, fix any assignment with these bounds. Keep F alive, stop every sender in S outside F on this transition, and select port u→p exactly when Vₚ contains u. This one schedule realizes all the rows together. For a predecessor with already absent slots, use the preceding transition as their stop time. [Read bounds from a schedule](../DistributedAlgorithms/SetAgreementRounds.lean#L80) · [Construct all partial sends](../DistributedAlgorithms/SetAgreementRounds.lean#L128) · [Build one execution for the whole assignment](../DistributedAlgorithms/SetAgreementRounds.lean#L133) · [Characterize one crash round](../DistributedAlgorithms/SetAgreementRounds.lean#L169)

Write Succ(ℓ, S) for these full successors. Enlarging ℓ preserves each witness. Extending S to a larger parent T costs at most |T|−|S| additional crashes because all added senders can stop silently. For a nonempty finite family Sᵢ, form I from the labeled vertices common to every parent and let c = maxᵢ (|Sᵢ|−|I|). For ℓ ≥ c, the common full successors satisfy ⋂ᵢ Succ(ℓ, Sᵢ) = Succ(ℓ−c, I). [Increase the crash allowance](../DistributedAlgorithms/SetAgreementRounds.lean#L172) · [Charge the extra vertices](../DistributedAlgorithms/SetAgreementRounds.lean#L178) · [Membership in every parent](../DistributedAlgorithms/SetAgreementRounds.lean#L201) · [The largest loss to the intersection](../DistributedAlgorithms/SetAgreementRounds.lean#L214) · [Intersect round images](../DistributedAlgorithms/SetAgreementRounds.lean#L218)

To see the charge, take a common output with survivor face F. Every vertex of F and every heard label must occur in every parent. A parent attaining c spends c deletions to reach I and another |I|−|F| to reach F. Conversely, a schedule from I can spend the saved c failures on the extra vertices of any parent. For example, if two three-process parents differ only in process 0’s label, I contains just processes 1 and 2. At budget one both must survive in a common output. Letting either crash as well would cost two failures in a parent. [Inspect two directed crash fragments](#set-agreement-rounds)

At boundary zero a deterministic process knows its identity and private input. If it decides immediately on input a, it makes the same decision when everyone starts with a. Validity in that unanimous execution forces the value a. Now put k+1 different values at k+1 named processes and run without faults. If everyone decided at zero, these processes alone would produce k+1 different decisions. Hence a permanent survivor is still undecided. [Boundary-zero indistinguishability](../DistributedAlgorithms/SetAgreementRounds.lean#L275) · [Unanimity pins down an immediate decision](../DistributedAlgorithms/SetAgreementRounds.lean#L280) · [A failure-free undecided survivor](../DistributedAlgorithms/SetAgreementRounds.lean#L289)

For k > 0, n ≥ f+k+1 and at least k+1 possible inputs, f < k gives ⌊f/k⌋ = 0. The witness proves the matching one-round worst-case lower bound in this range. FloodMin supplies the upper bound. For k > 1 and f ≥ k, the target is a run with a permanent survivor undecided through ⌊f/k⌋. The [decision obstruction](#section-7-9) reduces this case to constructing carried chains in the crash complex. [The positive-round proof](#section-7-16) constructs the required family. [The matching bound when f < k](../DistributedAlgorithms/SetAgreementRounds.lean#L310)

[Lynch, Distributed Algorithms (1996), §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum and Tuttle, A New Synchronous Lower Bound for Set Agreement (DISC 2001), §5.1, Lemma 1(1–3)](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf)

<a id="section-7-9"></a>

## 7.1.3 · Why must some survivor still be undecided on a carried chain?

Suppose every permanent survivor in every admissible execution has decided by boundary r. Each survivor’s first decision would then give a color to its named local history. The obstruction is to extend this coloring across a family of cells whose vertices coexist in executions. The family is a hypothesis. [The positive-round proof](#section-7-16) constructs it for the complete synchronous crash model. [Lynch, Distributed Algorithms, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum and Tuttle, A New Synchronous Lower Bound for Set Agreement, §§2, 5–6](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf)

At boundary zero, process p knows its input. At t+1 its history contains its own old history and one optional history per sender. Every round uses the same global execution. A stop at t leaves the process live at boundary t and lets it emit on selected directed ports during transition t. It is absent at t+1. To recover a message, decode the visible sender’s state and invoke its send function with the sender, receiver and transition time. On the diagonal, the receiver uses its own history and calls its local send function. A visible process can deliberately send nothing. [One execution supplies every row](../DistributedAlgorithms/SetAgreementDecisions.lean#L25) · [Decoded and physical states agree](../DistributedAlgorithms/SetAgreementDecisions.lean#L76)

A current decision can disappear or change. Searching the observer’s own successive histories in time order recovers the first actual decision through r, including both endpoints. For inputs [3,5,7], stops [0,null,null] and fragments [2,0,0], the first transition delivers from 0 to 1 alone. At receiver 1, sender 0 contributes 9, sender 2 contributes 6 and the self port is silent. The new state is (2·5+1+9+6) mod 23 = 3. Receiver 2 gets a self message of 6 and updates to 18. Its decision 5 at boundary 1 remains its earliest event at boundary 3. Replay applies to arbitrary deterministic protocols. Here process 1 decides 2 at boundary 2, which violates input validity for this execution. [Replay of a decision at one boundary](../DistributedAlgorithms/SetAgreementDecisions.lean#L108) · [Replay of the first decision through r](../DistributedAlgorithms/SetAgreementDecisions.lean#L114) · [States and events at all four boundaries](#set-agreement-decisions)

Choose an injection of k+1 palette indices into the input type V. For every nonempty palette face A, take a finite chain of cells, each with |A| named vertices. Each singleton chain has odd size. For |A| > 1, erase each vertex of each cell in turn. Modulo two this boundary must equal the sum of the chains on A with one index removed. A shared facet occurring twice cancels. Each cell also needs one execution with at most f stops over the entire run. Its vertices are distinct process identities with exactly the indicated histories at r. Every one of the n inputs must belong to labels[A], including the inputs of crashed or unheard processes. These data can be specified before choosing a protocol. [Face incidences modulo two](../DistributedAlgorithms/SetAgreementDecisions.lean#L150) · [Realize a cell in one admissible run](../DistributedAlgorithms/SetAgreementDecisions.lean#L310)

For a carried coloring, fix a ∈ A and count deletions leaving all colors of A except a. A fully colored cell contributes one. If a is absent and all other colors occur, exactly one color is duplicated and either copy can be deleted. All remaining cells contribute zero. Hence the count modulo two equals the number of full-color cells modulo two. On the boundary only the side omitting a can contribute, since every other side lacks a required color. Induction from the singleton chains gives an odd number of full-color cells on every face. [One, two or zero successful deletions](../DistributedAlgorithms/SetAgreementDecisions.lean#L169) · [Test the boundary on selected facets](../DistributedAlgorithms/SetAgreementDecisions.lean#L235) · [Odd full-color count on every face](../DistributedAlgorithms/SetAgreementDecisions.lean#L252) · [A cell with the entire palette](../DistributedAlgorithms/SetAgreementDecisions.lean#L299)

For example, split edge 01 of triangle 012 at vertex 3. Give processes 0, 1, 2, 3 the respective degree-zero labels 0, 1, 2, 1 on their vertices. In each cell run, assign any process outside that cell an input from its palette face. The cell {0,3,2} has all three colors. The cell {3,1,2} has three distinct processes and only two colors. For the target {1,2}, the first triangle contributes edge 32 once and the second contributes edges 32 and 12. The two copies of 32 cancel, leaving edge 12. Removing the second triangle leaves one copy of 32 in the boundary and none on the prescribed sides. Changing vertex 3’s label to 2 also fails the carrier test on side 01.

Now apply one cutoff at r to each cell’s execution. It keeps all inputs and all events through r, cancels stops at or after r and makes the cell’s live identities permanent together. If all permanent survivors decided by r, replay would give each vertex a first event, with the same value wherever that named history occurs. Transfer it back to the original execution. Validity there puts its value among that face’s inputs, and injectivity identifies its palette index. In the full-color top cell, k+1 distinct values would each have an actual event in the same execution. Agreement bounds their number by k. Thus some admissible execution has a permanent survivor with no event at any t ≤ r. [Make all live observers permanent together](../DistributedAlgorithms/SetAgreementDecisions.lean#L131) · [A permanent survivor with no event through r](../DistributedAlgorithms/SetAgreementDecisions.lean#L321)

For f ≥ k > 0 and n ≥ f+k+1, a carrier family at r = ⌊f/k⌋ gives the matching lower bound of ⌊f/k⌋+1 rounds. The f < k zero-round obstruction remains unconditional. The existing binary k = 1 theorem uses the StoppingRounds model and its own Solves hypothesis.

<a id="section-7-10"></a>

## 7.1.3 · Filling a cycle of views after one crash round

Fix the labeled state at the start of a round. A receiver that survives remembers its old state and the senders it heard. A vertex records both the receiver and this local view. Draw an edge when its two vertices occur together in some full outcome, and a triangle when three occur together. The same rule gives the higher-dimensional cells. A face can leave a survivor out of the drawing. The crash budget counts processes that actually stop during the transition. [Lynch, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum & Tuttle, §§4–5](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf) · [Full outcomes and inbox codes](../DistributedAlgorithms/CrashComplexCodes.lean#L137) · [Faces of a complete outcome](../DistributedAlgorithms/CrashComplexFillings.lean#L81)

Suppose m processes are present and at most ℓ can crash this round. A chain chooses a finite set of cells of the same size. Its boundary keeps the faces obtained an odd number of times by deleting one vertex. A cycle has zero boundary. For cells with one vertex this requires an even number of vertices, because deleting each vertex gives the empty face. If 1 ≤ s < m − ℓ, every cycle of s-vertex cells has a filling by (s+1)-vertex cells. Each filling cell has a whole reachable outcome as its witness. With four processes and zero failures, the full outcome is a tetrahedron. Three of its receivers form a legal triangular filling. At the other extreme, two processes with one possible failure can each have a view containing only itself. These two vertices are isolated, so their sum has empty boundary and no edge-chain filling. [Even vertex chains](../DistributedAlgorithms/CrashComplexChains.lean#L93) · [Filling a cycle of reachable faces](../DistributedAlgorithms/CrashComplexFillings.lean#L167)

Order full outcomes first by the number of survivors, largest first. For a fixed survivor count, put fewer missed receipts first. Consider how a later outcome overlaps an earlier one. If an unmatched survivor view is missing a receipt, give that receiver the full inbox. This changes one vertex and moves the outcome earlier. If every unmatched view is already full, a sender that survived in the earlier outcome can be restored whenever it appears in every retained inbox. This adds a vertex while preserving the shared observations. These two moves control the faces along which a simplex attaches. The filling proof uses them to move a cycle into earlier simplices while keeping track of its boundary. [Changing one receiver or restoring a sender](../DistributedAlgorithms/CrashComplexOrder.lean#L47) · [Covering a shared face](../DistributedAlgorithms/CrashComplexFillings.lean#L54)

The proof splits the cycle into cells already present and cells added with the new simplex. The two parts have the same boundary. Filling that boundary in the overlap gives a cycle in the earlier complex and another inside a single simplex. [Taking the boundary twice](../DistributedAlgorithms/CrashComplexChains.lean#L70) · [Coning a chain](../DistributedAlgorithms/CrashComplexChains.lean#L61) · [Extending a filling across a simplex](../DistributedAlgorithms/CrashComplexAttachment.lean#L41)

A cell with s vertices has degree s−1. With d ≥ 0 the integer degree range is d ≤ m−ℓ−2. Any nonempty predecessor also has a vertex in its fault-free outcome. [A vertex in the no-crash outcome](../DistributedAlgorithms/CrashComplexFillings.lean#L193) · [The integer degree bound](../DistributedAlgorithms/CrashComplexFillings.lean#L175)

[How does a third survivor fill a square of possible receipts?](#crash-complex-fillings) This supplies the filling inside the image of one predecessor. [The positive-round proof](#section-7-16) assembles the fillings across input faces and rounds.

<a id="section-7-11"></a>

## 7.1.3 · When crash-round images share a face

Two executions can agree on what receiver 0 saw and disagree on what receiver 1 saw. A face records only the selected receivers. To say that several predecessor states support a face means that each has some complete execution containing those records. Each predecessor can initially have its own witness. [Complete several witnesses together](../DistributedAlgorithms/CrashImageGluing.lean#L88) [Lynch, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum & Tuttle, §§4–5](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf)

Let I contain each process whose old value is present and identical in every predecessor. Let c be the largest number of entries a predecessor loses on passing to I. For a budget ℓ ≥ c, the common faces are exactly the faces supported from I with budget ℓ−c. To see the harder direction for a nonempty face, take a witnessing execution from a largest predecessor. Every selected receiver heard every survivor of that execution. Its recorded inbox fits all predecessors, so those survivors have the same old labels in I. Keep their identities and preserve all selected rows. The other survivors can receive the whole of I. This completes the observations with the required remaining budget. If c > ℓ, only the empty face is common. [Spend the cost of the labeled intersection](../DistributedAlgorithms/CrashImageGluing.lean#L99) · [When only the empty face survives](../DistributedAlgorithms/CrashImageGluing.lean#L112)

Now take a cycle whose cells may occur in different predecessor images. With two images, assign each cell to one side. The two parts have the same boundary because the original cycle was closed modulo two. Fill their common boundary inside the overlap and add that filling to each part. This makes two cycles that can be filled on their respective sides. When the two fillings are added, the overlap contribution occurs twice and cancels. For a cycle of vertices this step needs an actual vertex in the overlap to fill the empty-face boundary. [Fill the empty face with a vertex](../DistributedAlgorithms/CrashImageGluing.lean#L137) · [Fill on two sides of an overlap](../DistributedAlgorithms/CrashImageGluing.lean#L146)

For a finite nonempty family and 1 ≤ s, one sufficient condition is that every parent has more than ℓ+s entries and that every subfamily of at most s+1 parents and at least one parent has labeled codimension at most ℓ. Then every cycle of s-vertex faces in the union bounds a chain of (s+1)-vertex faces in the union. The proof checks j-way overlaps at cell size s+1−j. The last overlap, at size zero, supplies a vertex. [Cycle filling across successive rounds](#section-7-14) extends this construction. [The positive-round proof](#section-7-16) uses these fillings to choose compatible chains. [How many intersections must be checked?](../DistributedAlgorithms/CrashImageGluing.lean#L217) · [Count survivors after paying for different labels](../DistributedAlgorithms/CrashImageGluing.lean#L280) · [Fill cycles across actual crash-round images](../DistributedAlgorithms/CrashImageGluing.lean#L313)

[Can two different predecessor states fill one cycle together?](#crash-image-gluing)

<a id="section-7-12"></a>

## 7.1.3 · Which observations can survive several rounds?

A receiver remembers its previous state and the named histories in its latest inbox. After two rounds, seeing process 1 therefore also reveals what process 1 had seen in the first round. A face selects some of the final receivers. All the records in that face must occur together along one sequence of complete crash rounds from the chosen predecessor. [One sequence of whole rounds](../DistributedAlgorithms/IteratedCrashOverlap.lean#L27) · [Which records occurred together?](../DistributedAlgorithms/IteratedCrashOverlap.lean#L32) [Lynch, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum & Tuttle, §§4–5](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf)

Suppose each of finitely many predecessor states can produce the same final face. Keep just the initial entries whose process and label agree throughout the family, forming I. Let c be the largest number of entries any predecessor loses on passing to I. If the first round can spend c crashes, the shared faces are exactly those obtainable from I with c deducted from that first budget. The later rounds keep their original budgets. If the first budget is smaller than c, the only shared face is empty. [Pay the initial loss in the first round](../DistributedAlgorithms/IteratedCrashOverlap.lean#L143) · [When the first budget is too small](../DistributedAlgorithms/IteratedCrashOverlap.lean#L158)

For a nonempty final face, follow a receiver’s own history back to the first boundary. The resulting named row belongs to every first-round witness. Complete the common first-boundary rows using the surviving receivers of a witness from a largest initial predecessor. Bounding the size of this completion matters when the next round starts. Any added receiver can crash before sending, and its cost then fits the budget restored at that boundary. [Recover a receiver’s earlier row](../DistributedAlgorithms/IteratedCrashOverlap.lean#L68) · [Keep the survivors of a selected execution](../DistributedAlgorithms/CrashImageGluing.lean#L44) · [Bound the cost of completing the first round](../DistributedAlgorithms/IteratedCrashOverlap.lean#L100) · [Induct on the remaining rounds](../DistributedAlgorithms/IteratedCrashOverlap.lean#L122)

This also gives a way to change the initial predecessor of a shared observation. The replacement must contain I with its labels and have at most as many entries as a largest original predecessor. [Ordered replacements](#section-7-13) supply the neighbors used in [cycle filling across successive rounds](#section-7-14). [The positive-round proof](#section-7-16) realizes the final cells with timed executions. [Start from a larger predecessor](../DistributedAlgorithms/IteratedCrashOverlap.lean#L80) · [Enumerate the faces of whole paths](../DistributedAlgorithms/IteratedCrashOverlap.lean#L212) · [Change the predecessor of an observation](../DistributedAlgorithms/IteratedCrashOverlap.lean#L170)

[Can a later crash hide a disagreement already heard?](#iterated-crash-overlap)

<a id="section-7-13"></a>

## Attaching the outcomes of a crash round

After one synchronous crash round, the same receiver can survive in two different executions and still see different last messages. Treat its identity, previous state and full sender-indexed inbox as one row. To build up the set of possible executions in an order, we need to know where each new outcome meets the ones already included. The sorting key compares crash counts first, then the sum of surviving process indices, then the total number of omitted inbox entries. [How outcomes are ordered](../DistributedAlgorithms/OrderedCrashAttachments.lean#L18) [Lynch, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum & Tuttle, §5.2](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf#page=12)

Let A come before a distinct B, allowing a tie in the key. If a surviving receiver in B differs from A and missed a message, giving it the full inbox lowers the omissions count. Otherwise every unmatched surviving row of B heard the entire parent. When A has more survivors, one of its extra receivers can then be reinstated. When the two populations have the same size but different identities, a smaller-index A-only receiver can replace a larger-index B-only receiver. Each change gives a legal outcome C with a strictly smaller key and preserves the rows common to A and B. [Which rows must a repair preserve?](../DistributedAlgorithms/OrderedCrashAttachments.lean#L22) · [An earlier legal outcome for each ordered pair](../DistributedAlgorithms/OrderedCrashAttachments.lean#L189)

Why limit the population of C? Suppose A keeps 0 and 1, B keeps 0 and 2, and all their surviving receivers heard all three senders. In the next round, with one crash available, receiver 0 can hear only itself after either A or B. Adding both 1 and 2 to the next round's starting state would require two crashes for that observation. Replacing 2 by 1 preserves the size and the observation. In the last table row, both possible inboxes for the reinstated receiver give legal repairs. [Enumerate the possible repairs](../DistributedAlgorithms/OrderedCrashAttachments.lean#L35) · [Why the list includes every repair](../DistributedAlgorithms/OrderedCrashAttachments.lean#L45)

Choose C from the first-round outcomes alone. For any positive number of later rounds with specified crash budgets, every final face realizable from both A and B is realizable from C. Different realizations may have different directed last sends. This gives the overlap needed when adding one outcome to the previous ones. [Filling cycles over successive rounds](#section-7-14) uses these neighbors. [The positive-round proof](#section-7-16) uses their fillings on input faces. [One replacement for every later schedule](../DistributedAlgorithms/OrderedCrashAttachments.lean#L263)

[Which earlier outcome can reproduce the shared observation?](#ordered-crash-attachments)

<a id="section-7-14"></a>

## Filling cycles across successive crash rounds

Fix a starting assignment with m active processes and a nonempty list of round budgets. After those rounds, take all groups of local histories that can occur together. A chain adds such groups modulo two, so a face occurring twice cancels. A cycle has zero boundary. Filling it means finding a chain of the next size whose boundary is the given cycle. [A survivor supplies a vertex](../DistributedAlgorithms/IteratedCrashFillings.lean#L19) [Lynch, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum & Tuttle, §5.2](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf#page=12)

Add the first-round outcomes in the order already constructed. Suppose the new outcome meets t earlier neighbors. Each neighbor can remove at most one labeled row. A neighbor larger than the new outcome contains all its rows and can add only one. It accounts for one of the t neighbors while removing no row. Thus the maximum loss from a member of the family to their common rows is at most t. [The cost of intersecting neighbors](../DistributedAlgorithms/IteratedCrashFillings.lean#L37)

Deduct that loss from the next round’s budget and start the remaining rounds at the common rows. The resulting paths give exactly the shared observations. Induction supplies fillings in these intersections. Gluing them fills cycles on the growing union of outcomes, including intersections where only a supported vertex is needed. [Pay the loss in the next round](../DistributedAlgorithms/IteratedCrashFillings.lean#L103) · [Attach the next outcome](../DistributedAlgorithms/IteratedCrashFillings.lean#L151)

For cells with s vertices, every cycle fills when the sum of the budgets plus s is less than m and every budget after the first is at least s. At s = 1 this joins pairs of vertices by edge chains. The example shows why the position of the clean round matters. When it comes last, survivors exchange the whole first outcome, so different first outcomes can produce disjoint sets of final vertices. [The positive-round proof](#section-7-16) coordinates the choices on different input faces. [A fixed crash budget per round](../DistributedAlgorithms/IteratedCrashFillings.lean#L262) · [Fill a cycle after successive rounds](../DistributedAlgorithms/IteratedCrashFillings.lean#L225)

[What changes when the failure-free round comes last?](#iterated-crash-fillings)

<a id="section-7-15"></a>

## How input choices change the observation complex

In the k-set agreement problem, validity ties a decision to an input. Fix a nonempty finite set A of allowed values. For each assignment of all n inputs from A, run the synchronous crash rounds and collect the groups of named local histories that can occur together. The union of those faces is the input carrier of A. Enlarging A keeps every execution already present, even when some processes crash before anyone hears their inputs. [Observations from one input assignment](../DistributedAlgorithms/InputCarrierFillings.lean#L21) · [Enlarging the input set](../DistributedAlgorithms/InputCarrierFillings.lean#L26) [Lynch, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum & Tuttle, §§5–6](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf#page=14)

To vary the allowed inputs one process at a time, split the choices for a process p into two disjoint nonempty sets. A face common to both sides has a witness on each side. Their initial assignments differ at p and may differ elsewhere. Reduce to the entries where the two witnesses agree, paying for all the missing senders from the first-round crash budget. Restore the other entries of one witness and leave just p absent. This uses one fewer crash than restoring that whole assignment. [Hiding one differing input](../DistributedAlgorithms/InputCarrierFillings.lean#L100)

The shared faces thus come from the smaller problem with p absent and one fewer crash available in the first round. Conversely, insert p with a value from either side and crash it before its first send. The surviving receivers see the same histories. The overlap supplies fillings one dimension lower, which lets the two sides be joined. [The common faces after a split](../DistributedAlgorithms/InputCarrierFillings.lean#L176) · [Filling with individual input choices](../DistributedAlgorithms/InputCarrierFillings.lean#L236)

Let s count vertices of a face. If every round allows at least s new crashes and the sum of the budgets plus s is strictly less than n, every mod-2 cycle of s-vertex faces bounds a chain of (s+1)-vertex faces in this carrier. At s=0 this guarantees a vertex. For r positive rounds of budget k, the conditions become s ≤ k and r·k+s < n. [The positive-round proof](#section-7-16) uses these fillings and realizes each cell in one timed execution. [Cycle filling on an input face](../DistributedAlgorithms/InputCarrierFillings.lean#L287) · [A constant budget for positive depth](../DistributedAlgorithms/InputCarrierFillings.lean#L307) · [The population bound at ⌊f/k⌋ rounds](../DistributedAlgorithms/InputCarrierFillings.lean#L320)

[How can one possible crash connect eight different input assignments?](#input-carrier-fillings)

<a id="section-7-16"></a>

## The round lower bound for k-set agreement

Let k be positive. Suppose n ≥ f+k+1 and the input domain has at least k+1 values. In a complete synchronous network, take any deterministic protocol whose decisions come from the inputs and which records at most k distinct decisions in any execution with at most f crashes. Some such execution has a permanent survivor that makes no decision through boundary ⌊f/k⌋. FloodMin decides by the following boundary for ordered inputs, so its worst-case round bound is tight. [A permanent survivor still waiting](../DistributedAlgorithms/SetAgreementLowerBound.lean#L52) [Lynch, §7.1.3](https://www.educate.elsevier.com/book/details/9781558603486) · [Herlihy, Rajsbaum & Tuttle, §§5–6](https://www.markrtuttle.com/data/papers/hrt01-disc.pdf#page=14)

Choose k+1 input labels. For each nonempty subset A of them, build a chain from observations reached with all inputs in A. Each cell has |A| vertices. A singleton has odd augmentation. On a larger face the required boundary is the sum of the chains already chosen on its facets. Every face obtained by deleting two labels occurs twice, so its two coefficients cancel modulo two. The filling theorem supplies the next chain inside A. [Why the prescribed boundary is a cycle](../DistributedAlgorithms/SetAgreementPaletteChains.lean#L28) · [Choose compatible chains on all input faces](../DistributedAlgorithms/SetAgreementPaletteChains.lean#L153) · [Recover the two multiplicity corrections](../DistributedAlgorithms/SetAgreementPaletteChains.lean#L105)

To use decision validity, every cell needs one execution that realizes all of its vertices. Give each lost name its first crash round and keep the final survivors live thereafter. The final-round deliveries reproduce the directed inbox entries in the crash path. The number of stopped names is at most the sum of the per-round budgets. With ⌊f/k⌋ rounds of budget k this total is at most f. [Assign absolute stop times](../DistributedAlgorithms/SetAgreementPathReplay.lean#L22) · [Preserve every earlier history](../DistributedAlgorithms/SetAgreementPathReplay.lean#L40) · [One execution for the whole endpoint](../DistributedAlgorithms/SetAgreementPathReplay.lean#L205)

Suppose every permanent survivor had decided by that boundary. A local full-information history determines its decision. The carried-chain parity theorem gives a cell with all k+1 decision labels. One admissible execution realizes those labels together, contrary to k-agreement. When f<k, the separate boundary-zero argument already forces a survivor to wait for a send. [Realize each cell on its input face](../DistributedAlgorithms/SetAgreementLowerBound.lean#L23)

[How can a survivor learn about a packet that missed it?](#set-agreement-lower-bound)

<a id="section-7-17"></a>

## 7.2 · Approximate agreement by parallel consensus

A faulty sender can tell one neighbor −90 and another 90. Taking a middle value immediately can leave their decisions apart. ByzApproxAgreement first broadcasts every input. Each process keeps one slot per named origin and uses its own input for its local slot. An omitted or malformed report receives the fixed default. [First-round observation](../DistributedAlgorithms/ByzApproxAgreement.lean#L26)

For each origin, the processes feed their first-round observations into a separate unsigned Byzantine agreement instance. These instances share the same static fault set and run in parallel on the complete synchronous network. With n > 3f and at most f faults, agreement gives every honest receiver the same vector. Unanimity pins the entry for each honest origin to its actual input. [One consensus instance per origin](../DistributedAlgorithms/ByzApproxAgreement.lean#L35) · [A common vector](../DistributedAlgorithms/ByzApproxAgreement.lean#L48) · [An honest origin keeps its input](../DistributedAlgorithms/ByzApproxAgreement.lean#L56)

Lynch selects the ⌊n/2⌋-th largest entry, counting from one and retaining repeated values. Five entries therefore give the second largest. For a single process the formal rule takes its sole entry. At most f entries can lie beyond either end of the honest input interval, and the chosen rank stays inside that interval. A faulty origin can supply the selected value inside the interval. [How far the rank is from either end](../DistributedAlgorithms/ByzApproxAgreement.lean#L67) · [Multiplicity survives sorting](../DistributedAlgorithms/ByzApproxAgreement.lean#L79) · [Honest inputs on both sides](../DistributedAlgorithms/ByzApproxAgreement.lean#L157)

The initial broadcast takes one round and the parallel EIG instances take f+1 more. At boundary f+2 every honest process decides the same real number, so the distance between any two honest decisions is zero for every positive tolerance. The [iterative protocol and local stopping](#section-7-18) use successive averages. [Decision boundary](../DistributedAlgorithms/ByzApproxAgreement.lean#L182) · [Theorem 7.15 for real inputs](../DistributedAlgorithms/ByzApproxAgreement.lean#L189)

[Lynch, §7.2](https://www.educate.elsevier.com/book/details/9781558603486) · [Dolev, Lynch, Pinter, Stark & Weihl, §3](https://groups.csail.mit.edu/tds/papers/Lynch/jacm86.pdf#page=6)

[How do four observers turn conflicting reports into one value?](#byz-approx-agreement)

<a id="section-7-18"></a>

## 7.2 · Iteration with local stopping

Each active process broadcasts its estimate on the complete synchronous network. A receiver fills one slot per sender, including its own copy and a default for a missing report. Let f > 0 and n > 3f. Discard the f smallest and f largest reports. Every remaining report lies inside the previous honest range, even when faulty senders equivocate. [Execution parameters](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L32) · [Honest interval at a trimmed rank](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L59) · [Lemma 7.16 · Previous honest interval](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L44) · [The nonterminating protocol](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L26) · [Range preservation at arbitrary rounds](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L38)

Starting at the smallest retained report, select every f-th position and average the c selected reports, counting repeats. Here c = 1 + ⌊(n − 2f − 1)/f⌋ ≥ 2. In the nonterminating algorithm this update is repeated at every round. Two honest receivers have the same contribution from every honest sender, so changing the faulty slots moves a rank by at most f places. Each receiver’s selected rank lies below the other’s next selected rank. Summing these inequalities bounds the distance of the means by the previous honest diameter divided by c. [Rank displacement](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L70) · [Interleaving selected ranks](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L108) · [Difference of updated estimates](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L154) · [Lemma 7.17 · One synchronous round](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L67) · [The diameter after t updates](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L81) · [Contraction over any number of rounds](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L65)

An observer measures the full width of its first-round slots before trimming. This width bounds the original honest diameter. With ε > 0, it chooses a finite round in which the iterated diameter estimate fits within ε. The first honest observer to decide has therefore already reached a sufficiently narrow honest interval. With f = 0 all receivers see the same inputs and can decide their common mean in round one. [What the first inbox reveals](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L90) · [Local deadline inequality](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L118) · [When the decision can be read](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L231) · [First decision interval](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L105) · [Common mean with no faults](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L90)

A deciding observer sends its current estimate with a halt tag in the following round. Each recipient keeps using that sender’s stored value when later messages cease. After the tag round the sender’s local state freezes. The trace still records wire traffic addressed to that name. All later honest estimates and decisions stay in the first decision interval. Its width bounds the distance between decisions made in different rounds. A large faulty first-round report can extend a local deadline arbitrarily while the honest input width stays fixed. [Honest senders after halting](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L189) · [Theorem 7.20 · Approximate agreement](../DistributedAlgorithms/ConvergeApproxAgreement.lean#L69) · [Unbounded last deadline](../DistributedAlgorithms/ConvergeApproxAgreement.lean#L43) · [Local receiver transition](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L249) · [Frozen local state after the tag](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L264)

[Lynch, §7.2](https://groups.csail.mit.edu/tds/distalgs.html)

[Dolev, Lynch, Pinter, Stark & Weihl, §3](https://groups.csail.mit.edu/tds/papers/Lynch/jacm86.pdf#page=6)

[When can an honest observer stop averaging?](#converge-approx-agreement)

<a id="section-7-19"></a>

## §7.4 · Sources and results

Lynch credits Soma Chaudhuri with the set-agreement problem. FloodMin and the synchronous round lower bound draw on work by Chaudhuri, Herlihy, Lynch and Tuttle. The lower bound here uses carried chains and a Sperner parity argument. The iterative approximate agreement protocol draws on Dolev, Lynch, Pinter, Stark and Weihl. Lynch also points to work by Fekete and by Attiya, Lynch and Shavit. The commit protocols follow Bernstein, Hadzilacos and Goodman. The message lower bound is due to Dwork and Skeen. See Lynch §7.4, p. 192 for the original references, including Spanier and Sperner for the topological background.

[Lynch, §7.4](https://www.educate.elsevier.com/book/details/9781558603486) · [Dolev, Lynch, Pinter, Stark & Weihl](https://groups.csail.mit.edu/tds/papers/Lynch/jacm86.pdf)

<a id="section-7-20"></a>

## §7.5 · Exercise evidence

Each row states the scope of the existing evidence for the printed exercise.

| Exercise | Topic | Status | Evidence |
| --- | --- | --- | --- |
| 7.1 | Shortening FloodMin by one round | Deferred | The extremal decision count for the shortened run is deferred. |
| 7.2 | Length of the textbook sequence | Deferred | The proof via carried chains gives a lower bound. The length of the printed construction remains open. [round_lower_bound](../DistributedAlgorithms/SetAgreementLowerBound.lean#L52) |
| 7.3 | Merging token-labelled runs | Deferred | The alternate token construction remains deferred. |
| 7.4 | Tokens in neighboring runs | Deferred | Lemma 7.4 in the printed token construction is deferred. |
| 7.5 | Failure budget across token runs | Deferred | The printed token count for Lemma 7.5 remains deferred. |
| 7.6 | A joint run for process labels | Partial | The lower bound realizes a joint run for the views of each carried cell. The token-specific Lemma 7.6 construction is deferred. [round_lower_bound](../DistributedAlgorithms/SetAgreementLowerBound.lean#L52) |
| 7.7 | Order of token assignments | Deferred | The token-order statement of Lemma 7.7 is deferred. |
| 7.8 | A labeled five-process example | Deferred | The explicit textbook subdivision, labels and coloring are deferred. |
| 7.9 | Delayed final decision | Partial | The unbounded-delay family supplies the main-text complexity witness with faults. The universal parameter variant is deferred, with the fault-free case treated separately. [lastDeadline_unbounded_fixed_honest_width](../DistributedAlgorithms/ConvergeApproxAgreement.lean#L43) |
| 7.10 | Adaptive termination bound | Research · open | Designing another protocol with the requested bound remains a research exercise. |
| 7.11 | Alternative update functions | Deferred | The alternatives to the selected mean are deferred. |
| 7.12 | Approximation on general graphs | Deferred | The general-graph necessity and sufficiency claim is deferred. |
| 7.13 | Approximation under stopping failures | Deferred | The crash-specific construction and optimization questions are deferred. |
| 7.14 | Fixed-round approximation | Partial | Iteration gives the main-text diameter estimate. The optimization and a matching lower-bound analysis are deferred. [iterated_diameter](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L65) |
| 7.15 | Three-phase protocol and recovery | Theorem / construction | The executable protocol includes the termination phase with rotating coordinators. [theorem_7_24](../DistributedAlgorithms/ThreePhaseCommit.lean#L547) |
| 7.16 | Three-phase invariant at every round | Theorem / construction | The invariant covers all reachable boundaries, including recovery and retained decisions. [reachable_fits](../DistributedAlgorithms/ThreePhaseCommit.lean#L374) |
| 7.17 | Failure-free fast path | Deferred | The optimized protocol and its linear message bound are deferred. |
| 7.18 | Strong commit using stopping agreement | Deferred | The alternative construction and its round optimization are deferred. |
| 7.19 | Simultaneously optimizing commit | Research · open | The joint worst-case and failure-free design objective remains a research exercise. |
| 7.20 | Changing a vote outside a causal cone | Partial | The alternate stopped execution preserves outside histories and establishes Lemma 7.26. The vote change in isolation can change sends. [outside_history](../DistributedAlgorithms/CommitLowerBounds.lean#L181) |
| 7.21 | Optimizing nonblocking commit traffic | Deferred | The existing all-yes message lower bound covers a different claim. A matching protocol for this optimization is deferred. [theorem_7_25](../DistributedAlgorithms/CommitLowerBounds.lean#L246) |

Exercises 7.10 and 7.19 are marked as research questions in the printed chapter.

<a id="section-7-21"></a>

## Chapter 7 · Section-to-proof map

The links trace each main-text argument to the checked declarations and its assumptions.

| Section | Claim | Evidence |
| --- | --- | --- |
| §7.1.1–7.1.2 | FloodMin and the upper bound | [validity](../DistributedAlgorithms/FloodMin.lean#L200) · [k_agreement](../DistributedAlgorithms/FloodMin.lean#L216) · [termination](../DistributedAlgorithms/FloodMin.lean#L192) · [messages_bound](../DistributedAlgorithms/FloodMin.lean#L261) · [payloadBits_bound](../DistributedAlgorithms/FloodMin.lean#L281) |
| §7.1.3 | The matching lower bound | [sperner_cell](../DistributedAlgorithms/SetAgreementDecisions.lean#L299) · [carrier_chains](../DistributedAlgorithms/SetAgreementLowerBound.lean#L23) · [round_lower_bound](../DistributedAlgorithms/SetAgreementLowerBound.lean#L52) |
| §7.2 | Parallel consensus | [solves_approximate_agreement](../DistributedAlgorithms/ByzApproxAgreement.lean#L189) |
| §7.2 | Iteration, halting and decision time | [boundary_mem_previous](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L44) · [diameter_succ_le](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L67) · [iterated_diameter](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L65) · [diameter_at_firstDeadline](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L105) · [solves_approximate_agreement](../DistributedAlgorithms/ConvergeApproxAgreement.lean#L69) · [lastDeadline_unbounded_fixed_honest_width](../DistributedAlgorithms/ConvergeApproxAgreement.lean#L43) |
| §7.3.1–7.3.2 | Voting and two-phase commit | [theorem_7_21](../DistributedAlgorithms/TwoPhaseCommit.lean#L232) · [paired_witness](../DistributedAlgorithms/TwoPhaseCommit.lean#L393) · [messages_bound](../DistributedAlgorithms/TwoPhaseCommit.lean#L314) |
| §7.3.3 | Three-phase commit and recovery | [reachable_fits](../DistributedAlgorithms/ThreePhaseCommit.lean#L374) · [strong_termination](../DistributedAlgorithms/ThreePhaseCommit.lean#L515) · [theorem_7_24](../DistributedAlgorithms/ThreePhaseCommit.lean#L547) · [messages_bound](../DistributedAlgorithms/ThreePhaseCommit.lean#L632) |
| §7.3.4 | Round and message lower bounds | [strong_round_lower_bound](../DistributedAlgorithms/CommitLowerBounds.lean#L49) · [lemma_7_26](../DistributedAlgorithms/CommitLowerBounds.lean#L200) · [theorem_7_25](../DistributedAlgorithms/CommitLowerBounds.lean#L246) |
| §7.4 | §7.4 · Sources and results | [§7.4 · Sources and results](#section-7-19) |
| §7.5 | §7.5 · Exercise evidence | [§7.5 · Exercise evidence](#section-7-20) |

Set agreement and commit use stopping failures. Approximate agreement uses a static Byzantine fault set.

<a id="two-phase-commit"></a>

## §§7.3.1–7.3.2 · Theorem 7.21 · What can a yes voter learn when the last notification is missing?

Follow the record from the first tally to the notification wires. A peer can commit only by receiving the coordinator’s decision. A peer that aborts on its own already knows an input that rules out commit. Compare that safety argument with the final pair of executions, in which the same surviving peer waits forever.

| Boundary | Records at 0, 1, 2, 3 | Packets offered and emitted next | Sends so far |
| --- | --- | --- | --- |
| 0 | –, –, –, – | 0→2, 1→2, 3→2 | 0 |
| 1 | –, –, C, – | 2→0, 2→3 | 3 |
| 2 | C, –, C, – | ∅ | 5 |
| 3 | C, –, C, – | ∅ | 5 |

Every voter says yes and 2 coordinates. Process 3 sends its vote as it stops in round one. In round two, process 2 stops after sending to 0 and 3. The latter is already frozen and 1 receives nothing. Process 0 stops in the first silent round with its commit intact. C means commit and a dash means undecided.

#### program

Initialize an empty record. On each update keep the vote and give any earlier decision priority over the new observation.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L46)

```lean
def program : Program n Local Bool where
  init _ vote := ⟨vote, none⟩
  send := offer c
  next t q own inbox := {own with decision := own.decision.or (newDecision c t q own inbox)}
  decide _ _ own := own.decision
```

#### packet

The stopping engine applies its sender mask to the local offer. A stopped recipient may still have an occupied incoming wire.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L57)

```lean
/-- Physical packet from boundary t, even if the receiver cannot update. -/
def packet : Nat → Fin n → Fin n → Option Bool := StoppingRounds.arrival (program c) e
```

#### run

Project the local state from the Chapter 6 stopping execution with the chosen coordinator.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L54)

```lean
/-- Local state at a boundary, including at stopped processes. -/
def run (t : Nat) (q : Fin n) : Local := (StoppingRounds.run (program c) e t q).state
```

#### peer_one

Exactly the peers that take the first update and voted no record abort. The other peers have empty records.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L121)

```lean
theorem peer_one (q : Fin n) (ne : q ≠ c) :
    (run c e 1 q).decision =
      (if live e.stop 1 q ∧ e.input q = false then some false else none) := by
  rw [run_succ]
  cases alive : live e.stop 1 q <;> cases vote : e.input q <;>
    simp [run_zero, newDecision, ne, vote]
```

#### coordinator_one

A coordinator that takes the first update records the tally. A coordinator that stops during the first round remains undecided.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L116)

```lean
theorem coordinator_one :
    (run c e 1 c).decision = (if live e.stop 1 c then some (result c e) else none) := by
  rw [run_succ]
  split <;> simp [run_zero, newDecision, result]
```

#### result_yes_iff

The coordinator must itself vote yes and receive a yes packet from every distinct voter.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L128)

```lean
theorem result_yes_iff : result c e = true ↔
    e.input c = true ∧ ∀ p, p ≠ c → packet c e 0 p c = some true := by
  simp only [result, tally, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨by simpa using h c, fun p ne => by simpa [ne] using h p⟩
  · rintro ⟨own, peers⟩ p
    by_cases eq : p = c
    · simp [eq, own]
    · simp [eq, peers p eq]
```

#### record_agrees

At boundary two a record either survives from round one or comes from a coordinator notification. Later boundaries preserve it.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L172)

```lean
theorem record_agrees (t : Nat) (q : Fin n) {b : Bool} (h : (run c e t q).decision = some b) :
    b = result c e := by
  match t with
  | 0 => simp [run_zero] at h
  | 1 => exact first_agrees c e q h
  | k+2 =>
    rw [run_after_two, run_succ] at h
    split at h
    · cases old : (run c e 1 q).decision with
      | some a =>
        have eq : a = b := by simpa [old] using h
        exact eq ▸ first_agrees c e q old
      | none =>
        simp only [old, Option.none_or, newDecision] at h
        split at h
        · contradiction
        · rw [packet_one] at h
          split at h
          · exact first_agrees c e c h
          · contradiction
    · exact first_agrees c e q h
```

#### uniform_agreement

Compare any two records to the same round-one tally. The processes and the two observation times can be chosen independently.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L194)

```lean
/-- Uniform agreement compares records across arbitrary times, including frozen records. -/
theorem uniform_agreement {t s : Nat} {p q : Fin n} {a b : Bool}
    (hp : (run c e t p).decision = some a) (hq : (run c e s q).decision = some b) : a = b :=
  (record_agrees c e t p hp).trans (record_agrees c e s q hq).symm
```

#### decision_persistent

Once a record contains a decision, every later boundary contains the same bit, for any crash schedule.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L79)

```lean
theorem decision_persistent {k l : Nat} (q : Fin n) {b : Bool}
    (h : (run c e k q).decision = some b) (le : k ≤ l) : (run c e l q).decision = some b := by
  induction le with
  | refl => exact h
  | step _ ih => rw [run_succ]; split <;> simp [ih]
```

#### commit_only_if_unanimous

A committed record forces every original vote to be yes, including the input of a participant that has since stopped.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L199)

```lean
theorem commit_only_if_unanimous {t : Nat} {q : Fin n} (h : (run c e t q).decision = some true) :
    ∀ p, e.input p = true := result_requires_yes c e (record_agrees c e t q h).symm
```

#### failure_free_decision

At boundary two every process has committed if all inputs were yes and has aborted if any input was no.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L212)

```lean
/-- Every vote assignment yields a decision at every process by boundary two
when all processes survive. The recorded bit is the conjunction of the votes. -/
theorem failure_free_decision (clean : ∀ p, e.stop p = none) (q : Fin n) :
    (run c e 2 q).decision = some (decide (∀ p, e.input p = true)) := by
  have reliable (t : Nat) (p v : Fin n) (ne : p ≠ v) :=
    StoppingConsensus.never_crashing_sends e.stop e.fragment t p v (clean p) ne
  rw [← result_of_delivery c e (reliable 0 · c ·)]
  have coordinator : (run c e 1 c).decision = some (result c e) := by
    simp [coordinator_one, live, clean]
  by_cases eq : q = c
  · subst q
    exact decision_persistent c e c coordinator (by decide)
  · cases old : (run c e 1 q).decision with
    | some b =>
      rw [← first_agrees c e q old]
      exact decision_persistent c e q old (by decide)
    | none =>
      rw [run_succ]
      simp [live, clean, old, newDecision, eq, packet_one, reliable 1 c q (Ne.symm eq), coordinator]
```

#### theorem_7_21

Combine cross-time uniform agreement, commit validity, and failure-free termination with the exact decision value.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L232)

```lean
/-- Theorem 7.21 combines uniform agreement, commit validity, and the exact
outcome in every failure-free execution of the stopping-round program. -/
theorem theorem_7_21 :
    (∀ t s p q a b, (run c e t p).decision = some a → (run c e s q).decision = some b → a = b) ∧
    (∀ t q, (run c e t q).decision = some true → ∀ p, e.input p = true) ∧
    ((∀ p, e.stop p = none) → ∀ q, (run c e 2 q).decision = some (decide (∀ p, e.input p = true))) :=
  ⟨fun _ _ _ _ _ _ => uniform_agreement c e, fun _ _ => commit_only_if_unanimous c e,
    failure_free_decision c e⟩
```

#### roundMessages

Sum the presence bits of the actual packets over the full directed matrix at one transition index.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L241)

```lean
/-- Count all n-by-n directed slots, including sends to a stopped receiver.
An offered but suppressed packet contributes zero. -/
def roundMessages (t : Nat) : Nat :=
  ((List.finRange n).map fun u =>
    ((List.finRange n).map fun v => (packet c e t u v).isSome.toNat).sum).sum
```

#### roundMessages_zero

Reduce the full matrix to its coordinator column and count each actual vote packet once.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L270)

```lean
theorem roundMessages_zero :
    roundMessages c e 0 = (List.finRange n).countP (fun p => (packet c e 0 p c).isSome) := by
  unfold roundMessages
  have row (p : Fin n) := sum_single_port c (fun q => (packet c e 0 p q).isSome.toNat)
    (fun q ne => by simp [packet_zero, ne])
  simp only [row]
  apply sum_occupied
```

#### roundMessages_one

Only the coordinator row contributes. Each occupied recipient slot counts once, including slots directed to stopped peers.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L278)

```lean
theorem roundMessages_one :
    roundMessages c e 1 = (List.finRange n).countP (fun q => (packet c e 1 c q).isSome) := by
  unfold roundMessages
  rw [sum_single_port c]
  · apply sum_occupied
  · intro p ne
    simp [packet_one, ne, List.map_const', List.sum_replicate_nat]
```

#### roundMessages_silent

Every port is empty from index two onward, so the per-round message count is zero.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L286)

```lean
theorem roundMessages_silent {t : Nat} (ht : 2 ≤ t) : roundMessages c e t = 0 := by
  simp [roundMessages, packet_silent c e ht, List.map_const', List.sum_replicate_nat]
```

#### messages_bound

The two active rounds each have room for at most n−1 actual packets. Their combined bound holds at every boundary.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L314)

```lean
theorem messages_bound (t : Nat) : messages c e t ≤ 2*(n-1) := by
  have first := roundMessages_bound c e 0
  have second := roundMessages_bound c e 1
  match t with
  | 0 => simp [messages]
  | 1 => simp only [messages, Nat.zero_add]; omega
  | k+2 => rw [messages_after_two]; simp only [messages, Nat.zero_add]; omega
```

#### failure_free_messages

By boundary two each peer has sent one vote and been sent one notification. The total is exactly 2(n−1) for every vote assignment.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L322)

```lean
theorem failure_free_messages (clean : ∀ p, e.stop p = none) : messages c e 2 = 2*(n-1) := by
  have recorded : (run c e 1 c).decision = some (result c e) := by
    simp [coordinator_one, live, clean]
  have first (p : Fin n) : (packet c e 0 p c).isSome = (p != c) := by
    by_cases eq : p = c <;> simp [packet_zero, emitted, clean, eq]
  have second (p : Fin n) : (packet c e 1 c p).isSome = (p != c) := by
    by_cases eq : p = c <;> simp [packet_one, emitted, clean, eq, Ne.symm, recorded]
  simp only [messages, Nat.zero_add, roundMessages_zero, roundMessages_one, first, second, count_peers]
  omega
```

#### hiddenVoteRun

Vary just the coordinator's input. Its stop is fixed at index one with an empty fragment, and its peers all vote yes and remain live.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L339)

```lean
/-- All peers remain live and vote yes. The coordinator votes b, then stops on
the notification transition without releasing any fragment. -/
def hiddenVoteRun (b : Bool) : Execution n where
  input p := if p = c then b else true
  stop p := if p = c then some 1 else none
  fragment _ _ _ := false
```

#### hidden_coordinator

The peers deliver all their votes before the stop, so from boundary one onward the coordinator retains the bit selected by its own vote.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L346)

```lean
theorem hidden_coordinator (b : Bool) (k : Nat) :
    (run c (hiddenVoteRun c b) (k+1) c).decision = some b := by
  apply decision_persistent c _ c (k := 1) _ (by omega)
  have delivery (p : Fin n) (ne : p ≠ c) :
      emitted (hiddenVoteRun c b).stop (hiddenVoteRun c b).fragment 0 p c = true := by
    simp [hiddenVoteRun, emitted, ne]
  rw [coordinator_one, result_of_delivery c _ delivery]
  cases b <;> simp [hiddenVoteRun, live]
```

#### blocking_peer

Any voter distinct from this coordinator stays live, keeps its yes input, and has an empty decision record at every boundary.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L366)

```lean
/-- An indefinitely live yes voter stays undecided at every boundary. -/
theorem blocking_peer (b : Bool) (q : Fin n) (ne : q ≠ c) (t : Nat) :
    (hiddenVoteRun c b).stop q = none ∧ (hiddenVoteRun c b).input q = true ∧
    (run c (hiddenVoteRun c b) t q).decision = none := by
  refine ⟨by simp [hiddenVoteRun, ne], by simp [hiddenVoteRun, ne], ?_⟩
  have first : (run c (hiddenVoteRun c b) 1 q).decision = none := by
    simp [peer_one c _ q ne, hiddenVoteRun, ne]
  match t with
  | 0 => rfl
  | 1 => exact first
  | k+2 =>
    rw [run_after_two, run_succ]
    split <;> simp [first, newDecision, ne, hidden_peer_packet c b q ne]
```

#### history

Collect t inboxes and t+1 records. A process that skips an update receives no packets into its local history on that transition.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L385)

```lean
/-- At boundary t there have been t receive steps and t+1 local records.
A frozen receiver takes no packets into its local history. -/
def history (t : Nat) (q : Fin n) : History n where
  input := e.input q
  inboxes := (List.range t).map fun k p =>
    if live e.stop (k+1) q then packet c e k p q else none
  records := (List.range (t+1)).map fun k => (run c e k q).decision
```

#### paired_witness

Compare both executions at any boundary. Every surviving observer sees the same history even though the two coordinators have retained opposite decisions since boundary one.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L393)

```lean
/-- Across the two choices of hidden vote, the peer's entire local history
agrees at every boundary. From boundary one the coordinator records opposite bits. -/
theorem paired_witness (q : Fin n) (ne : q ≠ c) (t : Nat) :
    history c (hiddenVoteRun c false) t q = history c (hiddenVoteRun c true) t q ∧
    (run c (hiddenVoteRun c false) (t+1) c).decision = some false ∧
    (run c (hiddenVoteRun c true) (t+1) c).decision = some true := by
  refine ⟨?_, hidden_coordinator c false t, hidden_coordinator c true t⟩
  have same (b : Bool) : history c (hiddenVoteRun c b) t q =
      ⟨true, (List.range t).map fun _ _ => none, (List.range (t+1)).map fun _ => none⟩ := by
    have peer := blocking_peer c b q ne
    simp [history, (peer 0).2.1, hidden_peer_packet c b q ne, fun k => (peer k).2.2]
  exact (same false).trans (same true).symm
```

<a id="three-phase-commit"></a>

## §7.3.3 · Lemmas 7.22–7.23 and Theorem 7.24 · How can a third coordinator finish after two partial ready broadcasts?

Participant 0 tallies four yes votes, sends ready only to 2 and stops before committing. Participant 1 polls 2 and 3, learns that 2 is ready, then sends ready only to 2 and also stops. Participant 2 includes its own ready record when 3 reports uncertain. It completes the middle broadcast, commits and delivers commit to 3 in the last round. Participant 3 still conducts the final triple. Its poll receives 2’s commit report.

| Boundary t | States at 0, 1, 2, 3 | Physical packets at wire index t | Sends before t |
| --- | --- | --- | --- |
| 0 | U U U U | 1→0 Y, 2→0 Y, 3→0 Y | 0 |
| 1 | R U U U | 0→2 !R | 3 |
| 2 | R U R U | ∅ | 4 |
| 3 | R U R U | 2→1 ?R, 3→1 ?U | 4 |
| 4 | R R R U | 1→2 !R | 6 |
| 5 | R R R U | ∅ | 7 |
| 6 | R R R U | 3→2 ?U | 7 |
| 7 | R R R U | 2→0 !R, 2→1 !R, 2→3 !R | 8 |
| 8 | R R C R | 2→0 !C, 2→1 !C, 2→3 !C | 11 |
| 9 | R R C C | 2→3 ?C | 14 |
| 10 | R R C C | 3→0 !C, 3→1 !C, 3→2 !C | 15 |
| 11 | R R C C | 3→0 !C, 3→1 !C, 3→2 !C | 18 |
| 12 | R R C C | ∅ | 21 |
| 13 | R R C C | ∅ | 21 |

Four participants vote yes. Crash codes [2,5,0,0] count rounds from one, with zero for a permanent survivor. Fragment mask 68 sets bits 2 and 6, the ports 0→2 and 1→2 in sender-major order. U means uncertain, R ready, A decided abort and C decided commit. Y is a yes vote, ? marks a status report, ! an announcement and ∅ an empty round. Each row shows the states before the listed sends. The running total counts all earlier physical packets, including sends to frozen participants 0 and 1.

#### phase

The quotient of the wire index by three selects the coordinator. The remainder selects its action.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L49)

```lean
def phase (n t : Nat) : Phase n :=
  if h : t / 3 < n then
    let c : Fin n := ⟨t / 3, h⟩
    if t % 3 = 0 then (if t = 0 then .votes c else .reports c)
    else .broadcast c (t % 3 == 2)
  else .halt
```

#### program

The program stores one immutable vote and a status. Its send and update functions use the local state, round and identified ports.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L102)

```lean
def program (n : Nat) : Program n (Bool × Status) Message where
  init _ yes := (yes, uncertain)
  send t u v own := offer (phase n t) u v own.1 own.2
  next t q own box := (own.1, update (phase n t) q own.1 own.2 box)
  decide _ _ own := decision own.2
```

#### state

Read a participant's entry in the vector at the requested boundary.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L126)

```lean
def state (t : Nat) := (snapshot e t).get
```

#### packet

Read the physical packet for sender u and receiver v at the next transition.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L128)

```lean
def packet (t : Nat) := wire e t (phase n t) (state e t)
```

#### run_state

Induction proves that the round interpreter stores the original vote and exactly the status in the materialized vector.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L137)

```lean
theorem run_state (t : Nat) (q : Fin n) :
    (StoppingRounds.run (program n) e t q).state = (e.input q, state e t q) := by
  induction t generalizing q with
  | zero => simp [StoppingRounds.run, program]
  | succ t ih =>
    rw [state_succ]
    cases hl : live e.stop (t+1) q <;>
      simp [StoppingRounds.run, StoppingRounds.advance, StoppingRounds.slot,
        step, wire, hl, ih] <;> rfl
```

#### arrival_eq_packet

Every entry of the observed packet matrix equals the corresponding arrival in the Chapter 6 execution.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L147)

```lean
theorem arrival_eq_packet (t : Nat) (u v : Fin n) :
    StoppingRounds.arrival (program n) e t u v = packet e t u v := by
  simp only [StoppingRounds.arrival, StoppingRounds.slot, run_state, packet, wire]
  rfl
```

#### recover

A reported decision takes precedence. Otherwise any ready report gives ready, and only uncertain reports give abort.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L80)

```lean
def recover (own : Status) (box : Fin n → Option Message) : Status :=
  if heard own box abort then abort
  else if heard own box commit then commit
  else if heard own box ready then ready else abort
```

#### report_heard

Each status heard by a surviving coordinator belongs to a participant live before the poll.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L206)

```lean
theorem report_heard {t : Nat} {c : Fin n} {x : Fin n → Status} {s : Status}
    (hc : live e.stop (t+1) c = true) :
    heard (x c) (fun u => wire e t (.reports c) x u c) s = true →
      ∃ u, live e.stop t u = true ∧ x u = s := by
  simp only [heard, decide_eq_true_eq]
  rintro (own | ⟨u, pkt⟩)
  · exact ⟨c, live_before e (Nat.le_succ t) hc, own⟩
  · unfold wire at pkt
    split at pkt
    · rename_i gate
      simp [offer] at pkt
      exact ⟨u, sender_live e gate, pkt.2⟩
    · contradiction
```

#### report_from_survivor

A participant completing a poll supplies either the coordinator's own status or a reliably delivered report.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L220)

```lean
theorem report_from_survivor {t : Nat} {c q : Fin n} (x : Fin n → Status)
    (hq : live e.stop (t+1) q = true) :
    heard (x c) (fun u => wire e t (.reports c) x u c) (x q) = true := by
  simp only [heard, decide_eq_true_eq]
  by_cases same : q = c
  · exact Or.inl (same ▸ rfl)
  · exact Or.inr ⟨q, by simp [wire, survivor_sends e hq same, offer, same]⟩
```

#### poll_preserves

If the poll sees only uncertainty, all participants completing that round were uncertain. A stopped ready holder can remain frozen.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L228)

```lean
theorem poll_preserves {t : Nat} {c : Fin n} {x : Fin n → Status} {m : Regime}
    (fit : Fits e t x m) :
    ∃ m', Fits e (t+1) (step e t (.reports c) x) m' := by
  let box := fun u => wire e t (.reports c) x u c
  have other (q : Fin n) (ne : q ≠ c) : step e t (.reports c) x q = x q := by
    simp [step, update, ne]
  have old := fits_next e fit
  cases hc : live e.stop (t+1) c with
  | false =>
    refine ⟨m, fun q => ?_⟩
    by_cases eq : q = c
    · subst q
      simpa [step, hc] using old c
    · rw [other q eq]; exact old q
  | true =>
    have sound (s : Status) (h : heard (x c) box s = true) :
        Allows m (∀ p, e.input p = true) true s := by
      obtain ⟨u, hu, rfl⟩ := report_heard e hc h
      simpa [hu] using fit u
    have localStep : step e t (.reports c) x c = adopt (x c) (recover (x c) box) := by
      simp [step, hc, update, box]
    have sameMode (hs : Allows m (∀ p, e.input p = true) true (recover (x c) box)) :
        Fits e (t+1) (step e t (.reports c) x) m := by
      intro q
      by_cases eq : q = c
      · subst q
        rw [localStep]
        apply allows_adopt (old c)
        simpa [hc] using hs
      · rw [other q eq]; exact old q
    by_cases ha : heard (x c) box abort = true
    · exact ⟨m, sameMode (by simpa [recover, ha] using sound abort ha)⟩
    by_cases hd : heard (x c) box commit = true
    · exact ⟨m, sameMode (by simpa [recover, ha, hd] using sound commit hd)⟩
    by_cases hr : heard (x c) box ready = true
    · exact ⟨m, sameMode (by simpa [recover, ha, hd, hr] using sound ready hr)⟩
    have onlyU (q : Fin n) (hq : live e.stop (t+1) q = true) : x q = uncertain := by
      have h : heard (x c) box (x q) = true := report_from_survivor e x hq
      cases hq' : x q <;> simp_all
    have noCommit : m ≠ .committing := by
      have h := old c
      simpa [onlyU c hc, hc, Allows] using h
    refine ⟨.aborting, fun q => ?_⟩
    by_cases eq : q = c
    · subst q
      rw [localStep]
      rw [show recover (x c) box = abort by simp [recover, ha, hd, hr], onlyU c hc]
      rfl
    · rw [other q eq]
      cases hq : live e.stop (t+1) q with
      | true => simp [onlyU q hq, Allows]
      | false =>
        have h := old q
        cases hs : x q <;> simp_all [Allows]
```

#### broadcast_preserves

If a ready coordinator completes the middle round, every peer still live receives ready. A stopping coordinator skips its promotion.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L296)

```lean
theorem broadcast_preserves {t : Nat} {c : Fin n} {x : Fin n → Status} {m : Regime}
    (last : Bool) (fit : Fits e t x m) :
    ∃ m', Fits e (t+1) (step e t (.broadcast c last) x) m' := by
  have old := fits_next e fit
  by_cases promotes : live e.stop (t+1) c = true ∧ last = false ∧ x c = ready
  · obtain ⟨hc, rfl, readyC⟩ := promotes
    have ⟨yes, nm⟩ : (∀ p, e.input p = true) ∧ m ≠ .aborting := by
      simpa [Allows, hc, readyC] using old c
    refine ⟨.committing, fun q => ?_⟩
    rw [broadcast_step]
    have h := old q
    cases hq : live e.stop (t+1) q with
    | false => cases hs : x q <;> simp_all [Allows]
    | true =>
      by_cases eq : q = c
      · simp [eq, readyC, Allows, yes]
      · have gate := survivor_sends e hc (Ne.symm eq)
        cases hs : x q <;> simp_all [signal, receive, adopt, Allows]
  · refine ⟨m, fun q => ?_⟩
    rw [broadcast_step]
    cases hq : live e.stop (t+1) q with
    | false => simpa [hq] using old q
    | true =>
      by_cases eq : q = c
      · subst q
        have no : ¬(last = false ∧ x c = ready) := fun h => promotes ⟨hq, h⟩
        simpa [hq, no] using old c
      · cases gate : emitted e.stop e.fragment t c q with
        | false => simpa [eq, gate, hq] using old q
        | true =>
          have src := fit c
          have dst := old q
          simp only [sender_live e gate] at src
          simp only [hq] at dst
          simp only [ite_true, eq, ite_false]
          apply allows_adopt dst
          cases hs : x c <;> cases last <;> simp_all [receive, signal]
```

#### reachable_fits

Start with every participant uncertain, then prove that each poll, broadcast and silent transition admits a common safety case.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L374)

```lean
/-- Classification by induction on physical rounds. In the only-uncertain
poll case every participant completing that round had a slot in the tally.
A ready coordinator that completes its middle round reaches every live peer. -/
theorem reachable_fits (t : Nat) : ∃ m, Fits e t (state e t) m := by
  induction t with
  | zero => exact ⟨.openVote, fun q => by simp [Allows]⟩
  | succ t ih =>
    obtain ⟨m, fit⟩ := ih
    have next : state e (t+1) = step e t (phase n t) (state e t) := funext (state_succ e t)
    rw [next]
    cases hp : phase n t with
    | votes c => cases votes_time hp; exact votes_safe e c
    | reports c => exact poll_preserves e fit
    | broadcast c last => exact broadcast_preserves e last fit
    | halt =>
      refine ⟨m, fun q => ?_⟩
      simpa [step, update] using fits_next e fit q
```

#### ready_commit_provenance

A ready or committed record anywhere implies that every original vote was yes.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L392)

```lean
/-- Lemma 7.22(1), including statuses retained at stopped processes. -/
theorem ready_commit_provenance {t q} (h : state e t q = ready ∨ state e t q = commit) :
    ∀ p, e.input p = true := by
  obtain ⟨m, fit⟩ := reachable_fits e t
  have src := fit q
  rcases h with h | h <;> simp [h, Allows] at src <;> exact src.1
```

#### abort_excludes

An abort excludes commit everywhere and ready at every participant live at that boundary.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L399)

```lean
/-- Lemma 7.22(2). The ready exclusion applies to the live population. -/
theorem abort_excludes {t p} (h : state e t p = abort) (q : Fin n) :
    state e t q ≠ commit ∧ (live e.stop t q = true → state e t q ≠ ready) := by
  obtain ⟨m, fit⟩ := reachable_fits e t
  have hm := fit p
  have hq := fit q
  cases hs : state e t q <;> simp_all [Allows]
```

#### commit_excludes

A commit excludes abort everywhere and uncertainty at every live participant.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L407)

```lean
/-- Lemma 7.22(3). The uncertain exclusion applies to the live population. -/
theorem commit_excludes {t p} (h : state e t p = commit) (q : Fin n) :
    state e t q ≠ abort ∧ (live e.stop t q = true → state e t q ≠ uncertain) := by
  obtain ⟨m, fit⟩ := reachable_fits e t
  have hm := fit p
  have hq := fit q
  cases hs : state e t q <;> simp_all [Allows]
```

#### decision_persistent

A recorded decision has the same value at every later boundary, including after a stop.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L155)

```lean
theorem decision_persistent {k l : Nat} {q : Fin n} {b : Bool}
    (h : decision (state e k q) = some b) (le : k ≤ l) :
    decision (state e l q) = some b := by
  induction le with
  | refl => exact h
  | @step l _ ih =>
    rw [state_succ]
    cases hs : state e l q <;> simp [hs, decision] at ih <;>
      simp [step, update, hs, adopt, decision, ih]
```

#### uniform_agreement

Carry both decisions to the later boundary by persistence and apply the common safety classification.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L421)

```lean
/-- Uniform agreement compares decisions at arbitrary boundaries, including
records at participants which later or already stopped. -/
theorem uniform_agreement {k l : Nat} {p q : Fin n} {a b : Bool}
    (ha : decision (state e k p) = some a) (hb : decision (state e l q) = some b) : a = b := by
  have left := decision_persistent e ha (Nat.le_max_left k l)
  have right := decision_persistent e hb (Nat.le_max_right k l)
  obtain ⟨m, fit⟩ := reachable_fits e (max k l)
  have hp := fit p
  have hq := fit q
  cases hx : state e (max k l) p <;> cases hy : state e (max k l) q <;>
    simp_all [decision, Allows]
```

#### no_vote_excludes_commit

A participant's negative vote excludes commit throughout the execution, even if that vote was never delivered.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L415)

```lean
theorem no_vote_excludes_commit {p : Fin n} (no : e.input p = false) (t : Nat) (q : Fin n) :
    state e t q ≠ commit := by
  intro h
  have := ready_commit_provenance e (Or.inr h) p
  simp_all
```

#### completed_triple

Every participant completing that triple has a decision if its coordinator completes it too.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L479)

```lean
/-- A successful rotation. A coordinator in abort reaches peers in the
middle round. A coordinator in ready commits and reaches peers in the last
round. A coordinator already in commit repeats its decision. -/
theorem completed_triple (c q : Fin n)
    (hc : live e.stop (3*c.val+3) c = true) (hq : live e.stop (3*c.val+3) q = true) :
    ∃ b, decision (state e (3*c.val+3) q) = some b := by
  have hc₂ := live_before e (show 3*c.val+2 ≤ 3*c.val+3 by omega) hc
  have hq₂ := live_before e (show 3*c.val+2 ≤ 3*c.val+3 by omega) hq
  have gathered := coordinator_collected e c (live_before e (by omega) hc)
  have mid := middle_coordinator e c hc₂
  have after (b : Bool) (h : decision (state e (3*c.val+2) q) = some b) :
      ∃ b, decision (state e (3*c.val+3) q) = some b :=
    ⟨b, decision_persistent e h (by omega)⟩
  by_cases eq : q = c
  · subst q
    cases hs : state e (3*c.val+1) c <;> simp_all [decision]
    all_goals apply after _ <;> simp [mid, decision]
  · have middle := broadcast_peer e (phase_middle c) eq hc₂ hq₂
    have last := broadcast_peer e (phase_last c) eq hc hq
    cases hs : state e (3*c.val+1) c with
    | uncertain => contradiction
    | abort =>
      rw [hs] at middle
      obtain ⟨b, hb⟩ := decision_of_adopt (x := state e (3*c.val+1) q) (y := abort) (by decide)
      exact after b (middle ▸ hb)
    | ready | commit =>
      simp [hs] at mid
      rw [last, mid]
      exact decision_of_adopt (y := commit) (by decide)
```

#### first_triple_termination

If participant zero completes its three rounds, every participant then live has decided, even when other participants stopped.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L509)

```lean
/-- Lemma 7.23, allowing failures of any of the other participants. -/
theorem first_triple_termination (c q : Fin n) (first : c.val = 0)
    (hc : live e.stop 3 c = true) (hq : live e.stop 3 q = true) :
    ∃ b, decision (state e 3 q) = some b := by
  simpa [first] using completed_triple e c q (by simpa [first] using hc) (by simpa [first] using hq)
```

#### strong_termination

A permanent survivor completes its own scheduled triple. Its decision persists through boundary 3n.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L515)

```lean
/-- Each survivor completes at least its own scheduled triple. -/
theorem strong_termination (q : Fin n) (survives : e.stop q = none) :
    ∃ b, decision (state e (3*n) q) = some b := by
  have liveQ : live e.stop (3*q.val+3) q = true := by simp [live, survives]
  obtain ⟨b, hb⟩ := completed_triple e q q liveQ liveQ
  exact ⟨b, decision_persistent e hb (by have := q.isLt; omega)⟩
```

#### failure_free_decision

Everyone has decided the conjunction of the votes by the end of the initial triple.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L531)

```lean
theorem failure_free_decision (clean : ∀ p, e.stop p = none) (q : Fin n) :
    decision (state e 3 q) = some (decide (∀ p, e.input p = true)) := by
  let c : Fin n := ⟨0, Nat.zero_lt_of_lt q.isLt⟩
  have first : c.val = 0 := rfl
  have hc t : live e.stop t c = true := by simp [live, clean]
  have ph : phase n 0 = .votes c := by simpa [first] using phase_collect c
  have one : state e 1 c = if tally e c then ready else abort := by
    rw [state_succ, ph, votes_step]
    simp [hc]
  have two := middle_coordinator e c (hc _)
  simp only [first, Nat.mul_zero, Nat.zero_add, one] at two
  have own : decision (state e 2 c) = some (tally e c) := by
    rw [two]; cases tally e c <;> rfl
  obtain ⟨b, hb⟩ := first_triple_termination e c q first (hc 3) (by simp [live, clean])
  rw [hb, uniform_agreement e hb own, clean_tally e c clean]
```

#### theorem_7_24

The base protocol gives uniform agreement, commit validity, the failure-free outcome and a deadline for each survivor.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L547)

```lean
/-- Theorem 7.24 for the base protocol. Safety includes frozen decisions.
Termination quantifies over each permanent survivor independently. -/
theorem theorem_7_24 :
    (∀ k l p q a b, decision (state e k p) = some a → decision (state e l q) = some b → a = b) ∧
    (∀ p, e.input p = false → ∀ t q, state e t q ≠ commit) ∧
    ((∀ p, e.stop p = none) → ∀ q, decision (state e 3 q) = some (decide (∀ p, e.input p = true))) ∧
    (∀ q, e.stop q = none → ∃ b, decision (state e (3*n) q) = some b) :=
  ⟨fun _ _ _ _ _ _ => uniform_agreement e, fun _ => no_vote_excludes_commit e,
   failure_free_decision e, strong_termination e⟩
```

#### roundMessages

Count physical packets from this boundary, including packets to stopped receivers.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L563)

```lean
def roundMessages (t : Nat) := countWires (packet e t)
```

#### cumulative_accounting

Every prefix has exactly the same cumulative traffic in the two representations of the execution.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L577)

```lean
theorem cumulative_accounting (t : Nat) : messages e t = runMessages e t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [messages, runMessages, ih, round_accounting]
```

#### roundMessages_bound

A poll or broadcast uses one directed port per peer at most.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L610)

```lean
theorem roundMessages_bound (t : Nat) : roundMessages e t ≤ n-1 := by
  cases h : phase n t with
  | halt => simp [halt_count e h]
  | votes c | reports c | broadcast c last =>
    first | rw [collect_count e (Or.inl h)] | rw [collect_count e (Or.inr h)] | rw [broadcast_count e h]
    rw [← TwoPhaseCommit.count_peers c]
    apply List.countP_mono_left
    intro q _ hq
    by_cases eq : q = c <;> simp_all [self_silent]
```

#### first_deadline_messages

At most 3(n−1) sends precede the first triple's deadline.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L625)

```lean
theorem first_deadline_messages : messages e 3 ≤ 3*(n-1) := prefix_bound e 3
```

#### messages_bound

Every prefix, even beyond the final halt, contains at most 3n(n−1) actual sends.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L632)

```lean
theorem messages_bound (t : Nat) : messages e t ≤ 3*n*(n-1) := by
  by_cases ht : t ≤ 3*n
  · exact Nat.le_trans (prefix_bound e t) (Nat.mul_le_mul_right _ ht)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3*n ≤ t)
    rw [after_halt]; exact prefix_bound e _
```

#### packet_silent

Every directed port is empty once all n triples have elapsed.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L601)

```lean
theorem packet_silent {t : Nat} (h : 3*n ≤ t) (u v : Fin n) : packet e t u v = none := by
  simp [packet, wire, phase_halt h, offer]
```

#### failure_free_first_messages

By boundary three a clean all-yes execution sends 3(n−1) messages. A clean execution with a no sends 2(n−1).

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L686)

```lean
theorem failure_free_first_messages (clean : ∀ p, e.stop p = none) (hn : 0 < n) :
    messages e 3 = (if decide (∀ p, e.input p = true) then 3 else 2)*(n-1) := by
  simpa [messages] using clean_triple_messages e clean (⟨0, hn⟩ : Fin n)
```

#### failure_free_total_messages

All n coordinators still take their turns. Multiply the corresponding clean triple's cost by n.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L690)

```lean
theorem failure_free_total_messages (clean : ∀ p, e.stop p = none) :
    messages e (3*n) = n*((if decide (∀ p, e.input p = true) then 3 else 2)*(n-1)) := by
  have prefixCost (k : Nat) (le : k ≤ n) :
      messages e (3*k) = k*((if decide (∀ p, e.input p = true) then 3 else 2)*(n-1)) := by
    induction k with
    | zero => simp [messages]
    | succ k ih =>
      have hc := clean_triple_messages e clean (⟨k, by omega⟩ : Fin n)
      rw [Nat.mul_succ, Nat.succ_mul k, ← ih (by omega)]
      exact hc
  exact prefixCost n (Nat.le_refl _)
```

<a id="commit-message-bound"></a>

## §7.3.4 · Theorem 7.25 and Lemmas 7.26–7.27 · Why must every yes vote reach every decider?

Follow one input through occupied ports. If it has not reached a decider, change that input to no and stop everyone it reached before they can send again. The decider still sees exactly the same history. Then count the packets needed to give all n receivers all n origins.

| Boundary | Origins at 0 | Origins at 1 | Origins at 2 | Packets so far |
| --- | --- | --- | --- | --- |
| 0 | 1 | 2 | 4 | 0 |
| 1 | 7 | 2 | 4 | 2 |
| 2 | 7 | 7 | 7 | 4 |

For [3,[72,6]], bit u·3+v selects port u→v. The first mask gathers 1→0 and 2→0. The second broadcasts 0→1 and 0→2. In each receiver column bit s means input s has a temporal path there. Mask 7 contains all three inputs. Four packets attain 2n−2. If both phases share a round, the same four packets leave masks 7, 3, 5.

#### Safety

Actual decisions agree across participants and times, including later stops. Commit requires every vote to be yes. Failure-free unanimous yes excludes abort.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L20)

```lean
/-- Safety compares actual decision events, even when either decider stops later.
Only a failure-free run with unanimous yes is required to exclude abort. -/
structure Safety : Prop where
  agreement : ∀ (e : Execution n) i j k l a b,
    event P e k i = some a → event P e l j = some b → a = b
  commitRequiresYes : ∀ (e : Execution n) i k, event P e k i = some true → ∀ s, e.input s = true
  cleanYes : ∀ (e : Execution n), (∀ s, e.input s = true) → (∀ s, e.stop s = none) →
    ∀ i k b, event P e k i = some b → b = true
```

#### WeakTermination

For every vote vector, every participant eventually decides when all participants survive.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L29)

```lean
def WeakTermination : Prop := ∀ (e : Execution n), (∀ i, e.stop i = none) →
  ∀ i, ∃ k b, event P e k i = some b
```

#### yesPackets

At each transition inspect the arrivals produced by the deterministic program and enumerate the nonempty nonself ports.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L74)

```lean
/-- Read occupied ports directly from the §6.7 run. Each occurrence has one
sender, one recipient and one transition index. -/
def yesPackets : Traffic n := fun t => ports fun u v => (arrival P (allYes n) t u v).isSome
```

#### ports

Enumerate all ordered pairs of distinct participants and keep the occupied slots.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L17)

```lean
/-- Enumerate the occupied nonself ports of one synchronous round. -/
def ports (occupied : Fin n → Fin n → Bool) : List (Packet n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => u != v && occupied u v).map fun v => (u, v)
```

#### reaches

At initialization each input reaches its owner. At the next boundary a receiver retains its origins and gains each sender’s origins from the preceding boundary.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L26)

```lean
/-- At boundary zero a vote reaches its owner. Waiting or one actual packet
extends a path by one round. Both alternatives read the old boundary. -/
def reaches (traffic : Traffic n) : Nat → Fin n → Fin n → Bool
  | 0, s, q => s == q
  | t+1, s, q => reaches traffic t s q ||
      (traffic t).any fun (u,v) => v == q && reaches traffic t s u
```

#### alternate

Search boundaries through the observer’s horizon for each participant’s first influence. Stop it on the outgoing transition and suppress every crash-round send.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L86)

```lean
/-- Flip exactly the source vote. Stop each reached process on the transition
out of its first reached boundary through the given horizon. No crash-round
packet is released. Processes never reached by the horizon survive forever. -/
def alternate (s : Fin n) (horizon : Nat) : Execution n where
  input q := if q = s then false else true
  stop q := (List.range (horizon+1)).find? fun k => reaches (yesPackets P) k s q
  fragment _ _ _ := false
```

#### stopped_by_iff

A stop is scheduled by transition t precisely when the original traffic has conveyed the source’s influence by boundary t.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L94)

```lean
theorem stopped_by_iff {s q : Fin n} {t horizon : Nat} (ht : t ≤ horizon) :
    (∃ k ≤ t, (alternate P s horizon).stop q = some k) ↔ reaches (yesPackets P) t s q := by
  constructor
  · rintro ⟨k, hk, first⟩
    exact reaches_later hk (List.find?_some (p := fun j => reaches (yesPackets P) j s q) first)
  · intro reached
    cases h : (alternate P s horizon).stop q with
    | none =>
      have absent := List.find?_eq_none.mp h t (List.mem_range.mpr (by omega))
      exact False.elim (absent reached)
    | some k =>
      obtain ⟨_, j, _, eq, earlier⟩ := List.find?_eq_some_iff_getElem.mp h
      simp only [List.getElem_range] at eq earlier
      subst j
      refine ⟨k, ?_, rfl⟩
      apply Nat.le_of_not_gt
      intro lt
      simpa [reached] using earlier t lt
```

#### alternate_emitted

A reached sender emits nothing on the outgoing transition. Each other sender has its usual directed nonself ports.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L124)

```lean
/-- A reached sender is silent even on its first affected send. All other
senders have the usual failure-free nonself ports until the next boundary. -/
theorem alternate_emitted {s : Fin n} {t horizon : Nat} (ht : t ≤ horizon) (u v : Fin n) :
    emitted (alternate P s horizon).stop (alternate P s horizon).fragment t u v =
      ((u != v) && !reaches (yesPackets P) t s u) := by
  have iff := stopped_by_iff P (s := s) (q := u) ht
  cases h : (alternate P s horizon).stop u with
  | none =>
    simp [h] at iff
    simp [emitted, h, iff]
  | some k =>
    simp [h] at iff
    by_cases hk : k ≤ t
    · have silent : (alternate P s horizon).fragment t u v = false := rfl
      simp [emitted, h, Nat.not_lt_of_ge hk, iff.mp hk, silent]
    · simp [emitted, h, Nat.lt_of_not_ge hk, Bool.eq_false_iff.mpr (fun r => hk (iff.mpr r))]
```

#### outside_inbox

An unreached sender has the same state. A reached sender is stopped, and any actual packet from it to this observer in the yes run would put the observer inside the next cone.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L141)

```lean
/-- Outside the next cone every inbox slot agrees, including empty slots.
A reached sender could not have sent this receiver a packet in the yes run. -/
theorem outside_inbox {s q : Fin n} {t horizon : Nat} (ht : t+1 ≤ horizon)
    (outside : reaches (yesPackets P) (t+1) s q = false)
    (old : ∀ u, reaches (yesPackets P) t s u = false →
      run P (alternate P s horizon) t u = run P (allYes n) t u) (u : Fin n) :
    arrival P (alternate P s horizon) t u q = arrival P (allYes n) t u q := by
  have gate := alternate_emitted P (s := s) (t := t) (horizon := horizon) (by omega) u q
  cases h : reaches (yesPackets P) t s u with
  | false =>
    have clean : emitted (allYes n).stop (allYes n).fragment t u q = (u != q) := by
      simp [allYes, Execution.initial, emitted]
    simp [arrival, StoppingRounds.slot, gate, h, old u h, clean]
  | true =>
    have absent : (arrival P (allYes n) t u q).isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro packet
      have := reaches_succ.mpr (.inr ⟨u, (mem_yesPackets P).mpr packet, h⟩)
      simp [outside] at this
    calc
      _ = none := by simp [arrival, StoppingRounds.slot, gate, h]
      _ = _ := by cases w : arrival P (allYes n) t u q <;> simp_all
```

#### outside_state

Equal private input initializes both runs. Equal prior local state and equal sender-indexed inboxes then give equal updates and decision latches.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L164)

```lean
theorem outside_state {s q : Fin n} {t horizon : Nat} (ht : t ≤ horizon)
    (outside : reaches (yesPackets P) t s q = false) :
    run P (alternate P s horizon) t q = run P (allYes n) t q := by
  induction t generalizing q with
  | zero =>
    have ne : s ≠ q := by simpa [reaches] using outside
    simp [run, alternate, allYes, Execution.initial, Ne.symm ne]
  | succ t ih =>
    have earlier : reaches (yesPackets P) t s q = false :=
      Bool.eq_false_iff.mpr fun h => by simpa [outside] using reaches_succ.mpr (.inl h)
    have old (u : Fin n) := ih (q := u) (by omega)
    have inbox := funext (outside_inbox P ht outside old)
    simp only [run, outside_live P ht outside, ite_true]
    change StoppingRounds.advance P t q _ (arrival P (alternate P s horizon) t · q) =
      StoppingRounds.advance P t q _ (arrival P (allYes n) t · q)
    rw [old q earlier, inbox]
```

#### outside_history

The observer survives, keeps its private vote and has identical local states through the horizon and identical inboxes on every earlier transition.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L181)

```lean
/-- Exercise 7.20's alternative execution for an observer outside the cone.
It has the same private input, every earlier inbox and the same local states
through the horizon. This observer is a permanent survivor. -/
theorem outside_history {s q : Fin n} {t : Nat} (outside : reaches (yesPackets P) t s q = false) :
    let e := alternate P s t
    e.stop q = none ∧ e.input q = (allYes n).input q ∧
      (∀ k ≤ t, run P e k q = run P (allYes n) k q) ∧
      ∀ k < t, ∀ u, arrival P e k u q = arrival P (allYes n) k u q := by
  have absent (k : Nat) (hk : k ≤ t) : reaches (yesPackets P) k s q = false :=
    Bool.eq_false_iff.mpr fun h => by simpa [outside] using reaches_later hk h
  have initial := absent 0 (Nat.zero_le _)
  have ne : s ≠ q := by simpa [reaches] using initial
  refine ⟨List.find?_eq_none.mpr ?_, by simp [alternate, allYes, Execution.initial, Ne.symm ne],
    fun k hk => outside_state P hk (absent k hk), ?_⟩
  · intro k hk
    simp [absent k (Nat.le_of_lt_succ (List.mem_range.mp hk))]
  · intro k hk
    exact outside_inbox P hk (absent (k+1) hk) (fun _ => outside_state P (Nat.le_of_lt hk))
```

#### lemma_7_26

An observer deciding outside a source’s cone would also commit in the alternative execution with that vote changed to no. Safety rules out this event.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L200)

```lean
/-- Lemma 7.26. At the very boundary of any decision in the failure-free
all-yes execution, every input has a temporal path to that decider. -/
theorem lemma_7_26 (safe : Safety P) {q : Fin n} {t b}
    (decision : event P (allYes n) t q = some b) (s : Fin n) :
    reaches (yesPackets P) t s q = true := by
  have yes := safe.cleanYes (allYes n) (fun _ => rfl) (fun _ => rfl) q t b decision
  subst b
  cases h : reaches (yesPackets P) t s q with
  | true => rfl
  | false =>
    obtain ⟨survives, _, states, _⟩ := outside_history P h
    have same : event P (alternate P s t) t q = event P (allYes n) t q := by
      have clean : live (allYes n).stop t q = true := rfl
      simp only [event, clean, states t (Nat.le_refl _), ite_true]
      simp [live, survives]
    have impossible := safe.commitRequiresYes _ q t (same.trans decision) s
    simp [alternate] at impossible
```

#### serial

Give packets within a round an order. Each receiver can now inherit origins from earlier packets of that same round.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L58)

```lean
/-- Relax synchronous delivery by letting the receiver use the entire earlier
serial history, even within its current round. The list head is the last send. -/
def serial : List (Packet n) → Fin n → Fin n → Prop
  | [], s, q => s = q
  | (u,v) :: past, s, q => serial past s q ∨ q = v ∧ serial past s u
```

#### reaches_serial

Induct over rounds. Waiting and the last synchronous packet are both available in the more permissive serial delivery order.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L80)

```lean
theorem reaches_serial {traffic : Traffic n} {t s q} (h : reaches traffic t s q) :
    serial (history traffic t) s q := by
  induction t generalizing q with
  | zero => simpa [reaches, history, serial] using h
  | succ t ih =>
    rcases reaches_succ.mp h with wait | ⟨u, wire, old⟩
    · exact serial_wait _ _ (ih wait)
    · exact serial_send _ _ wire (ih old)
```

#### serial_senders

Every origin at a receiver is either that receiver’s own input or the input of a participant that already sent a packet.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L89)

```lean
/-- An origin other than the observer must already have sent a packet. -/
theorem serial_senders {past : List (Packet n)} {s q} (h : serial past s q) :
    s ∈ q :: past.map Prod.fst := by
  induction past generalizing q with
  | nil => simpa [serial] using h
  | cons wire rest ih =>
    rcases h with wait | ⟨_, send⟩
    · rcases List.mem_cons.mp (ih wait) with eq | mem <;> simp [*]
    · rcases List.mem_cons.mp (ih send) with eq | mem <;> simp [*]
```

#### serial_count

Read backwards from a set of full receivers. One packet can account for at most one receiver. For a single full receiver, all other distinguished origins already needed a send.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L99)

```lean
/-- Read the serial history backwards. When several receivers know all
sources, deleting the last packet can lose at most its receiver. At the last
remaining receiver, count distinct senders instead. -/
theorem serial_count (past : List (Packet n)) (sources targets : List (Fin n))
    (hs : sources.Nodup) (ht : targets.Nodup)
    (src : ∃ s, s ∈ sources) (dst : ∃ q, q ∈ targets)
    (full : ∀ s ∈ sources, ∀ q ∈ targets, serial past s q) :
    sources.length + targets.length ≤ past.length + 2 := by
  obtain ⟨s, sm⟩ := src
  induction past generalizing targets with
  | nil =>
    obtain ⟨q, qm⟩ := dst
    have a : sources ⊆ [q] := fun x hx => by simpa [serial] using full x hx q qm
    have b : targets ⊆ [s] := fun x hx => by simpa using (full s sm x hx).symm
    have := hs.length_le_of_subset a
    have := ht.length_le_of_subset b
    simp_all only [List.length_cons, List.length_nil]
    omega
  | cons wire rest ih =>
    by_cases other : ∃ q, q ∈ targets.erase wire.2
    · have earlier : ∀ s ∈ sources, ∀ q ∈ targets.erase wire.2, serial rest s q := by
        intro x hx q hq
        obtain ⟨ne, mem⟩ := ht.mem_erase_iff.mp hq
        exact (full x hx q mem).resolve_right fun h => ne h.1
      have bound := ih _ (ht.erase _) other earlier
      have size := List.length_erase (l := targets) (a := wire.2)
      simp only [List.length_cons]
      split at size <;> omega
    · obtain ⟨q, qm⟩ := dst
      have a : sources ⊆ q :: (wire :: rest).map Prod.fst :=
        fun x hx => serial_senders (full x hx q qm)
      have b : targets ⊆ [wire.2] := by
        intro x hx
        apply Classical.byContradiction
        intro ne
        exact other ⟨x, ht.mem_erase_iff.mpr ⟨by simpa using ne, hx⟩⟩
      have := hs.length_le_of_subset a
      have := ht.length_le_of_subset b
      simp_all only [List.length_cons, List.length_map, List.length_nil]
      omega
```

#### lemma_7_27

If m distinct origins reach all n participants by a boundary and m is positive, its prefix contains at least n+m−2 packets. One origin needs at least n−1 packets.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L140)

```lean
/-- Lynch, Lemma 7.27. Every origin in a nonempty set of m distinct sources
reaches every participant by t only if at least n+m−2 packets were sent. -/
theorem lemma_7_27 (traffic : Traffic n) (t : Nat) (sources : List (Fin n))
    (hs : sources.Nodup) (src : ∃ s, s ∈ sources)
    (full : ∀ s ∈ sources, ∀ q, reaches traffic t s q = true) :
    n + sources.length - 2 ≤ packetCount traffic t := by
  obtain ⟨s, sm⟩ := src
  have bound := serial_count (history traffic t) sources (List.finRange n) hs
    (List.nodup_finRange n) ⟨s, sm⟩ ⟨s, List.mem_finRange s⟩
    (fun u hu q _ => reaches_serial (full u hu q))
  simp only [List.length_finRange] at bound
  unfold packetCount
  omega
```

#### common_horizon

Weak termination supplies individual decision times in the failure-free all-yes run. Their finite maximum bounds every participant’s time.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L218)

```lean
/-- A finite family of individual decision times has a common deadline. -/
theorem common_horizon (weak : WeakTermination P) :
    ∃ t, ∀ q, ∃ k ≤ t, ∃ b, event P (allYes n) k q = some b := by
  have ends := weak (allYes n) (fun _ => rfl)
  let time := fun q => (ends q).choose
  let times := (List.finRange n).map time
  refine ⟨times.foldr max 0, fun q => ⟨time q, ?_, (ends q).choose_spec⟩⟩
  have bound (xs : List Nat) (x : Nat) (mem : x ∈ xs) : x ≤ xs.foldr max 0 := by
    induction xs with
    | nil => simp at mem
    | cons y ys ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)
  exact bound times _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)
```

#### messages_by_decision

At any common deadline all n origins have reached every participant. Substituting m = n in the temporal bound gives 2n−2 packets by that boundary.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L234)

```lean
/-- The packet bound already holds at *any* common decision deadline,
including the boundary of the last first decision. -/
theorem messages_by_decision (hn : 0 < n) (safe : Safety P) {t : Nat}
    (deadline : ∀ q, ∃ k ≤ t, ∃ b, event P (allYes n) k q = some b) :
    2*n-2 ≤ packetCount (yesPackets P) t := by
  have paths (s q : Fin n) : reaches (yesPackets P) t s q := by
    obtain ⟨k, hk, b, he⟩ := deadline q
    exact reaches_later hk (lemma_7_26 P safe he s)
  have bound := lemma_7_27 (yesPackets P) t (List.finRange n) (List.nodup_finRange _)
    ⟨⟨0, hn⟩, List.mem_finRange _⟩ (fun s _ q => paths s q)
  simpa [Nat.two_mul] using bound
```

#### theorem_7_25

Weak termination gives a finite prefix in which everyone has decided. Even without failures the all-yes run uses at least 2n−2 point-to-point packets in that prefix.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L246)

```lean
/-- Lynch, Theorem 7.25 (message bound). Even weak termination forces at
least 2n−2 point-to-point packets in a finite failure-free all-yes prefix. -/
theorem theorem_7_25 (hn : 0 < n) (safe : Safety P) (weak : WeakTermination P) :
    ∃ t, (∀ q, ∃ k ≤ t, ∃ b, event P (allYes n) k q = some b) ∧
      2*n-2 ≤ packetCount (yesPackets P) t := by
  obtain ⟨t, deadline⟩ := common_horizon P weak
  exact ⟨t, deadline, messages_by_decision P hn safe deadline⟩
```

<a id="commit-round-bound"></a>

## §7.3.1 · Strong termination and rounds · When can a survivor first decide in the slow execution?

A no vote rules out commit, and failure-free unanimous yes rules out abort. This gives both endpoints used by the §6.7 stopping-agreement proof. Strong termination applies that proof to a survivor even when others stop. The resulting run can depend on the program and the stop budget.

| Voters n | Stop budget f | Undecided through boundary | Earliest possible decision boundary |
| --- | --- | --- | --- |
| 2 | 0 | 0 | 1 |
| 3 | 1 | 1 | 2 |
| 4 | 2 | 2 | 3 |

Here f = n−2. In some execution with at most f stops, one permanent survivor remains undecided through boundary f. It eventually decides, so its first decision takes at least f+1 rounds.

#### StrongTermination

On every schedule each participant that never stops eventually decides, including with failures elsewhere.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L32)

```lean
def StrongTermination : Prop := ∀ (e : Execution n) i, e.stop i = none →
  ∃ k b, event P e k i = some b
```

#### strong_solves

Uniform agreement covers the survivors. At the two failure-free constant inputs, the commit rules force the corresponding bit. Strong termination gives the last premise for each fault budget.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L35)

```lean
/-- The two failure-free constant inputs give precisely the validity endpoints
used by the stopping-consensus round bound. -/
theorem strong_solves (safe : Safety P) (strong : StrongTermination P) (f : Nat) :
    StoppingRounds.Solves P f where
  agreement e _ i j _ _ := safe.agreement e i j
  validity e a uniform clean i k b he := by
    cases a with
    | true => exact safe.cleanYes e uniform clean i k b he
    | false =>
      cases b with
      | false => rfl
      | true => exact (safe.commitRequiresYes e i k he i).symm.trans (uniform i)
  termination e _ := strong e
```

#### strong_round_lower_bound

For f+2 ≤ n the stopping round theorem produces a survivor with no event through f. Its eventual decision occurs at boundary f+1 or later.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L49)

```lean
/-- Some permanent survivor sees no decision through boundary f. Its eventual
decision therefore takes at least f+1 rounds from initialization. -/
theorem strong_round_lower_bound (safe : Safety P) (strong : StrongTermination P)
    {f : Nat} (hn : f+2 ≤ n) :
    ∃ (e : Execution n) (i : Fin n), (stopped e.stop).length ≤ f ∧ e.stop i = none ∧
      (∀ t ≤ f, event P e t i = none) ∧ ∃ k b, f+1 ≤ k ∧ event P e k i = some b := by
  obtain ⟨e, i, budget, alive, empty⟩ :=
    StoppingRounds.stopping_round_lower_bound P hn (strong_solves P safe strong f)
  have early := (StoppingRounds.latch_none_iff P e f i).mp empty
  obtain ⟨k, b, decision⟩ := strong e i alive
  refine ⟨e, i, budget, alive, early, k, b, ?_, decision⟩
  apply Nat.lt_of_not_ge
  intro h
  simp [early k h] at decision
```

#### strong_population_round_bound

Set the stop budget to n−2. For n ≥ 2 some admissible run has a survivor whose earliest possible decision is at least n−1 rounds from initialization.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L64)

```lean
theorem strong_population_round_bound (safe : Safety P) (strong : StrongTermination P)
    (hn : 2 ≤ n) :
    ∃ (e : Execution n) (i : Fin n), (stopped e.stop).length ≤ n-2 ∧ e.stop i = none ∧
      (∀ t < n-1, event P e t i = none) ∧ ∃ k b, n-1 ≤ k ∧ event P e k i = some b := by
  obtain ⟨e, i, budget, alive, early, k, b, late, he⟩ :=
    strong_round_lower_bound P safe strong (f := n-2) (by omega)
  exact ⟨e, i, budget, alive, fun t ht => early t (by omega), k, b, by omega, he⟩
```

<a id="floodmin"></a>

## §§7.1.1–7.1.2 · FloodMin · How can three live minima lead to just one decision value?

Worked example. Processes 0–4 start with values (0, 1, 4, 5, 6). Take f = k = 2, so R = 2. At wire index 0, processes 0 and 1 stop after sending only 0→2 and 1→3 respectively. The others never stop. The two fragment masks are (260, 0). Columns list processes in ID order. A dash denotes an empty decision record.

| Boundary t | Local minima (0–4) | Live processes | Cumulative packets | Decisions (0–4) |
| --- | --- | --- | --- | --- |
| 0 | 0, 1, 4, 5, 6 | 0, 1, 2, 3, 4 | 0 | –, –, –, –, – |
| 1 | 0, 1, 0, 1, 4 | 2, 3, 4 | 14 | –, –, –, –, – |
| 2 | 0, 1, 0, 0, 0 | 2, 3, 4 | 26 | –, –, 0, 0, 0 |

Boundary 1 has three live minima (0, 1, 4), exceeding k. Its 14 packets comprise two partial sends and 3×4 ordinary sends. In round two the three survivors again emit 3×4 packets, including six to stopped recipients. All three decide 0 at boundary 2. The stopped states still hold 0 and 1.

#### packet

Before the deadline the Chapter 6 emission gate selects the ports. Each occupied port carries the sender’s old minimum, including during a partial crash send.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L20)

```lean
/-- Each occupied directed port carries exactly one old minimum. The receiver's
liveness affects its update, never the sender's traffic. -/
def packet (R t : Nat) (old : Vector V n) (u v : Fin n) : Option V :=
  if t < R ∧ emitted s g t u v then some old[u] else none
```

#### run

All processes start with their private inputs. Each surviving receiver computes a minimum from the previous snapshot, so a new value can travel only one hop per round.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L30)

```lean
/-- Snapshot the previous boundary before evaluating any of the new minima. -/
def run (R : Nat) : Nat → Vector V n
  | 0 => Vector.ofFn x
  | t + 1 =>
    let old := run R t
    Vector.ofFn fun v => if live s (t + 1) v then
      (candidates s g R t old v).min (List.cons_ne_nil _ _)
    else old[v]
```

#### old_holder

The minimum of the receiver’s nonempty candidate list occurs in that list. Its source was alive at the preceding boundary, even if it stopped while sending.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L63)

```lean
/-- A survivor either retains its own old value or takes an old value from
an occupied incoming port. In both cases its old holder was live. -/
theorem old_holder (R t : Nat) (v : Fin n) (alive : live s (t+1) v = true) :
    ∃ u, live s t u = true ∧ (run x s g R t)[u] = (run x s g R (t+1))[v] := by
  let old := run x s g R t
  have mem := List.min_mem (l := candidates s g R t old v) (List.cons_ne_nil _ _)
  rw [← updated x s g R t v alive] at mem
  rcases List.mem_cons.mp mem with own | received
  · exact ⟨v, live_before s alive, own.symm⟩
  · obtain ⟨u, _, wire⟩ := List.mem_filterMap.mp received
    unfold packet at wire
    split at wire
    · next h => exact ⟨u, sender_live s g h.2, Option.some.inj wire⟩
    · contradiction
```

#### liveValues_nested

Follow the old holder back one round at a time. Every minimum present among later survivors occurs among the earlier live processes.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L86)

```lean
/-- Every later live value occurs at every earlier boundary. -/
theorem liveValues_nested (R : Nat) {i j : Nat} (h : i ≤ j) :
    liveValues x s g R j ⊆ liveValues x s g R i := by
  induction h with
  | refl => exact fun _ ha => ha
  | step h ih =>
    intro a ha
    obtain ⟨v, hv, rfl⟩ := (mem_liveValues x s g).mp ha
    exact ih ((mem_liveValues x s g).mpr (old_holder x s g R _ v hv))
```

#### smaller_from_crash

For two distinct new minima a < b, a surviving old holder of a would have forced the receiver of b down to at most a. An old holder of a therefore crashed in this round.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L114)

```lean
/-- Compare two new live minima. An old holder of the smaller one had to
crash in this round: otherwise the larger receiver would have seen it too. -/
theorem smaller_from_crash {R t : Nat} (before : t < R) {a b : V}
    (ha : a ∈ liveValues x s g R (t+1)) (hb : b ∈ liveValues x s g R (t+1)) (lt : a < b) :
    ∃ u ∈ crashes s t, (run x s g R t)[u] = a := by
  obtain ⟨v, hv, rfl⟩ := (mem_liveValues x s g).mp ha
  obtain ⟨w, hw, rfl⟩ := (mem_liveValues x s g).mp hb
  obtain ⟨u, oldLive, holds⟩ := old_holder x s g R t v hv
  have dead : ¬ live s (t+1) u = true := fun hu =>
    (not_le_of_gt lt) ((le_old_of_survivor x s g before u w hu hw).trans_eq holds)
  refine ⟨u, ?_, holds⟩
  cases hs : s u <;> simp_all [crashes, live]
  omega
```

#### one_round_bound

Set the largest new minimum aside. Each smaller value occurs in the image of the d crashing senders’ old states. A single sender held only one scalar.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L128)

```lean
/-- The maximum new minimum accounts for one value. All smaller ones lie
in the image of the d newly crashed senders under their old scalar state. -/
theorem one_round_bound {R t : Nat} (before : t < R) :
    (liveValues x s g R (t+1)).card ≤ (crashes s t).card + 1 := by
  let A := liveValues x s g R (t+1)
  change A.card ≤ _
  by_cases h : A.Nonempty
  · let m := A.max' h
    let old := fun u : Fin n => (run x s g R t)[u]
    have sub : A ⊆ insert m ((crashes s t).image old) := by
      intro a ha
      by_cases eq : a = m
      · simp [eq]
      · have lt : a < m := lt_of_le_of_ne (A.le_max' a ha) eq
        obtain ⟨u, hu, holds⟩ := smaller_from_crash x s g before ha (A.max'_mem h) lt
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, holds⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
```

#### crashes_sum_le

The crash sets of different rounds are disjoint. Their union over a prefix is contained in the identities with a scheduled stop.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L148)

```lean
/-- Counting disjoint sets of crashing identities charges each failed process
at most once, even if several processes share a stop time. -/
theorem crashes_sum_le (R : Nat) :
    ∑ t ∈ Finset.range R, (crashes s t).card ≤ (events s).length := by
  let failed := (List.finRange n).filter fun u => (s u).isSome
  have disj : ((Finset.range R : Finset Nat) : Set Nat).PairwiseDisjoint (crashes s) := by
    intro t _ r _ ne
    apply Finset.disjoint_left.mpr
    intro u ht hr
    simp only [crashes, Finset.mem_filter, Finset.mem_univ, true_and] at ht hr
    exact ne (Option.some.inj (ht.symm.trans hr))
  rw [← Finset.card_biUnion disj]
  calc
    _ ≤ failed.toFinset.card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hu
      have stop := (Finset.mem_filter.mp ht).2
      simp [failed, stop]
    _ = (events s).length := by
      rw [List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      simp [events, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
```

#### exists_light_round

If all R rounds had at least k new crashes, they would use at least Rk distinct failures. The choice of R makes Rk greater than f.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L171)

```lean
/-- If every one of the R rounds lost at least k processes, the total would
exceed f. This uses the schedule budget over all failures, including later ones. -/
theorem exists_light_round {f k : Nat} (pos : 0 < k) (budget : (events s).length ≤ f) :
    ∃ t < rounds f k, (crashes s t).card < k := by
  by_contra! heavy
  have lower : (rounds f k) * k ≤ ∑ t ∈ Finset.range (rounds f k), (crashes s t).card := by
    simpa using (Finset.sum_le_sum (s := Finset.range (rounds f k)) (f := fun _ => k)
      (g := fun t => (crashes s t).card) fun t ht => heavy t (Finset.mem_range.mp ht))
  have tooMany : f < rounds f k * k :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (f/k))
  exact (Nat.not_le_of_gt tooMany) (lower.trans ((crashes_sum_le s _).trans budget))
```

#### validity

Trace the decider’s live minimum back to boundary zero, where every state is the input of its owner.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L200)

```lean
theorem validity {R t : Nat} {v : Fin n} {a : V} (h : decision x s g R t v = some a) :
    ∃ u, x u = a := by
  obtain ⟨_, alive, holds⟩ := (decision_iff x s g).mp h
  have ha := liveValues_nested x s g R (Nat.zero_le R) ((mem_liveValues x s g).mpr ⟨v, alive, holds⟩)
  obtain ⟨u, _, origin⟩ := (mem_liveValues x s g).mp ha
  exact ⟨u, by simpa [run] using origin⟩
```

#### termination

A process live at R records its value at that boundary and keeps it at all later observations. Permanent survival is unnecessary.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L192)

```lean
theorem termination (R : Nat) (v : Fin n) (alive : live s R v = true) :
    ∀ t ≥ R, decision x s g R t v = some (run x s g R R)[v] := by
  intro t ht
  exact (decision_iff x s g).mpr ⟨ht, alive, rfl⟩
```

#### k_agreement

Choose a round with fewer than k crashes. At its end there are at most k live values. Nesting carries that bound to R and hence to all recorded decisions.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L216)

```lean
/-- Uniform k-agreement counts all recorded values, including a decision at R
whose owner subsequently stops. -/
theorem k_agreement {f k t : Nat} (pos : 0 < k) (budget : (events s).length ≤ f)
    (later : rounds f k ≤ t) : (decisionValues x s g (rounds f k) t).card ≤ k := by
  obtain ⟨i, hi, small⟩ := exists_light_round s pos budget
  rw [decisionValues_eq x s g later]
  exact (Finset.card_le_card (liveValues_nested x s g _ (Nat.succ_le_of_lt hi))).trans
    ((one_round_bound x s g hi).trans small)
```

#### messages_eq_emissions

Through boundary t, traffic equals the Chapter 6 directed emission count through the earlier of t and R.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L248)

```lean
theorem messages_eq_emissions (R t : Nat) :
    messages x s g R t = StoppingConsensus.messages s g (min t R) := by
  induction t with
  | zero => simp [messages, StoppingConsensus.messages]
  | succ t ih =>
    rw [messages, ih]
    by_cases before : t < R
    · rw [roundPayloads_length x s g before, min_eq_left (Nat.le_of_lt before),
        min_eq_left (Nat.succ_le_of_lt before), StoppingConsensus.messages]
    · have done := Nat.le_of_not_gt before
      simp [roundPayloads_after x s g done, min_eq_right done,
        min_eq_right (Nat.le_trans done (Nat.le_succ t))]
```

#### payloadBits_bound

Multiply the packet bound by the code width b. Framing and addressing costs are outside the payload count.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L281)

```lean
theorem payloadBits_bound {b : Nat} (code : V ↪ BitVec b) (R t : Nat) :
    payloadBits x s g code R t ≤ R * (n * (n-1)) * b := by
  rw [payloadBits_eq]
  exact Nat.mul_le_mul_right b (messages_bound x s g R t)
```

<a id="set-agreement-rounds"></a>

## §7.1.3 · Crash-round views · Which prior states do processes 2 and 3 hear in the same round?

Processes 0–3 have prior states 3, 5, 7 and 11. Process 4 has already stopped. Survivor mask 12 selects processes 2 and 3. The two crashing senders emit only on 0→2 and 1→3. With bit 5u+v for port u→v, these bits give fragment mask 260. Each view lists senders 0–4 in order. A dash marks an absent prior state, sender slot or entire view.

| Process ID | Prior state | View after the round |
| --- | --- | --- |
| 0 | 3 | — |
| 1 | 5 | — |
| 2 | 7 | [3, —, 7, 11, —] |
| 3 | 11 | [—, 5, 7, 11, —] |
| 4 | — | — |

Process 2 hears the old state of 0 and process 3 hears that of 1. Both rows contain the survivor labels 7 and 11. The diagonal entry comes from local memory.

#### step

The surviving receivers read from the same old snapshot. Each gets its old label and its own sender-indexed view.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L46)

```lean
def step (S : Simplex n V) (s : Schedule n) (g : PartialSends n) (t : Nat) : Output n V :=
  fun p => if live s (t+1) p then (S p).map fun a => (a, received S s g t p) else none
```

#### image_of_reachable

The identities lost between boundaries are exactly the new crashes. A surviving sender contributes its label to every row, including its own.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L80)

```lean
/-- A single wire execution supplies all the view inclusions simultaneously. -/
theorem image_of_reachable {ℓ : Nat} {S : Simplex n V} {Q : Output n V}
    (run : Reachable ℓ S Q) : Image ℓ S Q := by
  obtain ⟨t, s, g, old, budget, rfl⟩ := run
  have member {u : Fin n} {a : V} (h : survivors (step S s g t) u = some a) :
      live s (t+1) u = true ∧ S u = some a := by
    rw [survivor_step] at h
    split at h
    · exact ⟨by assumption, h⟩
    · contradiction
  have sub : Face (survivors (step S s g t)) S := fun _ _ h => (member h).2
  refine ⟨sub, ?_, ?_⟩
  · rwa [crashes_eq_difference S s g t old, Finset.card_sdiff_of_subset sub.ids_subset] at budget
  · intro p a W hp
    unfold step at hp
    split at hp <;> simp_all only [Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq]
    obtain ⟨_, _, _, rfl⟩ := hp
    constructor
    · intro u b hu
      obtain ⟨alive, label⟩ := member hu
      by_cases self : u = p
      · subst u
        simp [received, label]
      · simp [received, SparseStopping.emitted_of_survives s g t u p alive self, label]
    · intro u b hu
      unfold received at hu
      split at hu
      · exact hu
      · contradiction
```

#### viewFragment

For a crashing sender u and surviving receiver p, select u→p when the requested row of p contains u. Choices on different ports are independent.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L128)

```lean
/-- One fragment for all receivers. A newly crashing sender u selects port p
exactly when the requested view at p contains u. -/
def viewFragment (Q : Output n V) : PartialSends n := fun _ u p =>
  ((Q p).bind fun row => row.2 u).isSome
```

#### reachable_of_image

Survivors send to every peer. For a crashed sender, the constructed fragment supplies exactly the requested entries. The view bounds determine their labels.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L133)

```lean
theorem reachable_of_image {ℓ : Nat} {S : Simplex n V} {Q : Output n V}
    (h : Image ℓ S Q) : Reachable ℓ S Q := by
  let after := fun p => (Q p).isSome
  let s := roundSchedule S after
  let g := viewFragment Q
  have old (p) := (roundSchedule_before S after p).symm
  have exactStep : step S s g 1 = Q := by
    funext p
    cases hp : Q p with
    | none => simp [step, s, roundSchedule_after, after, hp]
    | some row =>
      obtain ⟨a, W⟩ := row
      have own : survivors Q p = some a := by simp [survivors, hp]
      have label := h.face p a own
      obtain ⟨lower, upper⟩ := h.views p a W hp
      suffices view : received S s g 1 p = W by
        have alive : live s 2 p = true := by simp [s, roundSchedule_after, after, hp, label]
        simp [step, alive, label, view]
      funext u
      by_cases self : u = p
      · subst u
        simp [received, label, lower p a own]
      · cases hu : Q u with
        | some row =>
          have member : survivors Q u = some row.1 := by simp [survivors, hu]
          simp [received, s, roundSchedule_emitted, after, self, hu, h.face u _ member,
            lower u _ member]
        | none =>
          cases hw : W u with
          | none => simp [received, s, roundSchedule_emitted, self, after, g, viewFragment, hu, hp, hw]
          | some b => simp [received, s, roundSchedule_emitted, self, after, g, viewFragment,
                            hu, hp, hw, upper u b hw]
  refine ⟨1, s, g, old, ?_, exactStep⟩
  rw [crashes_eq_difference S s g 1 old, exactStep, Finset.card_sdiff_of_subset h.face.ids_subset]
  exact h.budget
```

#### reachable_iff_image

A full successor is reachable exactly when its common survivor face and every requested row satisfy the three image conditions.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L169)

```lean
theorem reachable_iff_image {ℓ : Nat} {S : Simplex n V} {Q : Output n V} :
    Reachable ℓ S Q ↔ Image ℓ S Q := ⟨image_of_reachable, reachable_of_image⟩
```

#### budget_mono

Reuse the entire schedule witness. Its original number of crashes fits every larger allowance.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L172)

```lean
/-- HRT Lemma 1(1). The same schedule still fits a larger budget. -/
theorem budget_mono {ℓ m : Nat} {S : Simplex n V} {Q : Output n V}
    (le : ℓ ≤ m) (h : Reachable ℓ S Q) : Reachable m S Q := by
  obtain ⟨t, s, g, old, budget, out⟩ := h
  exact ⟨t, s, g, old, budget.trans le, out⟩
```

#### extend_predecessor

Each vertex added to a parent can crash before sending. This preserves all output rows and adds one unit of budget per extra vertex.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L178)

```lean
/-- HRT Lemma 1(2). Crash all the added vertices before they send. -/
theorem extend_predecessor {ℓ : Nat} {S T : Simplex n V} {Q : Output n V}
    (sub : Face S T) (run : Reachable ℓ S Q) :
    Reachable (ℓ + ((ids T).card - (ids S).card)) T Q := by
  have h := image_of_reachable run
  apply reachable_of_image
  refine ⟨h.face.trans sub, ?_, ?_⟩
  · have faceSize := h.face.card_le
    have parentSize := sub.card_le
    have spent := h.budget
    omega
  · intro p a W hp
    obtain ⟨lo, hi⟩ := h.views p a W hp
    exact ⟨lo, hi.trans sub⟩
```

#### common_successor_iff

A parent attaining the maximum loss c leaves only ℓ−c crashes inside the common face. In the reverse direction each parent adds back at most c crashes.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L218)

```lean
/-- HRT Lemma 1(3), for any inhabited finite index family. Q denotes the
whole successor. Its survivor face F and all its views must fit every parent.
The loss from S i to F splits at the common face. -/
theorem common_successor_iff (S : ι → Simplex n V) (i₀ : ι) (ℓ : Nat) (Q : Output n V)
    (enough : codimension S i₀ ≤ ℓ) :
    (∀ i, Reachable ℓ (S i) Q) ↔ Reachable (ℓ - codimension S i₀) (intersection S i₀) Q := by
  let I := intersection S i₀
  let F := survivors Q
  have parent (i) : Face I (S i) := fun p a ha => (intersection_some_iff S i₀ p a).mp ha i
  constructor
  · intro runs
    have h (i) := image_of_reachable (runs i)
    have sub : Face F I := (face_intersection_iff S i₀ F).mpr fun i => (h i).face
    apply reachable_of_image
    refine ⟨sub, ?_, ?_⟩
    · -- Take a parent attaining the largest loss. The deletions down to F
      -- consist of its losses down to I followed by the losses inside I.
      obtain ⟨j, _, largest⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
        (fun i => (ids (S i)).card - (ids I).card)
      change codimension S i₀ = (ids (S j)).card - (ids I).card at largest
      have parentSize := (parent j).card_le
      have faceSize := sub.card_le
      have spent : (ids (S j)).card - (ids F).card ≤ ℓ := (h j).budget
      change (ids I).card - (ids F).card ≤ _
      omega
    · intro p a W hp
      exact ⟨((h i₀).views p a W hp).1, (face_intersection_iff S i₀ W).mpr
        fun i => ((h i).views p a W hp).2⟩
  · intro run i
    have cost : (ids (S i)).card - (ids I).card ≤ codimension S i₀ :=
      Finset.le_sup (f := fun j => (ids (S j)).card - (ids I).card) (Finset.mem_univ i)
    exact budget_mono (by omega) (extend_predecessor (parent i) run)
```

#### zero_locality

A named process with the same input initializes to the same state and produces the same immediate decision in both executions.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L275)

```lean
/-- At boundary zero a given identity can distinguish only its own input. -/
theorem zero_locality (e e' : Execution n V) (p : Fin n) (same : e.input p = e'.input p) :
    event completeNetwork P e 0 p = event completeNetwork P e' 0 p := by
  simp [GraphStopping.event, StoppingRounds.live_zero, GraphStopping.stoppingState_zero, same]
```

#### immediate_eq_input

Give every process the deciding observer’s private input. Locality preserves its decision, and validity in that unanimous run determines its value.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L280)

```lean
/-- Compare the decision with one in the unanimous, failure-free run on the
observer's input. Validity there forces the reported label. -/
theorem immediate_eq_input (safe : SetAgreementSafety P f k) (e : Execution n V)
    (p : Fin n) (b : V) (decision : event completeNetwork P e 0 p = some b) : b = e.input p := by
  let unanimous := faultFree fun _ : Fin n => e.input p
  rw [zero_locality P e unanimous p rfl] at decision
  obtain ⟨q, origin⟩ := safe.validity unanimous (faultFree_budget _) 0 p b decision
  exact origin.symm
```

#### zero_round_lower_bound

Place distinct values at k+1 different identities. If every process decides at zero, the agreement count is at least k+1.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L289)

```lean
/-- Assign k+1 distinct labels to k+1 named processes. If everyone decided
at zero, those processes would witness k+1 different decision values. -/
theorem zero_round_lower_bound (safe : SetAgreementSafety P f k) (room : k+1 ≤ n)
    (labels : Fin (k+1) ↪ V) :
    ∃ (x : Fin n → V) (p : Fin n), event completeNetwork P (faultFree x) 0 p = none := by
  classical
  let x (p : Fin n) := if h : p.val < k+1 then labels ⟨p.val, h⟩ else labels 0
  by_contra! allDecide
  let B := Finset.univ.map labels
  have witnessed (b) (hb : b ∈ B) : ∃ t p, event completeNetwork P (faultFree x) t p = some b := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    let p := Fin.castLE room i
    have input : x p = labels i := dite_eq_left i.isLt
    cases d : event completeNetwork P (faultFree x) 0 p with
    | none => exact (allDecide x p d).elim
    | some a =>
      have own := immediate_eq_input P safe (faultFree x) p a d
      exact ⟨0, p, d.trans (congrArg some (own.trans input))⟩
  have bound := safe.agreement (faultFree x) (faultFree_budget x) B witnessed
  simp [B] at bound
```

#### lower_bound_of_lt

The failure-free witness is undecided through ⌊f/k⌋, which equals zero. FloodMin’s deadline on these parameters is one round.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L310)

```lean
/-- Under the chapter population and input hypotheses, f < k makes the
target boundary zero. The witness never stops and has no decision through
that boundary. FloodMin's deadline on these parameters is exactly one. -/
theorem lower_bound_of_lt (safe : SetAgreementSafety P f k) (small : f < k)
    (room : f+k+1 ≤ n) (labels : Fin (k+1) ↪ V) :
    FloodMin.rounds f k = 1 ∧ ∃ (e : Execution n V) (p : Fin n),
      (∀ q, e.stop q = none) ∧ (StoppingRounds.stopped e.stop).length ≤ f ∧
      ∀ t ≤ f/k, event completeNetwork P e t p = none := by
  obtain ⟨x, p, undecided⟩ := zero_round_lower_bound P safe (by omega) labels
  have div := Nat.div_eq_of_lt small
  refine ⟨by simp [FloodMin.rounds, div], faultFree x, p, fun _ => rfl, faultFree_budget x, ?_⟩
  intro t ht
  have : t = 0 := by omega
  simpa [this] using undecided
```

<a id="set-agreement-decisions"></a>

## §7.1.3 · First decisions · What do processes 1 and 2 remember after the crash?

Start with inputs [3,5,7], stops [0,null,null] and fragments [2,0,0]. A null stop means the process survives forever. Bit 3u+q selects a crash send from u to q, so process 0 sends to 1 and misses 2. Initialize s to the input. Sender u is silent to q when (s+u+2q+t) mod 4 = 0 and otherwise sends (s+3u+5q+t) mod 17. The new state is (2s+q+t+Σ(u+1)(m+1)) mod 23, summing the actual messages m in their sender slots, including the local port. Process q reports (s+t) mod 7 when (q+t) mod 3 = 0. A dash marks an absent event.

| Boundary | Process | State | Event | Earliest event |
| --- | --- | --- | --- | --- |
| 0 | 1 | 5 | — | — |
| 0 | 2 | 7 | — | — |
| 1 | 1 | 3 | — | — |
| 1 | 2 | 18 | 5 | 5 |
| 2 | 1 | 7 | 2 | 2 |
| 2 | 2 | 1 | — | 5 |
| 3 | 1 | 16 | — | 2 |
| 3 | 2 | 4 | — | 5 |

At boundary 3 neither process reports a decision. The two local histories still recover their earlier values, 2 and 5.

#### histories

Iterate the full-information step with a fixed schedule and fixed fragments. Missing rows mark processes that have stopped.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L25)

```lean
/-- All rows use the same inputs, schedule and directed crash fragments. -/
def histories (e : Execution n V) : (t : Nat) → Simplex n (History n V t)
  | 0 => fun q => some (e.input q)
  | t+1 => step (histories e t) e.stop e.fragment t
```

#### decode_state_eq

Induction on depth identifies each reconstructed sender slot with the physical inbox, including the receiver’s local self port and a sender’s last partial transmission.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L76)

```lean
/-- Replay the real local update on every survivor, including the final sends
of processes which disappear at the new boundary. -/
theorem decode_state_eq (P : Protocol n V X M) (e : Execution n V) (t : Nat) (q : Fin n)
    (h : History n V t) (row : histories e t q = some h) :
    decodeState P t q h = stoppingState completeNetwork P e t q := by
  induction t generalizing q with
  | zero =>
    change some (e.input q) = some h at row
    cases row
    rfl
  | succ t ih =>
    unfold histories step at row
    split at row
    · rename_i alive
      obtain ⟨old, oldRow, rfl⟩ := Option.map_eq_some_iff.mp row
      rw [GraphStopping.stoppingState_succ, ite_eq_left alive]
      simp only [decodeState, ih q old oldRow]
      congr 1
      funext u
      rw [GraphStopping.stoppingInbox_eq]
      by_cases self : u = q
      · subst u
        simp [received, oldRow, ih q old oldRow]
      · rw [ite_eq_right self, GraphStopping.arrival_eq]
        cases wire : emitted e.stop e.fragment t u q with
        | false => simp [received, completeNetwork, self, wire]
        | true =>
          have present := (histories_domain e t u).trans (emitted_live e wire)
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp present
          simp [received, completeNetwork, self, wire, hs, ih u s hs]
    · contradiction
```

#### decode_event_eq

A present row identifies a live observer. Applying its decision function to equal states gives the same event.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L108)

```lean
theorem decode_event_eq (P : Protocol n V X M) (e : Execution n V) (t : Nat) (q : Fin n)
    (h : History n V t) (row : histories e t q = some h) :
    decodeEvent P t q h = event completeNetwork P e t q := by
  have alive := (histories_domain e t q).symm.trans (Option.isSome_iff_exists.mpr ⟨h, row⟩)
  simp [decodeEvent, GraphStopping.event, alive, decode_state_eq P e t q h row]
```

#### decode_seen_eq

The decoded value agrees with GraphStopping.seen, which scans actual events from boundary zero through r, even when the protocol changes its output.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L114)

```lean
theorem decode_seen_eq (P : Protocol n V X M) (e : Execution n V) (t : Nat) (q : Fin n)
    (h : History n V t) (row : histories e t q = some h) :
    decodeSeen P t q h = seen completeNetwork P e t q := by
  induction t with
  | zero => simpa [decodeSeen, GraphStopping.seen] using decode_event_eq P e 0 q h row
  | succ t ih =>
    have current := decode_event_eq P e (t+1) q h row
    unfold histories step at row
    split at row
    · obtain ⟨old, oldRow, rfl⟩ := Option.map_eq_some_iff.mp row
      change (decodeSeen P t q old).or _ = _
      rw [current, ih old oldRow]
      simp only [GraphStopping.seen, List.range_succ (n := t+1), List.findSome?_append,
        List.findSome?_cons, List.findSome?_nil]
      cases event completeNetwork P e (t+1) q <;> rfl
    · contradiction
```

#### FaceChains

Every cell has as many vertices as its palette face has colors. Singleton chains have odd size. On larger faces the boundary equals the sum of the side chains after pairs cancel.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L150)

```lean
/-- Finite chains on the nonempty palette faces. The two extra multisets
record pairs canceled on either side of a boundary equation over F₂. -/
structure FaceChains (I U : Type*) [DecidableEq I] [DecidableEq U] where
  cells : Finset I → Finset (Finset U)
  dimension : ∀ A, A.Nonempty → ∀ C ∈ cells A, C.card = A.card
  augmentation : ∀ a, (cells {a}).card % 2 = 1
  incidence : ∀ A, 1 < A.card → ∃ L R : Multiset (Finset U),
    boundary (cells A) + (L + L) = (∑ a ∈ A, (cells (A.erase a)).val) + (R + R)
```

#### CarrierChains

Its named histories occur together at r at distinct processes. All n inputs, including those of unheard processes, come from the cell’s palette face.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L310)

```lean
/-- Abstract finite cells with actual named histories at depth r. Each cell
has distinct identities and a single admissible execution witnessing both
its rows and the face restriction on *every* input, including unheard inputs. -/
structure CarrierChains (U : Type*) [DecidableEq U] (n f k r : Nat) {V : Type w}
    (labels : Fin (k+1) ↪ V) extends FaceChains (Fin (k+1)) U where
  vertex : U → Fin n × History n V r
  distinct : ∀ A, A.Nonempty → ∀ C ∈ cells A, Set.InjOn (fun v => (vertex v).1) C
  realize : ∀ A, A.Nonempty → ∀ C ∈ cells A, ∃ e : Execution n V,
    (stopped e.stop).length ≤ f ∧ (∀ q, ∃ i ∈ A, e.input q = labels i) ∧
    ∀ v ∈ C, histories e r (vertex v).1 = some (vertex v).2
```

#### facet_parity

Count deletions leaving exactly A without a. A cell covering A contributes one. A cell missing a but covering all other colors contributes two, from its duplicated color.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L169)

```lean
/-- Count the facets missing just the distinguished color. A full cell
contributes one. In a nonfull cell any successful deletion exposes an
injectively colored facet. The other copy of the deleted color gives the
only other successful deletion. -/
theorem facet_parity (c : U → I) (C : Finset U) (A : Finset I) (a : I) (ha : a ∈ A)
    (size : C.card = A.card) (carried : C.image c ⊆ A) :
    (C.filter (fun v => (C.erase v).image c = A.erase a)).card % 2 =
      if C.image c = A then 1 else 0 := by
  let good := fun v => (C.erase v).image c = A.erase a
  change (C.filter good).card % 2 = _
  by_cases full : C.image c = A
  · have inj : Set.InjOn c C := Finset.card_image_iff.mp (full ▸ size.symm)
    obtain ⟨v, hv, cv⟩ := Finset.mem_image.mp (full ▸ ha : a ∈ C.image c)
    have only : C.filter good = {v} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hit⟩
        change (C.erase u).image c = A.erase a at hit
        rw [image_erase_injOn c C u hu inj, full] at hit
        have cu : c u ∈ A := carried (Finset.mem_image_of_mem c hu)
        exact inj hu hv (((A.erase_inj cu).mp hit).trans cv.symm)
      · rintro rfl
        exact ⟨hv, by simp [good, image_erase_injOn c C u hv inj, full, cv]⟩
    simp [full, only]
  · rw [ite_eq_right full]
    by_cases empty : C.filter good = ∅
    · simp [empty]
    obtain ⟨v, hv'⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hv, hit⟩ := Finset.mem_filter.mp hv'
    let D := C.erase v
    have imageD : D.image c = A.erase a := hit
    have inj : Set.InjOn c D := Finset.card_image_iff.mp (by
      rw [imageD, Finset.card_erase_of_mem ha]
      simp [D, Finset.card_erase_of_mem hv, size])
    have restore : insert v D = C := Finset.insert_erase hv
    have imageC : C.image c = insert (c v) (A.erase a) := by
      conv_lhs => rw [← restore, Finset.image_insert, imageD]
    have neq : c v ≠ a := fun eq => full (by rw [imageC, eq, Finset.insert_erase ha])
    have mem : c v ∈ D.image c := imageD ▸ Finset.mem_erase.mpr
      ⟨neq, carried (Finset.mem_image_of_mem c hv)⟩
    obtain ⟨w, hw, same⟩ := Finset.mem_image.mp mem
    have wv : w ≠ v := (Finset.mem_erase.mp hw).1
    have criterion (u : U) (hu : u ∈ D) : good u ↔ u = w := by
      have uv := (Finset.mem_erase.mp hu).1
      change (C.erase u).image c = A.erase a ↔ _
      rw [← imageD, ← restore, Finset.erase_insert_of_ne uv.symm, Finset.image_insert,
        image_erase_injOn c D u hu inj]
      have cu := Finset.mem_image_of_mem c hu
      constructor
      · intro eq
        have hmem := eq.symm ▸ cu
        have eqc : c u = c v := by simpa using hmem
        exact inj hu hw (eqc.trans same.symm)
      · rintro rfl
        rw [← same, Finset.insert_erase cu]
    have two : C.filter good = {v, w} := by
      ext u
      by_cases eq : u = v
      · subst u
        simp [hv, hit]
      · have hu : u ∈ C ↔ u ∈ D := by simp [D, eq]
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, eq, false_or, hu]
        exact ⟨fun ⟨mem, h⟩ => (criterion u mem).mp h, fun h => h ▸ ⟨hw, (criterion w hw).mpr rfl⟩⟩
    simp [two, Ne.symm wv]
```

#### boundary_count

Counting a chosen collection of facets on each side of the incidence equation preserves its parity.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L235)

```lean
/-- Test an incidence equation against any collection of codimension-one faces. -/
theorem boundary_count (K : FaceChains I U) (A : Finset I) (many : 1 < A.card)
    (F : Finset U → Prop) [DecidablePred F] :
    (∑ C ∈ K.cells A, (C.filter (fun v => F (C.erase v))).card) % 2 =
    (∑ a ∈ A, ((K.cells (A.erase a)).filter F).card) % 2 := by
  let count : Multiset (Finset U) →+ Nat :=
    ⟨⟨Multiset.countP F, Multiset.countP_zero _⟩, Multiset.countP_add F⟩
  obtain ⟨L, R, incidence⟩ := K.incidence A many
  have balance := congrArg count incidence
  simp only [boundary, map_add, map_sum] at balance
  have left (C : Finset U) : count (C.val.map C.erase) = (C.filter (fun v => F (C.erase v))).card :=
    Multiset.countP_map ..
  have right (S : Finset (Finset U)) : count S.val = (S.filter F).card :=
    Multiset.countP_eq_card_filter ..
  simp only [left, right] at balance
  omega
```

#### sperner_parity

Induct from singleton augmentation. When counting facets with all colors except a, only the side omitting a can contribute.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L252)

```lean
/-- A carried coloring has odd full-image count on every nonempty palette face. -/
theorem sperner_parity (K : FaceChains I U) (c : U → I)
    (carried : ∀ A, A.Nonempty → ∀ C ∈ K.cells A, C.image c ⊆ A)
    (A : Finset I) (hne : A.Nonempty) :
    ((K.cells A).filter (fun C => C.image c = A)).card % 2 = 1 := by
  induction A using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    by_cases hs : S.Nonempty
    · let A := insert a S
      have haA : a ∈ A := Finset.mem_insert_self ..
      have erase : A.erase a = S := Finset.erase_insert ha
      have many : 1 < A.card := by simpa [A, Finset.card_insert_of_notMem ha] using hs.card_pos
      let F := fun D : Finset U => D.image c = S
      have left : (∑ C ∈ K.cells A, (C.filter (fun v => F (C.erase v))).card) % 2 =
          ((K.cells A).filter (fun C => C.image c = A)).card % 2 := by
        rw [Finset.sum_nat_mod]
        have localCount (C) (hC : C ∈ K.cells A) :=
          facet_parity c C A a haA (K.dimension A hne C hC) (carried A hne C hC)
        simp only [erase] at localCount
        rw [Finset.sum_congr rfl localCount, Finset.sum_boole]
        rfl
      have right : (∑ b ∈ A, ((K.cells (A.erase b)).filter F).card) =
          ((K.cells S).filter F).card := by
        rw [Finset.sum_eq_single a, erase]
        · intro b hb ne
          have bS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left ne
          apply Finset.card_eq_zero.mpr
          apply Finset.filter_eq_empty_iff.mpr
          intro D hD hit
          have sub := carried (A.erase b) ⟨a, Finset.mem_erase.mpr ⟨ne.symm, haA⟩⟩ D hD
          exact (Finset.notMem_erase b A) (sub (hit.symm ▸ bS))
        · exact fun absent => (absent haA).elim
      rw [← left, boundary_count K A many F, right]
      exact ih hs
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      change ((K.cells {a}).filter (fun C => C.image c = {a})).card % 2 = 1
      have single : ({a} : Finset I).Nonempty := Finset.singleton_nonempty a
      rw [Finset.filter_true_of_mem]
      · exact K.augmentation a
      · intro C hC
        have ⟨u, hu⟩ : C.Nonempty := Finset.card_pos.mp (by rw [K.dimension _ single C hC]; simp)
        have sub := carried _ single C hC
        have mem := Finset.mem_image_of_mem c hu
        have eq := Finset.mem_singleton.mp (sub mem)
        exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (eq ▸ mem))
```

#### sperner_cell

The odd count on the full palette supplies a member of that chain whose color image is the whole palette.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L299)

```lean
/-- In particular an actual member of the top chain uses every palette index. -/
theorem sperner_cell [Fintype I] [Nonempty I] (K : FaceChains I U) (c : U → I)
    (carried : ∀ A, A.Nonempty → ∀ C ∈ K.cells A, C.image c ⊆ A) :
    ∃ C ∈ K.cells Finset.univ, C.image c = Finset.univ := by
  have odd := sperner_parity K c carried Finset.univ Finset.univ_nonempty
  have pos : 0 < ((K.cells Finset.univ).filter (fun C => C.image c = Finset.univ)).card := by omega
  obtain ⟨C, hC⟩ := Finset.card_pos.mp pos
  exact ⟨C, Finset.mem_filter.mp hC⟩
```

#### cutoff_prefix

One extension retains the inputs, cancels stops at or after r, preserves every observer’s first event through r and can only reduce the total number of stops.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L131)

```lean
/-- One cutoff freezes the entire prefix. All its live observers become
permanent together, preserving all inputs and each earliest event through r. -/
theorem cutoff_prefix (P : Protocol n V X M) (e : Execution n V) (r : Nat) :
    (extend e r).input = e.input ∧ (stopped (extend e r).stop).length ≤ (stopped e.stop).length ∧
    (∀ p, (extend e r).stop p = none ↔ live e.stop r p = true) ∧
    ∀ p, seen completeNetwork P (extend e r) r p = seen completeNetwork P e r p := by
  let rounds : StoppingRounds.Execution n := ⟨fun _ => false, e.stop, e.fragment⟩
  exact ⟨rfl, StoppingPrefix.extend_fault_count_le rounds r, StoppingPrefix.extend_survivor_iff rounds r,
    GraphStopping.seen_extend completeNetwork P e r r le_rfl⟩
```

#### decision_obstruction

If every permanent survivor decided by r, replay would color every carried cell. One top-cell execution would then have k+1 distinct actual decision values, contradicting agreement.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L321)

```lean
/-- A carried family at any boundary forces an admissible execution with a
permanent survivor still undecided through that boundary. The family and its
palette are fixed before testing the protocol. -/
theorem decision_obstruction {U : Type*} [DecidableEq U] {r : Nat} (labels : Fin (k+1) ↪ V)
    (K : CarrierChains U n f k r labels) (P : Protocol n V X M) (safe : SetAgreementSafety P f k) :
    ∃ (e : Execution n V) (p : Fin n), (stopped e.stop).length ≤ f ∧ e.stop p = none ∧
      ∀ t ≤ r, event completeNetwork P e t p = none := by
  classical
  by_contra noWitness
  have decided (e : Execution n V) (budget : (stopped e.stop).length ≤ f) (p) (perm : e.stop p = none) :
      ∃ b, seen completeNetwork P e r p = some b := by
    cases h : seen completeNetwork P e r p with
    | some b => exact ⟨b, rfl⟩
    | none =>
      apply False.elim (noWitness ⟨e, p, budget, perm, ?_⟩)
      exact fun t ht => List.findSome?_eq_none_iff.mp h t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  let output (v : U) := decodeSeen P r (K.vertex v).1 (K.vertex v).2
  let color (v : U) : Fin (k+1) :=
    if h : ∃ i, output v = some (labels i) then h.choose else 0
  have index (v : U) (i) (hi : output v = some (labels i)) : color v = i := by
    have ex : ∃ j, output v = some (labels j) := ⟨i, hi⟩
    exact labels.injective (Option.some.inj (by simpa [color, ex] using ex.choose_spec.symm.trans hi))
  have joint (A) (hne : A.Nonempty) (C) (hC : C ∈ K.cells A) : ∃ e : Execution n V,
      (stopped e.stop).length ≤ f ∧ ∀ v ∈ C, color v ∈ A ∧
        ∃ t ≤ r, event completeNetwork P e t (K.vertex v).1 = some (labels (color v)) := by
    obtain ⟨e, budget, inputs, rows⟩ := K.realize A hne C hC
    obtain ⟨_, fewer, permanent, preserved⟩ := cutoff_prefix P e r
    refine ⟨e, budget, ?_⟩
    intro v hv
    let p := (K.vertex v).1
    have row := rows v hv
    have alive := (histories_domain e r p).symm.trans (Option.isSome_iff_exists.mpr ⟨_, row⟩)
    obtain ⟨b, first⟩ := decided (extend e r) (fewer.trans budget) p ((permanent p).mpr alive)
    have original := (preserved p).symm.trans first
    obtain ⟨t, ht, obs⟩ := GraphStopping.seen_witness completeNetwork P e r p original
    obtain ⟨q, origin⟩ := safe.validity e budget t p b obs
    obtain ⟨i, hi, input⟩ := inputs q
    have bi := origin.symm.trans input
    have value := (decode_seen_eq P e r p _ row).trans original
    rw [index v i (value.trans (congrArg some bi))]
    exact ⟨hi, t, ht, obs.trans (congrArg some bi)⟩
  obtain ⟨C, hC, full⟩ := sperner_cell K.toFaceChains color fun A hne C hC => by
    obtain ⟨_, _, witness⟩ := joint A hne C hC
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact (witness v hv).1
  obtain ⟨e, budget, witness⟩ := joint Finset.univ Finset.univ_nonempty C hC
  have bound := safe.agreement e budget (Finset.univ.map labels) fun b hb => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp (full ▸ Finset.mem_univ i : i ∈ C.image color)
    obtain ⟨t, _, obs⟩ := (witness v hv).2
    exact ⟨t, (K.vertex v).1, eq ▸ obs⟩
  simp at bound
```

<a id="crash-complex-fillings"></a>

## §7.1.3 · One-round fillings · How does a third survivor fill a square of possible receipts?

Process 0 can crash while sending. Processes 1 and 2 each have two possible views, according to whether 0 reaches them. Their four possible joint views give the four edges of a square. With four processes, fix the view of survivor 3 to omit 0. Each edge and that fixed vertex occur together in a run. The four resulting triangles fill the square: their edges incident to vertex 3 occur twice and cancel. With just three processes, a triangle needs all three to survive. Its vertices all have full views. That one triangle cannot fill the square.

| Processes | Vertices | Edges | Triangles | Tetrahedra |
| --- | --- | --- | --- | --- |
| 3 | 9 | 12 | 1 | 0 |
| 4 | 16 | 42 | 32 | 1 |

Distinct nonempty faces over all full outcomes with at most one new crash and every process initially present.

#### reachable_iff_code

Each legal code is realized by a directed stopping round. Every reachable result has such a code, even with repeated or infinitely many possible old labels.

[Lean source](../DistributedAlgorithms/CrashComplexCodes.lean#L137)

```lean
theorem reachable_iff_code {S : Simplex n V} {Q} :
    Reachable ℓ S Q ↔ ∃ c ∈ codes (ids S) ℓ, interpret S c = Q := by
  exact ⟨fun r => ⟨_, mem_codes.mpr (encode_reachable r).1, (encode_reachable r).2⟩,
    fun ⟨_, hc, eq⟩ => eq ▸ reachable_interpret (mem_codes.mp hc)⟩
```

#### Supported

A cell contains named rows drawn from a single reachable output. Additional survivors may be omitted.

[Lean source](../DistributedAlgorithms/CrashComplexFillings.lean#L81)

```lean
/-- Literal support by a single full output, with no cost for omitted vertices. -/
def Supported (ℓ : Nat) (S : Simplex n V) (D : Finset (Vertex n V)) : Prop :=
  ∃ Q, Reachable ℓ S Q ∧ D ⊆ rows Q
```

#### earlier_update

Legal rows can be changed to give a strictly earlier outcome. Its rank uses the number of missing processes followed by the total number of missing receipts.

[Lean source](../DistributedAlgorithms/CrashComplexOrder.lean#L47)

```lean
/-- At a single receiver either replace an unmatched, nonfull view,
or reinstate a sender whose messages were already heard by everyone. -/
theorem earlier_update {a b : Code n} (ha : Legal P ℓ a) (hb : Legal P ℓ b)
    (ne : a ≠ b) (order : rank P a ≤ rank P b) :
    ∃ p, a p ≠ b p ∧ Legal P ℓ (Function.update b p (some P)) ∧
      rank P (Function.update b p (some P)) < rank P b := by
  classical
  -- An absent row of a differs from every live row of b at that receiver.
  by_cases repair : ∃ p W, b p = some W ∧ a p ≠ b p ∧ W ≠ P
  · obtain ⟨p,W,row,diff,small⟩ := repair
    have live := mem_ids.mpr ⟨W,row⟩
    refine ⟨p, diff, legal_update hb (hb.sub live)
      (fun _ _ _ h => (hb.view _ _ h).1 live), ?_⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    right
    constructor
    · simp [ids_update, live]
    · dsimp only [Prod.snd]
      apply Finset.sum_lt_sum
      · intro q _
        by_cases eq : q = p <;> simp [Function.update, eq, omissions]
      · exact ⟨p, Finset.mem_univ _, by simpa [row, omissions] using loss_pos (hb.view _ _ row).2 small⟩
  have full (p W) (row : b p = some W) (diff : a p ≠ b p) : W = P := by
    by_contra h
    exact repair ⟨p,W,row,diff,h⟩
  have ord := Prod.Lex.toLex_le_toLex'.mp order
  change P.card - (ids a).card ≤ P.card - (ids b).card ∧ _ at ord
  have ca := Finset.card_le_card ha.sub
  have cb := Finset.card_le_card hb.sub
  -- Once all unmatched rows are full, equal domains would reverse the omissions order.
  by_cases domains : ids a = ids b
  · exfalso
    have le := ord.2 (by simp [domains])
    have strict (p) (diff : a p ≠ b p) : omissions P (b p) < omissions P (a p) := by
      cases ar : a p with
      | none =>
        have dead : p ∉ ids b := domains ▸ (by simp [mem_ids, ar] : p ∉ ids a)
        cases br : b p with
        | none => exact (diff (ar.trans br.symm)).elim
        | some W => exact (dead (mem_ids.mpr ⟨W,br⟩)).elim
      | some W =>
        obtain ⟨T, br⟩ := mem_ids.mp (domains ▸ mem_ids.mpr ⟨W, ar⟩ : p ∈ ids b)
        have eq := full _ _ br diff
        have small : W ≠ P := fun h => diff (by rw [ar, br, h, eq])
        simpa [br, ar, eq, omissions] using loss_pos (ha.view _ _ ar).2 small
    have gt : (∑ p, omissions P (b p)) < ∑ p, omissions P (a p) := by
      apply Finset.sum_lt_sum
      · intro p _
        by_cases h : a p = b p
        · rw [h]
        · exact (strict p h).le
      · obtain ⟨p, hp⟩ := Function.ne_iff.mp ne
        exact ⟨p, Finset.mem_univ _, strict _ hp⟩
    exact gt.not_ge le
  · have notSub : ¬ ids a ⊆ ids b := fun h =>
      domains (Finset.eq_of_subset_of_card_le h (by omega))
    obtain ⟨p, alive, dead⟩ := Finset.not_subset.mp notSub
    have row : b p = none := by
      cases h : b p with
      | none => rfl
      | some W => exact (dead (mem_ids.mpr ⟨W,h⟩)).elim
    obtain ⟨W, ar⟩ := mem_ids.mp alive
    refine ⟨p, by simp [ar, row], legal_update hb (ha.sub alive) ?_, ?_⟩
    · intro q W _ br
      by_cases same : a q = b q
      · exact (ha.view q W (same.trans br)).1 alive
      · exact full q W br same ▸ ha.sub alive
    · apply Prod.Lex.toLex_lt_toLex.mpr
      left
      change P.card - (ids _).card < P.card - (ids b).card
      rw [ids_update, Finset.card_insert_of_notMem dead]
      have lt : (ids b).card < P.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_of_subset hb.sub |>.mpr ⟨p, ha.sub alive, dead⟩
      omega
```

#### earlier_output

An earlier outcome covers the intersection and contains all but at most one vertex of the simplex being attached. The preserved rows include their actual labels.

[Lean source](../DistributedAlgorithms/CrashComplexFillings.lean#L54)

```lean
/-- Every intersection with an earlier output is covered by a shared ridge
or a whole simplex. The witness strictly improves the rank even for a tie. -/
theorem earlier_output {S : Simplex n V} {a b : Code n}
    (ha : Legal (ids S) ℓ a) (hb : Legal (ids S) ℓ b) (ne : a ≠ b)
    (order : rank (ids S) a ≤ rank (ids S) b) :
    ∃ c ∈ codes (ids S) ℓ, rank (ids S) c < rank (ids S) b ∧
      facet S a ∩ facet S b ⊆ facet S b ∩ facet S c ∧
      (facet S b \ facet S c).card ≤ 1 := by
  obtain ⟨p, diff, legal, better⟩ := earlier_update ha hb ne order
  let c := Function.update b p (some (ids S))
  have keep (r : Vertex n V) (hr : r ∈ facet S b) (other : r.1 ≠ p) : r ∈ facet S c := by
    obtain ⟨q,t⟩ := r
    apply mem_rows.mpr
    simpa [c, interpret, Function.update_of_ne other] using mem_rows.mp hr
  refine ⟨c, mem_codes.mpr legal, better, ?_, ?_⟩
  · intro r hr
    obtain ⟨ra,rb⟩ := Finset.mem_inter.mp hr
    refine Finset.mem_inter.mpr ⟨rb, keep r rb ?_⟩
    rintro rfl
    exact diff ((code_at ha ra).trans (code_at hb rb).symm)
  · apply Finset.card_le_one.mpr
    have loc (r) (h : r ∈ facet S b \ facet S c) : r.1 = p :=
      by_contra fun other => (Finset.mem_sdiff.mp h).2 (keep r (Finset.mem_sdiff.mp h).1 other)
    intro r hr t ht
    exact same_receiver (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp ht).1
      ((loc r hr).trans (loc t ht).symm)
```

#### vertex_cycle_iff_even

The empty face appears once per selected vertex. A chain of vertices is a cycle exactly when its support size is even.

[Lean source](../DistributedAlgorithms/CrashComplexChains.lean#L93)

```lean
/-- Augmentation makes a finite vertex chain a cycle exactly when it has
evenly many vertices. Each nonzero coefficient in the support is one. -/
theorem vertex_cycle_iff_even (x : Chain U) (h : On x (fun D => D.card = 1)) :
    boundary x = 0 ↔ Even x.support.card := by
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have eq : boundary x = ∑ _ ∈ x.support, cell (∅ : Finset U) := by
    apply Finset.sum_congr rfl
    intro D hd
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h D hd)
    simp [one _ (Finsupp.mem_support_iff.mp hd)]
  rw [eq, Finset.sum_const, cell, Finsupp.smul_single]
  simpa using (ZMod.natCast_eq_zero_iff_even (n := x.support.card))
```

#### boundary_boundary

Deleting two vertices can be done in either order. Their contributions cancel modulo two.

[Lean source](../DistributedAlgorithms/CrashComplexChains.lean#L70)

```lean
theorem boundary_boundary (x : Chain U) : boundary (boundary x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single D a =>
    suffices h : boundary (boundary (cell D)) = 0 by
      have eq : Finsupp.single D a = a • cell D := by simp [cell, Finsupp.smul_single]
      simp only [eq, map_smul, h, smul_zero]
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D hv ih =>
      rw [bd_insert D v hv, map_add]
      have id := cone_identity v (boundary (cell D))
      rw [ih, map_zero, add_zero] at id
      rw [id, chain_add_self]
```

#### cone_identity

Coning at one vertex gives a chain homotopy. A cycle equals the boundary of its cone whenever the supporting faces permit that cone.

[Lean source](../DistributedAlgorithms/CrashComplexChains.lean#L61)

```lean
theorem cone_identity (v : U) (x : Chain U) :
    boundary (cone v x) + cone v (boundary x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  | single D a =>
    have eq : Finsupp.single D a = a • cell D := by simp [cell, Finsupp.smul_single]
    rw [eq, map_smul, map_smul, map_smul, map_smul, ← smul_add, cone_identity_cell]
```

#### attach_simplex

The common faces permit the boundary of the new part to be filled inside the overlap. The remaining cycle belongs to the earlier complex.

[Lean source](../DistributedAlgorithms/CrashComplexAttachment.lean#L41)

```lean
/-- Cone the new part y. The equation ∂cone y = y + cone ∂y
leaves a homologous cycle in the old complex. -/
theorem attach_simplex {E : Finset U → Prop} (down : ∀ {D T}, D ⊆ T → E T → E D)
    {B : Finset U} {s : Nat} (pos : 0 < s) (room : s < B.card)
    (cover : ∀ D ⊆ B, E D → E B ∨ ∃ u ∈ B, u ∉ D ∧ E (B.erase u))
    (earlier : Fills E s) : Fills (fun D => E D ∨ D ⊆ B) s := by
  classical
  obtain ⟨v, hv, apex⟩ := overlap_apex E down B room cover
  intro z hz cycle
  let x := z.filter E
  let y := z.filter (¬ E ·)
  have split : x + y = z := Finsupp.filter_add_filter_not z E
  have hx : On x (fun D => D.card = s ∧ E D) := by
    intro D hd
    obtain ⟨mem, old⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, old⟩
  have hy : On y (fun D => D.card = s ∧ D ⊆ B) := by
    intro D hd
    obtain ⟨mem, new⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, (hz D mem).2.resolve_left new⟩
  have same : boundary y = boundary x := by
    have h : boundary x + boundary y = 0 := by rw [← map_add, split, cycle]
    calc boundary y = (boundary x + boundary x) + boundary y := by simp
         _ = boundary x := by rw [add_assoc, h, add_zero]
  have oldBd : On (boundary y) E := by
    rw [same]
    exact on_boundary x fun D hD u _ => down (Finset.erase_subset u D) (hx D hD).2
  have newBd : On (boundary y) (fun D => D.card + 1 = s ∧ D ⊆ B) := by
    apply on_boundary
    intro D hd u hu
    obtain ⟨size, sub⟩ := hy D hd
    exact ⟨by rw [Finset.card_erase_of_mem hu, size]; omega, (Finset.erase_subset _ _).trans sub⟩
  have rim : On (cone v (boundary y)) (fun D => D.card = s ∧ E D) := by
    apply on_cone
    intro D hd absent
    obtain ⟨size, sub⟩ := newBd D hd
    exact ⟨by rwa [Finset.card_insert_of_notMem absent], apex D sub (by omega) (oldBd D hd)⟩
  let t := cone v y
  have ht : On t (fun D => D.card = s+1 ∧ D ⊆ B) := by
    apply on_cone
    intro D hd absent
    exact ⟨by rw [Finset.card_insert_of_notMem absent, (hy D hd).1],
      Finset.insert_subset hv (hy D hd).2⟩
  have remnant : x + cone v (boundary y) = z + boundary t := by
    have id : boundary t + cone v (boundary y) = y := cone_identity v y
    calc x + cone v (boundary y) = x + ((boundary t + boundary t) + cone v (boundary y)) := by simp
         _ = x + (boundary t + cone v (boundary y)) + boundary t := by ac_rfl
         _ = z + boundary t := by rw [id, split]
  have closed : boundary (x + cone v (boundary y)) = 0 := by
    rw [remnant, map_add, cycle, boundary_boundary, add_zero]
  obtain ⟨w, hw, eq⟩ := earlier _ (hx.add rim) closed
  refine ⟨w+t, (hw.mono fun _ h => ⟨h.1, Or.inl h.2⟩).add
    (ht.mono fun _ h => ⟨h.1, Or.inr h.2⟩), ?_⟩
  rw [map_add, eq, remnant, add_assoc, chain_add_self, add_zero]
```

#### supported_vertex

Any nonempty predecessor has a supported vertex for every budget. The execution with no new failures supplies it.

[Lean source](../DistributedAlgorithms/CrashComplexFillings.lean#L193)

```lean
/-- Nonemptiness in augmented degree −1 already follows from one present identity. -/
theorem supported_vertex {S : Simplex n V} (present : 0 < (ids S).card) (ℓ : Nat) :
    ∃ v, Supported ℓ S {v} := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp present
  obtain ⟨a, ha⟩ := mem_ids.mp hp
  let c := cleanCode (ids S)
  refine ⟨(p,a,restrictView S (ids S)), interpret S c, reachable_interpret (legal_clean _ _),
    Finset.singleton_subset_iff.mpr (mem_rows.mpr ?_)⟩
  simp [c, interpret, cleanCode, hp, ha]
```

#### fill_cycle_degree

For d ≥ 0 the bound is d ≤ m − ℓ − 2 in integer arithmetic. The theorem supplies a filling in degree d+1.

[Lean source](../DistributedAlgorithms/CrashComplexFillings.lean#L175)

```lean
/-- Nonnegative homological degrees, with an integer survivor bound. -/
theorem fill_cycle_degree {S : Simplex n V} {d : ℤ} (degree : 0 ≤ d)
    (room : d ≤ ((ids S).card : ℤ) - (ℓ : ℤ) - 2) :
    Fills (Supported ℓ S) (d.toNat + 1) :=
  fill_cycle (by omega) (by omega)
```

#### fill_cycle

If 0 < s < m − ℓ, any cycle supported on s-vertex faces is the boundary of a chain of supported (s+1)-vertex faces. The entire construction fixes one predecessor.

[Lean source](../DistributedAlgorithms/CrashComplexFillings.lean#L167)

```lean
/-- Single-predecessor filling in cell cardinalities. -/
theorem fill_cycle {S : Simplex n V} {s : Nat} (pos : 0 < s)
    (room : s < (ids S).card - ℓ) : Fills (Supported ℓ S) s := by
  have eq : Supported ℓ S = Carried S (codes (ids S) ℓ) :=
    funext fun _ => propext supported_iff
  rw [eq]
  exact prefix_fills pos room _ (fun _ hc => mem_codes.mp hc) (fun _ _ _ hc _ => hc)
```

<a id="crash-image-gluing"></a>

## §7.1.3 · Shared round images · Can two different predecessor states fill one cycle together?

The old label vectors are (1,1,1) and (1,1,2). Allow one crash. Process 2 stops after sending only to 1. In both executions, 0 sees just 0 and 1, so it has the same vertex. Receiver 1 sees the old label of 2, so its vertices differ. The edge from the shared vertex to the first version of 1 belongs to the first image, and the edge to the second version belongs to the second image. Their sum has exactly the two versions of 1 as its boundary. With a budget of zero, everyone sees the old label of 2 and the two images share only the empty face.

| Crash budget | Shared vertices | Shared edges | Union vertices | Union edges |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 6 | 6 |
| 1 | 2 | 1 | 16 | 23 |

Each column counts distinct faces of the two labeled three-process images. A receiver and its complete named inbox determine one vertex.

#### simultaneous_completion

If every parent supports the same nonempty set of rows, one whole output contains those rows and is reachable from each parent.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L88)

```lean
/-- Every separately supported nonempty observation has a common whole completion. -/
theorem simultaneous_completion {D : Finset (Vertex n V)} (observed : D.Nonempty)
    (each : ∀ i, Supported ℓ (S i) D) :
    ∃ Q, D ⊆ rows Q ∧ ∀ i, Reachable ℓ (S i) Q := by
  obtain ⟨j, _, largest⟩ := Finset.univ.exists_max_image (fun i => (ids (S i)).card)
    ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨R, run, seen⟩ := each j
  obtain ⟨Q, _, sub, runs⟩ := simultaneous_completion_of_witness S i₀ observed each j
    (fun i => largest i (Finset.mem_univ _)) run seen
  exact ⟨Q, sub, runs⟩
```

#### common_supported_iff

Once the largest loss of labeled entries is paid, every common face is realizable from the intersection at the remaining budget, and conversely.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L99)

```lean
/-- Exact overlap of downward closures after paying the maximum labeled loss.
The empty face has a clean witness even when there are no participants. -/
theorem common_supported_iff {D : Finset (Vertex n V)} (enough : codimension S i₀ ≤ ℓ) :
    (∀ i, Supported ℓ (S i) D) ↔ Supported (ℓ - codimension S i₀) (intersection S i₀) D := by
  constructor
  · intro each
    rcases D.eq_empty_or_nonempty with rfl | obs
    · exact supported_empty _ _
    · obtain ⟨Q, sub, runs⟩ := simultaneous_completion S i₀ obs each
      exact ⟨Q, (common_successor_iff S i₀ ℓ Q enough).mp runs, sub⟩
  · rintro ⟨Q, run, sub⟩ i
    exact ⟨Q, (common_successor_iff S i₀ ℓ Q enough).mpr run i, sub⟩
```

#### common_supported_iff_empty

If the maximum labeled loss exceeds the budget, no receiver row can be realized from every parent. The empty observation remains possible.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L112)

```lean
/-- Above budget the common augmented complex consists of the empty face. -/
theorem common_supported_iff_empty {D : Finset (Vertex n V)} (over : ℓ < codimension S i₀) :
    (∀ i, Supported ℓ (S i) D) ↔ D = ∅ := by
  constructor
  · intro each
    by_contra ne
    obtain ⟨Q, _, runs⟩ := simultaneous_completion S i₀ (Finset.nonempty_iff_ne_empty.mpr ne) each
    have fits := (face_intersection_iff S i₀ (survivors Q)).mpr
      fun i => (image_of_reachable (runs i)).face
    apply Nat.not_le_of_gt over
    apply Finset.sup_le
    intro i _
    exact (Nat.sub_le_sub_left fits.card_le _).trans (image_of_reachable (runs i)).budget
  · rintro rfl i
    exact supported_empty _ _
```

#### fills_zero_of_vertex

Deleting the one vertex of a singleton gives the empty face in the augmented boundary. A shared vertex supplies the lowest-degree filling.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L137)

```lean
/-- A shared vertex suffices to fill the augmented empty-face generator. -/
theorem fills_zero_of_vertex {v : U} (hv : A {v}) : Fills A 0 := by
  intro z hz cycle
  refine ⟨cone v z, on_cone _ _ ?_, ?_⟩
  · intro D hd _
    have eq := Finset.card_eq_zero.mp (hz D hd).1
    simpa [eq] using hv
  · simpa [cycle] using cone_identity v z
```

#### fills_union

Split the incoming cycle between its two carriers. Fill the shared boundary in their intersection, then fill the corrected cycles on each side.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L146)

```lean
/-- Split a cycle between two complexes. Their two pieces have the same
boundary over ℤ/2. Fill that boundary in the overlap and add the resulting
chain to each piece. The two copies cancel in the sum of the fillings. -/
theorem fills_union {s : Nat} (pos : 0 < s) (downA : Downward A) (downB : Downward B)
    (left : Fills A s) (right : Fills B s) (overlap : Fills (fun D => A D ∧ B D) (s-1)) :
    Fills (fun D => A D ∨ B D) s := by
  classical
  intro z hz cycle
  let x := z.filter A
  let y := z.filter (¬ A ·)
  have split : x + y = z := Finsupp.filter_add_filter_not z A
  have hx : On x (fun D => D.card = s ∧ A D) := by
    intro D hd
    obtain ⟨mem, ha⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, ha⟩
  have hy : On y (fun D => D.card = s ∧ B D) := by
    intro D hd
    obtain ⟨mem, ha⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, (hz D mem).2.resolve_left ha⟩
  have same : boundary x = boundary y := by
    have zero : boundary x + boundary y = 0 := by rw [← map_add, split, cycle]
    calc boundary x = boundary x + (boundary y + boundary y) := by simp
         _ = boundary y := by rw [← add_assoc, zero, zero_add]
  have onB : On (boundary x) B := by
    rw [same]
    exact on_boundary _ fun D hd u _ => downB (Finset.erase_subset u D) (hy D hd).2
  have onA : On (boundary x) (fun D => D.card = s-1 ∧ A D) := by
    apply on_boundary
    intro D hd u hu
    exact ⟨by rw [Finset.card_erase_of_mem hu, (hx D hd).1], downA (Finset.erase_subset u D)
      (hx D hd).2⟩
  obtain ⟨t, ht, rim⟩ := overlap _ (fun D hd => ⟨(onA D hd).1, (onA D hd).2, onB D hd⟩)
    (boundary_boundary x)
  have size : s - 1 + 1 = s := by omega
  rw [size] at ht
  obtain ⟨a, ha, ba⟩ := left (x+t) (hx.add (ht.mono fun _ h => ⟨h.1, h.2.1⟩))
    (by rw [map_add, rim, chain_add_self])
  obtain ⟨b, hb, bb⟩ := right (y+t) (hy.add (ht.mono fun _ h => ⟨h.1, h.2.2⟩))
    (by rw [map_add, rim, same, chain_add_self])
  refine ⟨a+b, (ha.mono fun _ h => ⟨h.1, Or.inl h.2⟩).add
    (hb.mono fun _ h => ⟨h.1, Or.inr h.2⟩), ?_⟩
  rw [map_add, ba, bb, add_add_add_comm, chain_add_self, add_zero, split]
```

#### fills_finite_union

A cycle of s-vertex cells requires fillings at size s+1−j for the nonempty j-member subfamilies through j=s+1.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L217)

```lean
/-- A finite homological gluing rule. For a cycle of cell cardinality s,
each nonempty j-member intersection through j = s+1 must fill at s+1−j.
The last condition is in augmented degree −1. -/
theorem fills_finite_union (K : Finset ι) (E : ι → Finset U → Prop) (s : Nat)
    (nonempty : K.Nonempty) (down : ∀ i ∈ K, Downward (E i))
    (localFill : ∀ J ⊆ K, J.Nonempty → J.card ≤ s+1 →
      Fills (coverIntersection J E) (s+1-J.card)) : Fills (coverUnion K E) s := by
  classical
  induction K using Finset.induction_on generalizing E s with
  | empty => simp at nonempty
  | @insert i K fresh ih =>
    have single (a) (ha : a ∈ insert i K) : Fills (E a) s := by
      have f := localFill {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _)
        (by simp)
      have eq : coverIntersection {a} E = E a := by funext D; simp [coverIntersection]
      simpa [eq] using f
    by_cases empty : K = ∅
    · subst K
      have eq : coverUnion {i} E = E i := by funext D; simp [coverUnion]
      simpa [eq] using single i (by simp)
    have old := Finset.nonempty_iff_ne_empty.mpr empty
    have incl : K ⊆ insert i K := Finset.subset_insert _ _
    cases s with
    | zero => exact fills_zero_cover single
    | succ t =>
      let H := fun a D => E i D ∧ E a D
      have rim : Fills (coverUnion K H) t := by
        apply ih H t old
        · intro a ha D T sub h
          exact ⟨down i (by simp) sub h.1, down a (incl ha) sub h.2⟩
        · intro J sub witness small
          have newIndex : i ∉ J := fun h => fresh (sub h)
          have card := Finset.card_insert_of_notMem newIndex
          have oneMore : (insert i J).card ≤ t+1+1 := by rw [card]; omega
          have f := localFill (insert i J) (Finset.insert_subset_insert i sub)
            (Finset.insert_nonempty _ _) oneMore
          have inter : coverIntersection (insert i J) E = coverIntersection J H := by
            funext D
            apply propext
            obtain ⟨a,ha⟩ := witness
            simp only [coverIntersection, Finset.forall_mem_insert, H]
            exact ⟨fun h b hb => ⟨h.1, h.2 b hb⟩, fun h => ⟨(h a ha).1, fun b hb => (h b hb).2⟩⟩
          rwa [inter, card, Nat.add_sub_add_right] at f
      have unionEq : coverUnion (insert i K) E = fun D => E i D ∨ coverUnion K E D := by
        funext D
        simp [coverUnion]
      have overlapEq : (fun D => E i D ∧ coverUnion K E D) = coverUnion K H := by
        funext D
        apply propext
        exact ⟨fun ⟨h,a,ha,ea⟩ => ⟨a,ha,h,ea⟩,
          fun ⟨a,ha,h,ea⟩ => ⟨h,a,ha,ea⟩⟩
      rw [unionEq]
      apply fills_union (Nat.succ_pos _) (down i (by simp)) (down_union fun a ha => down a (incl ha))
        (single i (by simp)) (ih E (t+1) old (fun a ha => down a (incl ha))
          (fun J sub => localFill J (sub.trans incl)))
      simpa [overlapEq] using rim
```

#### residual_survivor_count

For an affordable intersection, its population minus the remaining budget equals the largest parent population minus the original budget, using natural subtraction.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L280)

```lean
/-- After the labeled loss is paid, the guaranteed survivor count is the
largest parent size minus the original budget (natural subtraction). -/
theorem residual_survivor_count [Fintype ι] (S : ι → Simplex n V) (i₀ : ι)
    (enough : codimension S i₀ ≤ ℓ) :
    (ids (intersection S i₀)).card - (ℓ - codimension S i₀) =
      (Finset.univ.sup fun i => (ids (S i)).card) - ℓ := by
  let m := Finset.univ.sup fun i => (ids (S i)).card
  obtain ⟨j, _, maxEq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => (ids (S i)).card)
  change m = _ at maxEq
  have bound (i) : (ids (S i)).card ≤ m :=
    Finset.le_sup (f := fun k => (ids (S k)).card) (Finset.mem_univ i)
  let I := intersection S i₀
  have loss : codimension S i₀ = m - (ids I).card := by
    refine le_antisymm (Finset.sup_le fun i _ => Nat.sub_le_sub_right (bound i) _) ?_
    rw [maxEq]
    exact Finset.le_sup (f := fun i => (ids (S i)).card - (ids I).card) (Finset.mem_univ j)
  have sub : Face I (S j) := fun p a h => (intersection_some_iff S i₀ p a).mp h j
  have := sub.card_le
  change (ids I).card - (ℓ - codimension S i₀) = m - ℓ
  omega
```

#### fills_crash_union

When population and labeled codimension satisfy the stated bounds, every cycle in the union of reachable faces has a filling there. Each filling cell has a whole round execution as witness.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L313)

```lean
/-- For an inhabited finite cover of actual crash images, size and labeled
codimension conditions suffice. Each member has more than ℓ+s vertices.
Every nonempty subfamily of at most s+1 members pays its maximum loss within
ℓ. The corresponding overlap has the filling guaranteed by its residual
one-parent image, including a supported vertex at cardinality zero. -/
theorem fills_crash_union (K : Finset ι) (S : ι → Simplex n V) {s : Nat}
    (nonempty : K.Nonempty) (room : ∀ i ∈ K, ℓ+s < (ids (S i)).card)
    (loss : ∀ J ⊆ K, J.card ≤ s+1 → ∀ j : J, codimension (fun i : J => S i) j ≤ ℓ) :
    Fills (coverUnion K (fun i => Supported ℓ (S i))) s := by
  apply fills_finite_union K (fun i => Supported ℓ (S i)) s nonempty (fun _ _ => supported_down)
  intro J sub inhabited small
  obtain ⟨a, ha⟩ := inhabited
  let j : J := ⟨a,ha⟩
  let T (i : J) := S i
  let I := intersection T j
  let b := ℓ - codimension T j
  have enough := loss J sub small j
  have eq : coverIntersection J (fun i => Supported ℓ (S i)) = Supported b I := by
    funext D
    apply propext
    rw [← common_supported_iff T j enough]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i,hi⟩⟩
  rw [eq]
  have maxBound : (ids (T j)).card ≤ Finset.univ.sup (fun i => (ids (T i)).card) :=
    Finset.le_sup (f := fun i => (ids (T i)).card) (Finset.mem_univ j)
  have size : ℓ+s < (ids (T j)).card := room a (sub ha)
  have count : (ids I).card - b = _ := residual_survivor_count T j enough
  have cardPos : 0 < J.card := Finset.card_pos.mpr ⟨a, ha⟩
  exact fills_supported (S := I) (ℓ := b) (by omega)
```

<a id="iterated-crash-overlap"></a>

## §7.1.3 · Intersections across rounds · Can a later crash hide a disagreement already heard?

The predecessors are (1,1,1) and (1,1,2). With no crash in the first round, every surviving process hears the differing label at process 2. Its later history retains that observation. With one crash in the first round, process 2 can stop before sending. Then 0 and 1 have matching histories in the two executions. A crash in the next round can give either remaining receiver a different inbox, adding possible shared vertices.

| Crash budgets by round | Shared vertices | Shared edges |
| --- | --- | --- |
| 0,1 | 0 | 0 |
| 1,0 | 2 | 1 |
| 1,1 | 4 | 1 |
| 1,1,1 | 6 | 1 |

A vertex records the receiver and its entire nested history. An edge requires both records in the same execution from each predecessor.

#### Path

Every transition uses the previous complete output as its next predecessor, carrying the previous values and inboxes forward.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L27)

```lean
/-- A path keeps every row of each intermediate outcome as the next parent. -/
def Path : (bs : List Nat) → {V : Type u} → Simplex n V → Simplex n (History n bs V) → Prop
  | [], _, S, T => T = S
  | b :: tail, _, S, T => ∃ Q, Reachable b S Q ∧ Path tail Q T
```

#### PathSupported

A face is supported when one path from the specified predecessor ends in a state containing every row of that face.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L32)

```lean
/-- All observed rows must belong to the endpoint of the same path. -/
def PathSupported (bs : List Nat) (S : Simplex n V) (D : Finset (Fin n × History n bs V)) : Prop :=
  ∃ T, Path bs S T ∧ D ⊆ rows T
```

#### common_pathSupported_iff

Deduct the maximum loss of labeled entries from the first budget. If it fits, the residual image of the intersection is exactly the common observed image.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L143)

```lean
/-- Exact intersection for a positive number of rounds with prescribed
budgets. Every parent may witness the observed face by a different path. -/
theorem common_pathSupported_iff {b : Nat} {tail : List Nat} {D}
    (enough : codimension S i₀ ≤ b) :
    (∀ i, PathSupported (b :: tail) (S i) D) ↔
      PathSupported ((b - codimension S i₀) :: tail) (intersection S i₀) D := by
  constructor
  · intro each
    rcases D.eq_empty_or_nonempty with rfl | observed
    · exact pathSupported_empty _ _
    · exact (residual_of_nonempty S i₀ tail observed each).2
  · intro h i
    obtain ⟨Q, run, rest⟩ := pathSupported_cons.mp h
    exact pathSupported_cons.mpr ⟨Q, (common_successor_iff S i₀ b Q enough).mpr run i, rest⟩
```

#### common_pathSupported_iff_empty

If the initial labeled loss exceeds the first budget, the only final face available from every parent is empty, for any later budgets.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L158)

```lean
/-- When the initial loss exceeds the first budget, only the empty observed
face is common, even if later rounds can crash every remaining process. -/
theorem common_pathSupported_iff_empty {b : Nat} {tail : List Nat} {D}
    (over : b < codimension S i₀) : (∀ i, PathSupported (b :: tail) (S i) D) ↔ D = ∅ := by
  constructor
  · intro each
    by_contra ne
    exact Nat.not_le_of_gt over (residual_of_nonempty S i₀ tail
      (Finset.nonempty_iff_ne_empty.mpr ne) each).1
  · rintro rfl i
    exact pathSupported_empty _ _
```

#### initial_row

Following the receiver’s own state back through its history recovers its row in the initial predecessor of the path.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L68)

```lean
theorem Path.initial_row {bs : List Nat} {S : Simplex n V} {T}
    (path : Path bs S T) {p a} (row : T p = some a) :
    S p = some (initialHistory (n := n) bs a) := by
  induction bs generalizing V with
  | nil =>
    obtain rfl : T = S := path
    exact row
  | cons b tail ih =>
    obtain ⟨Q, run, rest⟩ := path
    have own := ih rest row
    exact (image_of_reachable run).face p _ (by simp [survivors, own, initialHistory])
```

#### simultaneous_completion_of_witness

Complete a nonempty shared observation with precisely the surviving identities and old labels of the chosen execution from a largest parent.

[Lean source](../DistributedAlgorithms/CrashImageGluing.lean#L44)

```lean
/-- Complete a nonempty observation using the exact witness `R` of a
largest parent. All survivors keep their identities and old labels. Each
unobserved survivor receives the whole labeled intersection. -/
theorem simultaneous_completion_of_witness {D : Finset (Vertex n V)} (observed : D.Nonempty)
    (each : ∀ i, Supported ℓ (S i) D) (j : ι)
    (largest : ∀ i, (ids (S i)).card ≤ (ids (S j)).card)
    {R : Output n V} (run : Reachable ℓ (S j) R) (seen : D ⊆ rows R) :
    ∃ Q, survivors Q = survivors R ∧ D ⊆ rows Q ∧ ∀ i, Reachable ℓ (S i) Q := by
  classical
  let I := intersection S i₀
  have image := image_of_reachable run
  have upper {p a W} (h : (p, a, W) ∈ D) : Face W I := by
    apply (face_intersection_iff S i₀ W).mpr
    intro i
    obtain ⟨T, ht, sub⟩ := each i
    exact ((image_of_reachable ht).views p a W (mem_rows.mp (sub h))).2
  obtain ⟨⟨p,a,W⟩, hp⟩ := observed
  have inside : Face (survivors R) I :=
    ((image.views p a W (mem_rows.mp (seen hp))).1).trans (upper hp)
  let Q : Output n V := fun q =>
    (R q).map fun r => (r.1, if (q,r) ∈ D then r.2 else I)
  have unchanged : survivors Q = survivors R := by
    funext q
    cases h : R q <;> simp [survivors, Q, h]
  refine ⟨Q, unchanged, ?_, ?_⟩
  · rintro ⟨q,b,U⟩ h
    exact mem_rows.mpr (by simp [Q, mem_rows.mp (seen h), h])
  · intro i
    have parent : Face I (S i) := fun q b h => (intersection_some_iff S i₀ q b).mp h i
    apply reachable_of_image
    refine ⟨unchanged ▸ inside.trans parent, ?_, ?_⟩
    · rw [unchanged]
      exact (Nat.sub_le_sub_right (largest i) _).trans image.budget
    · intro q b U row
      obtain ⟨⟨v,T⟩, old, eq⟩ := Option.map_eq_some_iff.mp row
      rw [unchanged]
      by_cases liveRow : (q,v,T) ∈ D
      · simp only [liveRow, ite_true, Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨(image.views _ _ _ old).1, (upper liveRow).trans parent⟩
      · simp only [liveRow, ite_false, Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨inside, parent⟩
```

#### complete_first

The chosen completion contains the intersection of the first outcomes. Its excess size over that intersection fits the next codimension charge.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L100)

```lean
/-- Use the selected outcome of a largest initial parent. This bounds the
cost of extending the next round from the shared rows to the completion. -/
private theorem complete_first {b : Nat} (U : ι → Output n V)
    (run : ∀ i, Reachable b (S i) (U i)) (observed : (rows (intersection U i₀)).Nonempty) :
    codimension S i₀ ≤ b ∧ ∃ Q, Reachable (b - codimension S i₀) (intersection S i₀) Q ∧
      Face (intersection U i₀) Q ∧
      (ids Q).card - (ids (intersection U i₀)).card ≤ codimension U i₀ := by
  let J := intersection U i₀
  have seen (i) : rows J ⊆ rows (U i) := by
    rintro ⟨p,a⟩ h
    exact mem_rows.mpr ((intersection_some_iff U i₀ p a).mp (mem_rows.mp h) i)
  have each (i) : Supported b (S i) (rows J) := ⟨U i, run i, seen i⟩
  have enough := affordable_of_observed S i₀ observed each
  obtain ⟨j, _, largest⟩ := Finset.univ.exists_max_image (fun i => (ids (S i)).card)
    ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨Q, same, sub, runs⟩ := CrashImageGluing.simultaneous_completion_of_witness S i₀
    observed each j (fun i => largest i (Finset.mem_univ _)) (run j) (seen j)
  refine ⟨enough, Q, (common_successor_iff S i₀ b Q enough).mp runs,
    fun p a h => mem_rows.mp (sub (mem_rows.mpr h)), ?_⟩
  rw [← ids_survivors Q, same, ids_survivors]
  exact Finset.le_sup (f := fun i => (ids (U i)).card - (ids J).card) (Finset.mem_univ j)
```

#### residual_of_nonempty

A nonempty final observation gives a common earlier row and a path at the residual first budget. The induction keeps the later budgets intact.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L122)

```lean
private theorem residual_of_nonempty (tail : List Nat) {b : Nat} {D}
    (observed : D.Nonempty) (each : ∀ i, PathSupported (b :: tail) (S i) D) :
    codimension S i₀ ≤ b ∧ PathSupported ((b - codimension S i₀) :: tail) (intersection S i₀) D := by
  induction tail generalizing V b with
  | nil =>
    have one i := pathSupported_singleton.mp (each i)
    have enough := affordable_of_observed S i₀ observed one
    exact ⟨enough, pathSupported_singleton.mpr ((CrashImageGluing.common_supported_iff S i₀ enough).mp one)⟩
  | cons k tail ih =>
    choose U run later using fun i => pathSupported_cons.mp (each i)
    -- A single observed receiver remembers the same first-round row in every path.
    have shared : (rows (intersection U i₀)).Nonempty := by
      obtain ⟨⟨p,a⟩, ha⟩ := observed
      refine ⟨(p, initialHistory (n := n) (k :: tail) a), mem_rows.mpr
        ((intersection_some_iff U i₀ p _).mpr fun i => ?_)⟩
      obtain ⟨T, path, sub⟩ := later i
      exact path.initial_row (mem_rows.mp (sub ha))
    obtain ⟨fits, Q, first, sub, cost⟩ := complete_first S i₀ U run shared
    obtain ⟨affordable, rest⟩ := ih (S := U) (b := k) observed later
    exact ⟨fits, pathSupported_cons.mpr ⟨Q, first, pathSupported_extend sub (by omega) rest⟩⟩
```

#### pathSupported_extend

The extra entries can disappear before sending in the first round if its budget covers both the old run and the added crashes.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L80)

```lean
/-- Crash the extra processes before they send in the first round. -/
theorem pathSupported_extend {b k : Nat} {tail : List Nat} {S T : Simplex n V} {D}
    (sub : Face S T) (fits : k + ((ids T).card - (ids S).card) ≤ b)
    (h : PathSupported (k :: tail) S D) : PathSupported (b :: tail) T D := by
  obtain ⟨Q, run, rest⟩ := pathSupported_cons.mp h
  exact pathSupported_cons.mpr ⟨Q, budget_mono fits (extend_predecessor sub run), rest⟩
```

#### mem_observedFaces

Membership in the executable face enumeration is equivalent to support by a path of actual round transitions.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L212)

```lean
/-- The executable enumerator is both sound and complete for whole paths. -/
theorem mem_observedFaces [DecidableEq V] (bs : List Nat) (S : Simplex n V) (D) :
    D ∈ observedFaces bs S ↔ PathSupported bs S D := by
  induction bs generalizing V with
  | nil =>
    change Finset (Fin n × V) at D
    change D ∈ (namedRows S).powerset ↔ _
    rw [Finset.mem_powerset, namedRows_eq]
    exact pathSupported_nil.symm
  | cons b tail ih =>
    rw [pathSupported_cons]
    change Finset (Fin n × History n tail (V × Simplex n V)) at D
    simp only [observedFaces]
    apply Finset.mem_biUnion.trans
    constructor
    · rintro ⟨c, legal, h⟩
      exact ⟨_, reachable_interpret (mem_codes.mp legal), (ih _ _).mp h⟩
    · rintro ⟨Q, run, h⟩
      obtain ⟨c, legal, rfl⟩ := reachable_iff_code.mp run
      exact ⟨c, legal, (ih _ _).mpr h⟩
```

#### transport_pathSupported

A replacement can reproduce a shared face when it retains the common labeled entries and has at most the size of a largest original parent.

[Lean source](../DistributedAlgorithms/IteratedCrashOverlap.lean#L170)

```lean
/-- Transport a common observation to a predecessor containing the labeled
intersection and having at most the size of a largest initial parent. -/
theorem transport_pathSupported {b : Nat} {tail : List Nat} {D} {T : Simplex n V}
    (sub : Face (intersection S i₀) T)
    (size : (ids T).card ≤ Finset.univ.sup fun i => (ids (S i)).card)
    (each : ∀ i, PathSupported (b :: tail) (S i) D) : PathSupported (b :: tail) T D := by
  rcases D.eq_empty_or_nonempty with rfl | observed
  · exact pathSupported_empty _ _
  obtain ⟨fits, rest⟩ := residual_of_nonempty S i₀ tail observed each
  obtain ⟨j, _, largest⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => (ids (S i)).card)
  rw [largest] at size
  have loss : (ids (S j)).card - (ids (intersection S i₀)).card ≤ codimension S i₀ :=
    Finset.le_sup (f := fun i => (ids (S i)).card - (ids (intersection S i₀)).card)
      (Finset.mem_univ j)
  exact pathSupported_extend (k := b - codimension S i₀) sub (by omega) rest
```

<a id="ordered-crash-attachments"></a>

## §7.1.3 · Ordering crash outcomes · Which earlier outcome can reproduce the shared observation?

Processes 0, 1 and 2 start together. At most one may crash in the first round. Each table cell for A or B lists three inboxes in receiver order. For example, 01 means that senders 0 and 1 were heard, and a dash marks a receiver that crashed. The three numbers in a key count crashes, the sum of surviving process indices and omissions at surviving receivers.

| A inboxes | B inboxes | Key of A | Key of B | Eligible repairs |
| --- | --- | --- | --- | --- |
| 012 / 012 / 012 | 012 / – / 012 | 0,3,0 | 1,2,0 | 1 |
| 012 / 012 / – | 01 / 012 / – | 1,1,0 | 1,1,1 | 1 |
| 012 / 012 / – | 012 / – / 012 | 1,1,0 | 1,2,0 | 2 |

A repair C occurs strictly earlier than B, retains every labeled row shared by A and B, and changes at most one row in either direction. Its population is at most the larger of the two original populations. The last column counts every eligible C.

#### attachmentKey

Compare the crash count, the survivor-index sum and total omissions lexicographically. Distinct inbox assignments may share all three numbers.

[Lean source](../DistributedAlgorithms/OrderedCrashAttachments.lean#L18)

```lean
/-- Lexicographic key on the finite one-round code space. Distinct codes can tie. -/
def attachmentKey (P : Finset (Fin n)) (c : Code n) : Nat ×ₗ Nat ×ₗ Nat :=
  toLex (P.card - (ids c).card, toLex (∑ p ∈ ids c, p.val, ∑ p, omissions P (c p)))
```

#### AffordableNeighbor

All labeled rows common to A and B survive in C. At most one row is lost and at most one gained from B, with the population bounded by the larger original outcome.

[Lean source](../DistributedAlgorithms/OrderedCrashAttachments.lean#L22)

```lean
/-- The common labeled rows persist, at most one row changes in either
direction from B, and C fits within the larger parent size. -/
def AffordableNeighbor [DecidableEq V] (A B C : Simplex n V) : Prop :=
  let X := namedRows A
  let Y := namedRows B
  let Z := namedRows C
  X ∩ Y ⊆ Z ∧ (Y \ Z).card ≤ 1 ∧ (Z \ Y).card ≤ 1 ∧
    (ids C).card ≤ max (ids A).card (ids B).card
```

#### earlier_neighbor

For two distinct legal outcomes in nondecreasing key order, repair the later one by filling a row, adding a receiver or exchanging two receiver identities.

[Lean source](../DistributedAlgorithms/OrderedCrashAttachments.lean#L189)

```lean
/-- Every distinct ordered pair has a strictly earlier legal neighbor. Its
rows are compared after interpretation in the original labeled predecessor. -/
theorem earlier_neighbor [DecidableEq V] {S : Simplex n V} {a b : Code n}
    (ha : Legal (ids S) ℓ a) (hb : Legal (ids S) ℓ b) (ne : a ≠ b)
    (order : attachmentKey (ids S) a ≤ attachmentKey (ids S) b) :
    ∃ c ∈ codes (ids S) ℓ, attachmentKey (ids S) c < attachmentKey (ids S) b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c) := by
  let P := ids S
  by_cases repair : ∃ p W, b p = some W ∧ a p ≠ b p ∧ W ≠ P
  · obtain ⟨p,W,br,diff,small⟩ := repair
    have alive := mem_ids.mpr ⟨W,br⟩
    let c := replaceRow P b p p
    have dom : ids c = ids b := (ids_replace ..).trans (Finset.insert_erase alive)
    have legal : Legal P ℓ c := legal_replace hb (hb.sub alive) (by rw [dom])
      (fun _ _ _ _ row => (hb.view _ _ row).1 alive)
    refine ⟨c, mem_codes.mpr legal, ?_, affordable_replace ha hb legal diff (.inl rfl)
      (by rw [dom]; exact le_max_right ..)⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    refine .inr ⟨by simp only [dom], Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨by simp only [dom], ?_⟩)⟩
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(hb.view _ _ br).2,small⟩)
    change (∑ r, omissions P (c r)) < ∑ r, omissions P (b r)
    apply Finset.sum_lt_sum
    · intro r _
      by_cases eq : r = p <;> simp [c, replaceRow, eq, omissions, P]
    · refine ⟨p, Finset.mem_univ _, ?_⟩
      simpa [c, replaceRow, br, omissions, P] using Nat.sub_pos_of_lt lt
  have full (r W) (row : b r = some W) (diff : a r ≠ b r) : W = P := by
    by_contra small
    exact repair ⟨r,W,row,diff,small⟩
  have domains : ids a ≠ ids b := fun same =>
    repair (nonfull_of_equal_ids ha hb ne order same)
  -- Every retained inbox already contains the incoming process. Matched
  -- rows hear all A survivors and unmatched B rows hear the whole parent.
  have heard {p} (alive : p ∈ ids a) (r W) (br : b r = some W) : p ∈ W := by
    by_cases eq : a r = b r
    · exact (ha.view r W (eq.trans br)).1 alive
    · exact full r W br eq ▸ ha.sub alive
  have ord := Prod.Lex.toLex_le_toLex'.mp order
  have crashes : P.card - (ids a).card ≤ P.card - (ids b).card := ord.1
  have fitsA : (ids a).card ≤ P.card := Finset.card_le_card ha.sub
  have fitsB : (ids b).card ≤ P.card := Finset.card_le_card hb.sub
  by_cases sizes : (ids a).card = (ids b).card
  · have scores := Prod.Lex.monotone_fst _ _ (ord.2 (by simp only [sizes]))
    obtain ⟨p,hp,q,hq,lt⟩ := smaller_exchange domains sizes scores
    obtain ⟨alive, absent⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨out, missing⟩ := Finset.mem_sdiff.mp hq
    let c := replaceRow P b q p
    have fresh : p ∉ (ids b).erase q := fun h => absent (Finset.mem_of_mem_erase h)
    have size : (ids c).card = (ids b).card := by
      rw [ids_replace, Finset.card_insert_of_notMem fresh, Finset.card_erase_add_one out]
    have legal : Legal P ℓ c := legal_replace hb (ha.sub alive) size.ge
      (fun r W _ _ => heard alive r W)
    have diff : a q ≠ b q := fun eq => missing (mem_ids.mpr (by simpa only [eq] using mem_ids.mp out))
    refine ⟨c, mem_codes.mpr legal, ?_, affordable_replace ha hb legal diff (.inr absent)
      (size.le.trans (le_max_right ..))⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    refine .inr ⟨by simp only [size], Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
    change (∑ r ∈ ids c, r.val) < ∑ r ∈ ids b, r.val
    rw [ids_replace, Finset.sum_insert fresh, ← Finset.add_sum_erase (ids b) Fin.val out]
    exact Nat.add_lt_add_right lt _
  · have more : (ids b).card < (ids a).card := by omega
    obtain ⟨p,hp⟩ := Finset.sdiff_nonempty_of_card_lt_card more
    obtain ⟨alive, absent⟩ := Finset.mem_sdiff.mp hp
    let c := replaceRow P b p p
    have size : (ids c).card = (ids b).card + 1 := by
      rw [ids_replace, Finset.erase_eq_of_notMem absent, Finset.card_insert_of_notMem absent]
    have legal : Legal P ℓ c := legal_replace hb (ha.sub alive) (by rw [size]; omega)
      (fun r W _ _ => heard alive r W)
    have diff : a p ≠ b p := fun eq => absent (mem_ids.mpr (by simpa only [← eq] using mem_ids.mp alive))
    refine ⟨c, mem_codes.mpr legal, ?_, affordable_replace ha hb legal diff (.inl rfl)
      (by rw [size]; exact more.trans_le (le_max_left ..))⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact .inl (by change P.card - (ids c).card < P.card - (ids b).card; omega)
```

#### earlierNeighbors

Test every legal code against the key and the row and population conditions after interpreting the code on the original labeled state.

[Lean source](../DistributedAlgorithms/OrderedCrashAttachments.lean#L35)

```lean
/-- Enumerate all strictly earlier affordable neighbors for a distinct
ordered pair from S. The filter compares their full interpreted states. -/
def earlierNeighbors [DecidableEq V] (S : Simplex n V) (ℓ : Nat) (a b : Code n) :
    Finset (Code n) :=
  let key := attachmentKey (ids S)
  if a ≠ b ∧ key a ≤ key b then
    (codes (ids S) ℓ).filter fun c => key c < key b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c)
  else ∅
```

#### mem_earlierNeighbors

Membership is equivalent to the ordered-pair condition together with legality, a strictly smaller key and the required relations on labeled rows and population.

[Lean source](../DistributedAlgorithms/OrderedCrashAttachments.lean#L45)

```lean
theorem mem_earlierNeighbors [DecidableEq V] {S : Simplex n V} {a b c : Code n} :
    c ∈ earlierNeighbors S ℓ a b ↔
      a ≠ b ∧ attachmentKey (ids S) a ≤ attachmentKey (ids S) b ∧ Legal (ids S) ℓ c ∧
      attachmentKey (ids S) c < attachmentKey (ids S) b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c) := by
  by_cases ne : a = b <;> by_cases le : attachmentKey (ids S) a ≤ attachmentKey (ids S) b <;>
    simp [earlierNeighbors, ne, le, mem_codes]
```

#### ordered_transport

Choose a legal reachable neighbor from the first-round pair. The same neighbor can replay each shared final observation for any nonempty list of subsequent crash budgets.

[Lean source](../DistributedAlgorithms/OrderedCrashAttachments.lean#L263)

```lean
/-- A single earlier reachable neighbor transports all common observations
along every nonempty schedule of subsequent rounds. -/
theorem ordered_transport [DecidableEq V] {S : Simplex n V} {a b : Code n}
    (ha : Legal (ids S) ℓ a) (hb : Legal (ids S) ℓ b) (ne : a ≠ b)
    (order : attachmentKey (ids S) a ≤ attachmentKey (ids S) b) :
    ∃ c ∈ codes (ids S) ℓ, Reachable ℓ S (interpret S c) ∧
      attachmentKey (ids S) c < attachmentKey (ids S) b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c) ∧
      ∀ k tail D, PathSupported (k :: tail) (interpret S a) D →
        PathSupported (k :: tail) (interpret S b) D → PathSupported (k :: tail) (interpret S c) D := by
  obtain ⟨c,hc,better,neighbor⟩ := earlier_neighbor ha hb ne order
  refine ⟨c,hc,reachable_interpret (mem_codes.mp hc),better,neighbor,?_⟩
  intro k tail D left right
  let parents (i : Bool) := if i then interpret S b else interpret S a
  have keep := neighbor.1
  simp only [namedRows_eq] at keep
  apply transport_pathSupported parents false
  · intro p v row
    have both := (intersection_some_iff parents false p v).mp row
    exact mem_rows.mp (keep (Finset.mem_inter.mpr
      ⟨mem_rows.mpr (both false), mem_rows.mpr (both true)⟩))
  · apply neighbor.2.2.2.trans
    exact max_le (Finset.le_sup (f := fun i => (ids (parents i)).card) (Finset.mem_univ false))
      (Finset.le_sup (f := fun i => (ids (parents i)).card) (Finset.mem_univ true))
  · intro i
    cases i
    · exact left
    · exact right
```

<a id="iterated-crash-fillings"></a>

## §7.1.3 · Filling cycles across crash rounds · What changes when the failure-free round comes last?

Three named processes start with the same label. A vertex records one survivor and its full message history. Two vertices share an edge if one execution can produce both histories. The last column counts independent pairs of endpoints that cannot be joined by edge chains, using reduced homology over the two-element field. It equals the number of connected components minus one.

| Round budgets | Vertices | Edges | Reduced H₀ dimension |
| --- | --- | --- | --- |
| 0,1 | 9 | 12 | 0 |
| 1,0 | 27 | 15 | 12 |
| 1,1 | 36 | 21 | 18 |

Each budget is an upper bound on new crashes in that round. A crashing sender may reach any subset of the survivors.

#### pathSupported_vertex

Following a failure-free path keeps a named vertex at every boundary from a nonempty starting state.

[Lean source](../DistributedAlgorithms/IteratedCrashFillings.lean#L19)

```lean
/-- Even at augmented degree −1 there is an actual observed vertex. Follow
a nonempty one-round outcome at every step. -/
theorem pathSupported_vertex (bs : List Nat) {S : Simplex n V} (present : 0 < (ids S).card) :
    ∃ v, PathSupported bs S {v} := by
  induction bs generalizing V with
  | nil =>
    obtain ⟨p, hp⟩ := Finset.card_pos.mp present
    obtain ⟨a, ha⟩ := mem_ids.mp hp
    exact ⟨(p, a), pathSupported_nil.mpr (Finset.singleton_subset_iff.mpr (mem_rows.mpr ha))⟩
  | cons b tail ih =>
    obtain ⟨⟨p,a⟩, Q, run, sub⟩ := supported_vertex present b
    have row := mem_rows.mp (Finset.singleton_subset_iff.mp sub)
    obtain ⟨v, hv⟩ := ih (S := Q) (Finset.card_pos.mpr ⟨p, mem_ids.mpr ⟨a, row⟩⟩)
    exact ⟨v, pathSupported_cons.mpr ⟨Q, run, hv⟩⟩
```

#### neighbor_codimension

With t neighbors differing by at most one row in either direction, each member loses at most t labeled rows on passing to the common intersection.

[Lean source](../DistributedAlgorithms/IteratedCrashFillings.lean#L37)

```lean
/-- Index the attaching image by `none` and its neighbors by `some i`.
Each parent loses at most one row per neighbor. For parent `some j`,
charge its rows outside the center to index `j`. Every other missing row
lies in the center and can be charged to an index different from `j`. -/
private theorem neighbor_codimension {ι : Type*} [Fintype ι] [DecidableEq V]
    (T : Option ι → Simplex n V)
    (outward : ∀ i, (rows (T none) \ rows (T (some i))).card ≤ 1)
    (inward : ∀ i, (rows (T (some i)) \ rows (T none)).card ≤ 1) :
    codimension T none ≤ Fintype.card ι := by
  classical
  let I := rows (intersection T none)
  let missing (i : ι) := rows (T none) \ rows (T (some i))
  have common {x : Fin n × V} (center : x ∈ rows (T none))
      (neighbors : ∀ i, x ∈ rows (T (some i))) : x ∈ I := by
    obtain ⟨p,a⟩ := x
    apply mem_rows.mpr ((intersection_some_iff T none p a).mpr ?_)
    intro i
    cases i with
    | none => exact mem_rows.mp center
    | some j => exact mem_rows.mp (neighbors j)
  have count (K : Finset ι) : (K.biUnion missing).card ≤ K.card := calc
    _ ≤ ∑ i ∈ K, (missing i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ K, 1 := Finset.sum_le_sum fun i _ => outward i
    _ = _ := by simp
  apply Finset.sup_le
  intro i _
  have sub : I ⊆ rows (T i) := by
    rintro ⟨p,a⟩ h
    exact mem_rows.mpr ((intersection_some_iff T none p a).mp (mem_rows.mp h) i)
  rw [← card_rows, ← card_rows (intersection T none), ← Finset.card_sdiff_of_subset sub]
  cases i with
  | none =>
    apply (Finset.card_le_card (t := Finset.univ.biUnion missing) ?_).trans (count _)
    intro x hx
    obtain ⟨center, absent⟩ := Finset.mem_sdiff.mp hx
    by_contra outside
    apply absent (common center fun j => ?_)
    by_contra lost
    exact outside (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨center,lost⟩⟩)
  | some j =>
    let K := Finset.univ.erase j
    have cover : rows (T (some j)) \ I ⊆ (rows (T (some j)) \ rows (T none)) ∪ K.biUnion missing := by
      intro x hx
      obtain ⟨own, absent⟩ := Finset.mem_sdiff.mp hx
      by_cases center : x ∈ rows (T none)
      · apply Finset.mem_union_right
        by_contra outside
        apply absent (common center fun k => ?_)
        by_cases same : k = j
        · exact same ▸ own
        · by_contra lost
          exact outside (Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩,
            Finset.mem_sdiff.mpr ⟨center,lost⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨own,center⟩)
    have size : K.card + 1 = Fintype.card ι := Finset.card_erase_add_one (Finset.mem_univ j)
    have bound := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    have := count K
    have := inward j
    omega
```

#### fills_neighbor_intersection

Deduct the common-row loss from the first remaining budget and apply the shorter-schedule filling at the lower cell cardinality.

[Lean source](../DistributedAlgorithms/IteratedCrashFillings.lean#L103)

```lean
private theorem fills_neighbor_intersection {ι : Type*} [DecidableEq V]
    (B : Simplex n V) (C : ι → Simplex n V) (J : Finset ι)
    {k s : Nat} {tail : List Nat} (nonempty : J.Nonempty) (small : J.card ≤ s) (late : s ≤ k)
    (room : k + tail.sum + s < (ids B).card)
    (near : ∀ i ∈ J, (rows B \ rows (C i)).card ≤ 1 ∧ (rows (C i) \ rows B).card ≤ 1)
    (shorter : ShorterFill n V tail s) :
    Fills (coverIntersection J fun i D =>
      PathSupported (k :: tail) B D ∧ PathSupported (k :: tail) (C i) D) (s - J.card) := by
  let T (i : Option J) : Simplex n V := i.elim B fun j => C j.val
  let I := intersection T none
  let c := codimension T none
  have loss : c ≤ J.card := by
    simpa only [Fintype.card_coe] using neighbor_codimension T
      (fun i => (near i.val i.property).1) (fun i => (near i.val i.property).2)
  have paid : c ≤ k := loss.trans (small.trans late)
  have eq : (coverIntersection J fun i D =>
      PathSupported (k :: tail) B D ∧ PathSupported (k :: tail) (C i) D) =
      PathSupported ((k-c) :: tail) I := by
    funext D
    apply propext
    rw [← common_pathSupported_iff T none paid]
    obtain ⟨j,hj⟩ := nonempty
    constructor
    · intro all i
      cases i with
      | none => exact (all j hj).1
      | some a => exact (all a a.property).2
    · intro all a ha
      exact ⟨all none, all (some ⟨a,ha⟩)⟩
  rw [eq]
  -- After paying the loss, the residual survivor bound is still the largest
  -- parent population minus k. The attaching parent B already supplies room.
  have count : (ids I).card - (k - c) = (Finset.univ.sup fun i => (ids (T i)).card) - k :=
    residual_survivor_count T none paid
  have bound : (ids B).card ≤ Finset.univ.sup (fun i => (ids (T i)).card) :=
    Finset.le_sup (f := fun i => (ids (T i)).card) (Finset.mem_univ none)
  exact shorter I (k-c) (s-J.card) (Nat.sub_le ..) (by omega)
```

#### fills_prefix

Remove a maximal key to induct over finite prefixes. A strictly earlier neighbor covers every observation shared with the preceding outcomes.

[Lean source](../DistributedAlgorithms/IteratedCrashFillings.lean#L151)

```lean
/-- Remove a maximal key to induct over nondecreasing attachment order.
All strictly better legal codes are retained, regardless of how ties at
the maximum are broken. -/
private theorem fills_prefix [DecidableEq V] {S : Simplex n V} {h k s : Nat} {tail : List Nat}
    (pos : 0 < s) (late : s ≤ k) (room : h + (k + tail.sum) + s < (ids S).card)
    (shorter : ShorterFill n (V × Simplex n V) tail s)
    (K : Finset (Code n)) (inhabited : K.Nonempty) (legal : K ⊆ codes (ids S) h)
    (closed : ∀ b ∈ K, ∀ c ∈ codes (ids S) h, attachmentKey (ids S) c < attachmentKey (ids S) b →
      c ∈ K) :
    Fills (coverUnion K fun c => PathSupported (k :: tail) (interpret S c)) s := by
  classical
  let E (c : Code n) := PathSupported (k :: tail) (interpret S c)
  change Fills (coverUnion K E) s
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    obtain ⟨b,hb,maximal⟩ := K.exists_max_image (attachmentKey (ids S)) inhabited
    let J := K.erase b
    have better {a c} (ha : a ∈ K) (hc : c ∈ codes (ids S) h)
        (lt : attachmentKey (ids S) c < attachmentKey (ids S) a) : c ∈ J :=
      Finset.mem_erase.mpr ⟨fun eq => (not_lt_of_ge (maximal a ha)) (eq ▸ lt), closed a ha c hc lt⟩
    have split : coverUnion K E = fun D => coverUnion J E D ∨ E b D := by
      funext D
      apply propext
      constructor
      · rintro ⟨a,ha,face⟩
        by_cases eq : a = b
        · exact Or.inr (eq ▸ face)
        · exact Or.inl ⟨a, Finset.mem_erase.mpr ⟨eq,ha⟩, face⟩
      · rintro (⟨a,ha,face⟩ | face)
        · exact ⟨a, (Finset.mem_erase.mp ha).2, face⟩
        · exact ⟨b, hb, face⟩
    have hbLegal := mem_codes.mp (legal hb)
    have size : k + tail.sum + s < (ids (interpret S b)).card := outcome_room hbLegal (by omega)
    have right : Fills (E b) s := shorter _ k s le_rfl size
    rw [split]
    by_cases empty : J = ∅
    · simpa [empty, coverUnion] using right
    have prev := ih J (Finset.erase_ssubset hb) (Finset.nonempty_iff_ne_empty.mpr empty)
      (fun _ ha => legal (Finset.mem_erase.mp ha).2)
      (fun _ ha _ hc lt => better (Finset.mem_erase.mp ha).2 hc lt)
    have down (c) : Downward (E c) := path_down _ _
    apply fills_union pos (fun sub ⟨c,hc,face⟩ => ⟨c,hc,down c sub face⟩) (down b) prev right

    -- Filter the earlier prefix by the two directed differences of labeled rows.
    let near (c : Code n) := (facet S b \ facet S c).card ≤ 1 ∧ (facet S c \ facet S b).card ≤ 1
    let N := J.filter near
    let H (c : Code n) := fun D => E b D ∧ E c D
    have transport {a} (ha : a ∈ J) : ∃ c ∈ N, ∀ D, E a D → E b D → E c D := by
      obtain ⟨ne,haK⟩ := Finset.mem_erase.mp ha
      obtain ⟨c,hc,_,lt,neighbor,carry⟩ := ordered_transport (S := S)
        (mem_codes.mp (legal haK)) hbLegal ne (maximal a haK)
      have close : near c := by
        simpa only [near, namedRows_eq] using And.intro neighbor.2.1 neighbor.2.2.1
      exact ⟨c, Finset.mem_filter.mpr ⟨better hb hc lt, close⟩, carry k tail⟩
    have eq : (fun D => coverUnion J E D ∧ E b D) = coverUnion N H := by
      funext D
      apply propext
      constructor
      · rintro ⟨⟨a,ha,old⟩,new⟩
        obtain ⟨c,hc,carry⟩ := transport ha
        exact ⟨c, hc, new, carry D old new⟩
      · rintro ⟨c,hc,new,other⟩
        exact ⟨⟨c, (Finset.mem_filter.mp hc).1, other⟩, new⟩
    rw [eq]
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨c,hc,_⟩ := transport ha
    apply fills_finite_union N H (s-1) ⟨c,hc⟩
      (fun i _ _ _ sub face => ⟨down b sub face.1, down i sub face.2⟩)
    intro L sub nonempty small
    have cardLimit : s - 1 + 1 = s := by omega
    rw [cardLimit] at small ⊢
    exact fills_neighbor_intersection (interpret S b) (interpret S) L nonempty small late size
      (fun i hi => (Finset.mem_filter.mp (sub hi)).2) shorter
```

#### fills_pathSupported_replicate

With r ≥ 1 rounds of budget k, all cycles of s-vertex cells fill if s ≤ k and the starting population exceeds r·k+s.

[Lean source](../DistributedAlgorithms/IteratedCrashFillings.lean#L262)

```lean
/-- For a positive number of rounds with constant budget `k`, the total
budget is `r*k`. Cell cardinality `s` corresponds to augmented degree `s−1`. -/
theorem fills_pathSupported_replicate [DecidableEq V] {S : Simplex n V} {r k s : Nat}
    (positive : 0 < r) (late : s ≤ k) (room : r*k + s < (ids S).card) :
    Fills (PathSupported (List.replicate r k) S) s := by
  cases r with
  | zero => omega
  | succ r =>
    rw [List.replicate_succ]
    apply fills_pathSupported
    · simpa [List.sum_replicate_nat, Nat.succ_mul, Nat.add_comm k] using room
    · intro b hb
      exact (List.eq_of_mem_replicate hb).symm ▸ late
```

#### fills_pathSupported

A cycle of s-vertex cells bounds a chain of (s+1)-vertex cells supported on actual paths. Each later round must afford s crashes and the initial population must exceed the sum of budgets plus s.

[Lean source](../DistributedAlgorithms/IteratedCrashFillings.lean#L225)

```lean
/-- Every augmented mod-2 cycle of `s`-vertex cells fills in the actual
path support. The first round has arbitrary budget. Each later round
must afford `s`, and the total budgets plus `s` must be strictly below
the initial population. -/
theorem fills_pathSupported [DecidableEq V] {S : Simplex n V} {h s : Nat} {tail : List Nat}
    (room : h + tail.sum + s < (ids S).card) (late : ∀ b ∈ tail, s ≤ b) :
    Fills (PathSupported (h :: tail) S) s := by
  induction tail generalizing V h s with
  | nil =>
    have eq : PathSupported [h] S = Supported h S := funext fun _ => propext pathSupported_singleton
    rw [eq]
    simp only [List.sum_nil, Nat.add_zero] at room
    exact fills_supported (by omega)
  | cons k tail ih =>
    cases s with
    | zero =>
      obtain ⟨v,hv⟩ := pathSupported_vertex (h :: k :: tail) (S := S) (by omega)
      exact fills_zero_of_vertex hv
    | succ d =>
      let K := codes (ids S) h
      have eq : PathSupported (h :: k :: tail) S =
          coverUnion K (fun c => PathSupported (k :: tail) (interpret S c)) := by
        funext D
        apply propext
        rw [pathSupported_cons]
        constructor
        · rintro ⟨Q,run,face⟩
          obtain ⟨c,hc,rfl⟩ := reachable_iff_code.mp run
          exact ⟨c,hc,face⟩
        · rintro ⟨c,hc,face⟩
          exact ⟨_, reachable_interpret (mem_codes.mp hc), face⟩
      rw [eq]
      apply fills_prefix (Nat.succ_pos d) (late k (by simp)) (by simpa using room) ?_ K
        ⟨_, mem_codes.mpr (legal_clean (ids S) h)⟩ (fun _ hc => hc) (fun _ _ _ hc _ => hc)
      intro T b cellSize le enough
      exact ih enough fun a ha => le.trans (late a (List.mem_cons_of_mem _ ha))
```

<a id="input-carrier-fillings"></a>

## §7.1.3 · Filling cycles over input assignments · How can one possible crash connect eight different input assignments?

Three named processes exchange their inputs for one round. Each vertex records the receiver, its own value and the inputs it heard. An edge joins two observations that occur in one execution. The last column counts connected components minus one, the dimension of reduced H₀ over the two-element field.

| Values per process | Crash budget | Vertices | Edges | Reduced H₀ dimension |
| --- | --- | --- | --- | --- |
| 1 | 0 | 3 | 3 | 0 |
| 2 | 0 | 24 | 24 | 7 |
| 2 | 1 | 48 | 84 | 0 |

With two allowed values and reliable sends from all three processes, every receiver sees the complete assignment. Eight assignments give eight separate triangles. Allowing one process to crash before sending can hide where two assignments differ.

#### paletteCarrier

One full assignment uses only values from the palette. A single path from it witnesses all rows of the face.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L21)

```lean
/-- Every input, including that of a process which never sends, belongs to
the palette. All observed named histories share the assignment and the path. -/
def paletteCarrier (bs : List Nat) (A : Finset V) (D : Finset (Fin n × History n bs V)) : Prop :=
  ∃ x : Fin n → V, (∀ p, x p ∈ A) ∧ PathSupported bs (fun p => some (x p)) D
```

#### paletteCarrier_mono

Every assignment allowed by the smaller set still witnesses the same histories in the larger one.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L26)

```lean
/-- Enlarging the palette preserves the original witnesses. -/
theorem paletteCarrier_mono {bs : List Nat} {A B : Finset V} {D} (sub : A ⊆ B)
    (h : paletteCarrier (n := n) bs A D) : paletteCarrier bs B D := by
  obtain ⟨x, allowed, path⟩ := h
  exact ⟨x, fun p => sub (allowed p), path⟩
```

#### drop_disagreement

Take the common labeled entries of two assignments, then restore all available entries of the first except p. One unit of the first budget is saved.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L100)

```lean
private theorem drop_disagreement [DecidableEq V] {b : Nat} {tail : List Nat}
    {S T : Simplex n V} {p : Fin n} {D} (live : p ∈ ids S) (diff : S p ≠ T p)
    (left : PathSupported (b :: tail) S D) (right : PathSupported (b :: tail) T D) :
    PathSupported ((b-1) :: tail) (Function.update S p none) D := by
  rcases D.eq_empty_or_nonempty with rfl | observed
  · exact pathSupported_empty _ _
  let parents (i : Bool) := if i then T else S
  have each (i) : PathSupported (b :: tail) (parents i) D := by
    cases i <;> assumption
  let I := intersection parents false
  let c := codimension parents false
  have fits : c ≤ b := by
    by_contra! over
    exact observed.ne_empty ((common_pathSupported_iff_empty parents false over).mp each)
  have shared := (common_pathSupported_iff parents false fits).mp each
  have sub : Face I (Function.update S p none) := by
    intro q a row
    have both := (intersection_some_iff parents false q a).mp row
    have ne : q ≠ p := by
      rintro rfl
      exact diff ((both false).trans (both true).symm)
    rw [Function.update_of_ne ne]
    exact both false
  have dom : ids (Function.update S p none) = (ids S).erase p := by
    ext q
    by_cases eq : q = p <;> simp [mem_ids, Function.update, eq]
  have one := Finset.card_erase_add_one live
  have inside := sub.card_le
  have loss : (ids S).card - (ids I).card ≤ c :=
    Finset.le_sup (f := fun i => (ids (parents i)).card - (ids I).card) (Finset.mem_univ false)
  apply pathSupported_extend sub _ shared
  change b - c + ((ids (Function.update S p none)).card - (ids I).card) ≤ b - 1
  rw [dom] at inside ⊢
  omega
```

#### profile_overlap

With positive first budget, both input branches support exactly the faces reachable with p absent and the first budget decreased by one.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L176)

```lean
private theorem profile_overlap [DecidableEq V] {b : Nat} {tail : List Nat} (positive : 0 < b)
    (C : Fin n → Finset V) (p : Fin n) {L R : Finset V} (left : L.Nonempty)
    (right : R.Nonempty) (separate : Disjoint L R) :
    (fun D => profileCarrier (b :: tail) (Function.update C p L) D ∧
      profileCarrier (b :: tail) (Function.update C p R) D) =
      profileCarrier ((b-1) :: tail) (Function.update C p ∅) := by
  funext D
  apply propext
  constructor
  · rintro ⟨⟨S, hS, pathS⟩, T, hT, pathT⟩
    obtain ⟨pick, rest⟩ := selects_update_iff.mp hS
    obtain ⟨a, ha, rowS⟩ := (picks_nonempty left).mp pick
    obtain ⟨v, hv, rowT⟩ := (picks_nonempty right).mp (selects_update_iff.mp hT).1
    have disagree : S p ≠ T p := by
      rw [rowS, rowT, ne_eq, Option.some.injEq]
      exact fun eq => Finset.disjoint_left.mp separate ha (eq ▸ hv)
    exact ⟨Function.update S p none, selects_updated_entry (o := none) rfl rest,
      drop_disagreement (mem_ids.mpr ⟨a, rowS⟩) disagree pathS pathT⟩
  · rintro ⟨S, hS, path⟩
    obtain ⟨pick, rest⟩ := selects_update_iff.mp hS
    have absent : S p = none := by
      cases row : S p <;> simp_all [Picks]
    have extend (A : Finset V) (inh : A.Nonempty) :
        profileCarrier (b :: tail) (Function.update C p A) D := by
      obtain ⟨a, ha⟩ := inh
      exact ⟨Function.update S p (some a), selects_updated_entry (o := some a) ha rest,
        restore_entry positive absent a path⟩
    exact ⟨extend L left, extend R right⟩
```

#### fills_profile

Induction on the total number of allowed entries glues the two sides along their shared faces. The room bound counts the processes present in this intermediate problem.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L236)

```lean
private theorem fills_profile [DecidableEq V] (C : Fin n → Finset V) {b s : Nat} {tail : List Nat}
    (first : s ≤ b) (late : ∀ k ∈ tail, s ≤ k) (room : b + tail.sum + s < (present C).card) :
    Fills (profileCarrier (b :: tail) C) s := by
  induction C using (measure (entryCount (n := n) (V := V))).wf.induction generalizing b s with
  | h C ih =>
    obtain ⟨S, hS⟩ := exists_selection C
    have size : b + tail.sum + s < (ids S).card := by rwa [ids_selection hS]
    -- In augmented degree −1 it suffices to exhibit one supported vertex.
    by_cases zero : s = 0
    · subst s
      obtain ⟨v, hv⟩ := pathSupported_vertex (b :: tail) (S := S) (by omega)
      exact fills_zero_of_vertex (v := v) ⟨S, hS, hv⟩
    by_cases single : ∀ p, (C p).card ≤ 1
    · have fixed : profileCarrier (b :: tail) C = PathSupported (b :: tail) S := by
        funext D
        apply propext
        constructor
        · rintro ⟨T, hT, path⟩
          rwa [selection_unique single hT hS] at path
        · exact fun path => ⟨S, hS, path⟩
      rw [fixed]
      exact fills_pathSupported size late
    push Not at single
    obtain ⟨p, many⟩ := single
    obtain ⟨a, ha, v, hv, diff⟩ := Finset.one_lt_card.mp many
    let R := (C p).erase a
    have occupied : (C p).Nonempty := ⟨a, ha⟩
    have right : R.Nonempty := ⟨v, Finset.mem_erase.mpr ⟨diff.symm, hv⟩⟩
    have cover : C p = {a} ∪ R := by rw [Finset.singleton_union, Finset.insert_erase ha]
    have disjoint : Disjoint {a} R := by simp [R]
    -- Both pieces keep every present name. Each has fewer allowed entries.
    have side (A : Finset V) (inh : A.Nonempty) (lt : A.card < (C p).card) :
        Fills (profileCarrier (b :: tail) (Function.update C p A)) s := by
      apply ih _ (entryCount_update_lt C p lt) first late
      rwa [present_update C p occupied inh]
    rw [profile_union _ C p (Finset.singleton_nonempty a) right cover]
    apply fills_union (s := s) (by omega) (profile_down _ _) (profile_down _ _)
      (side {a} (Finset.singleton_nonempty a) (by simpa using many))
      (side R right (Finset.card_erase_lt_of_mem ha))
    -- The overlap loses one name and one unit of first-round budget.
    -- Gluing asks it to fill cells with one fewer vertex.
    rw [profile_overlap (by omega) C p (Finset.singleton_nonempty a) right disjoint]
    apply ih _ (entryCount_update_lt C p (by simpa using Finset.card_pos.mpr occupied))
      (by omega) (fun k hk => (Nat.sub_le s 1).trans (late k hk))
    have live : p ∈ present C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, occupied⟩
    have one := Finset.card_erase_add_one live
    rw [present_drop]
    omega
```

#### fills_palette

Every round must afford the cell size s. The total budget plus s must be strictly less than the number of processes.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L287)

```lean
/-- For a nonempty palette, every augmented mod-2 cycle of s-vertex cells
bounds in the palette's path carrier. Each round can spend s crashes and
the total scheduled losses leave strictly more than s initial names. -/
theorem fills_palette [DecidableEq V] (A : Finset V) (inh : A.Nonempty) {b s : Nat}
    {tail : List Nat} (first : s ≤ b) (late : ∀ k ∈ tail, s ≤ k) (room : b + tail.sum + s < n) :
    Fills (paletteCarrier (n := n) (b :: tail) A) s := by
  let C := fun _ : Fin n => A
  have full : profileCarrier (b :: tail) C = paletteCarrier (b :: tail) A := by
    funext D
    apply propext
    constructor
    · rintro ⟨S, allowed, path⟩
      choose x hx row using fun p => (picks_nonempty inh).mp (allowed p)
      exact ⟨x, hx, (funext row : S = fun p => some (x p)) ▸ path⟩
    · rintro ⟨x, hx, path⟩
      exact ⟨fun p => some (x p), fun p => hx p, path⟩
  rw [← full]
  apply fills_profile C first late
  simpa [present, C, inh] using room
```

#### fills_palette_replicate

With r positive rounds of budget k, s ≤ k and r·k+s < n suffice for the filling.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L307)

```lean
/-- Constant budget k, positive depth r and cell cardinality s. -/
theorem fills_palette_replicate [DecidableEq V] (A : Finset V) (inh : A.Nonempty) {r k s : Nat}
    (positive : 0 < r) (cells : s ≤ k) (room : r*k + s < n) :
    Fills (paletteCarrier (n := n) (List.replicate r k) A) s := by
  cases r with
  | zero => omega
  | succ r =>
    rw [List.replicate_succ]
    apply fills_palette A inh cells
    · intro b hb
      exact (List.eq_of_mem_replicate hb).symm ▸ cells
    · simpa [List.sum_replicate_nat, Nat.succ_mul, Nat.add_comm k] using room
```

#### fills_palette_floor

For k > 0 and positive ⌊f/k⌋, the textbook population bound gives room for every s ≤ k.

[Lean source](../DistributedAlgorithms/InputCarrierFillings.lean#L320)

```lean
/-- At positive depth ⌊f/k⌋ the textbook population bound is sufficient
for the room inequality. The cell-size hypothesis is still required. -/
theorem fills_palette_floor [DecidableEq V] (A : Finset V) (inh : A.Nonempty) {f k s : Nat}
    (budget : 0 < k) (positive : 0 < f/k) (cells : s ≤ k) (population : f+k+1 ≤ n) :
    Fills (paletteCarrier (n := n) (List.replicate (f/k) k) A) s := by
  apply fills_palette_replicate A inh positive cells
  have spent : f/k * k ≤ f := (Nat.le_div_iff_mul_le budget).mp le_rfl
  omega
```

<a id="set-agreement-lower-bound"></a>

## §7.1.3 · Round lower bound for k-set agreement · How can a survivor learn about a packet that missed it?

Processes 0, 1 and 2 start with inputs 1, 2 and 1. Process 2 stops during its first send. In the middle row its packet reaches only process 0. Both survivors exchange their complete first-round views in round two. A 1 in an observation column means the specified inbox contains process 2’s original entry.

| Final packets delivered | 0 heard 2 in round 1 | 1 heard 2 in round 1 | 1 sees 2 in 0’s view in round 2 |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 1 | 1 | 0 | 1 |
| 2 | 1 | 1 | 1 |

Process 2 sends nothing in round two. The entry visible through process 0 records a particular first-round delivery. Both survivors’ histories must agree with one schedule and the same directed sends.

#### round_lower_bound

For every safe protocol, one admissible execution leaves a permanent survivor without a decision through boundary ⌊f/k⌋.

[Lean source](../DistributedAlgorithms/SetAgreementLowerBound.lean#L52)

```lean
/-- For any safe deterministic protocol and any k+1 distinct input labels,
some execution with at most f stops has a permanent survivor with no decision
at any boundary through ⌊f/k⌋. Safety includes decisions by later casualties.
The statement requires no termination assumption or finiteness of the input type. -/
theorem round_lower_bound (labels : Fin (k+1) ↪ V) (hk : 0 < k) (room : f+k+1 ≤ n)
    (P : Protocol n V X M) (safe : SetAgreementSafety P f k) :
    ∃ (e : Execution n V) (p : Fin n), (stopped e.stop).length ≤ f ∧ e.stop p = none ∧
      ∀ t ≤ f/k, event completeNetwork P e t p = none := by
  classical
  by_cases small : f < k
  · obtain ⟨e, p, free, budget, absent⟩ := (lower_bound_of_lt P safe small room labels).2
    exact ⟨e, p, budget, free p, absent⟩
  · have positive := Nat.div_pos (Nat.le_of_not_gt small) hk
    obtain ⟨K⟩ := carrier_chains labels hk positive room
    exact decision_obstruction labels K P safe
```

#### facet_cycle

Map lower-dimensional input faces to their previously chosen chains. The boundary of the sum on the facets is the image of a double boundary and vanishes.

[Lean source](../DistributedAlgorithms/SetAgreementPaletteChains.lean#L28)

```lean
private theorem facet_cycle {P : Finset I → Finset U → Prop} {d : Nat}
    (K : Skeleton P d) (A : Finset I) (size : A.card = d+1) :
    boundary (∑ a ∈ A, K.chain (A.erase a)) = 0 := by
  let F := Finsupp.linearCombination (ZMod 2) K.chain
  have basis (B : Finset I) : F (cell B) = K.chain B := by simp [F, cell]
  calc
    _ = ∑ a ∈ A, F (boundary (cell (A.erase a))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [K.commutes _ (by simp [Finset.card_erase_of_mem ha, size]), boundary_cell, map_sum]
      simp only [basis]
    _ = F (boundary (boundary (cell A))) := by rw [boundary_cell A, map_sum, map_sum]
    _ = 0 := by rw [boundary_boundary, map_zero]
```

#### palette_face_chains

An odd singleton chain starts the construction. Each larger face fills the sum of its facets inside the carrier for that same input palette.

[Lean source](../DistributedAlgorithms/SetAgreementPaletteChains.lean#L153)

```lean
/-- At positive depth, the floor-budget carriers support a family with
integer incidence witnesses, odd augmentation, and one whole path and
complete palette assignment for each cell. -/
theorem palette_face_chains {n f k : Nat} {V : Type*} [DecidableEq V] (labels : Fin (k+1) ↪ V)
    (hk : 0 < k) (positive : 0 < f/k) (room : f+k+1 ≤ n) :
    let bs := List.replicate (f/k) k
    ∃ K : SetAgreementDecisions.FaceChains (Fin (k+1)) (Fin n × History n bs V),
      ∀ A, A.Nonempty → ∀ C ∈ K.cells A, paletteCarrier bs (A.map labels) C := by
  classical
  let bs := List.replicate (f/k) k
  let P (A : Finset (Fin (k+1))) := paletteCarrier (n := n) bs (A.map labels)
  have emptyCell (A) (ha : A.Nonempty) : P A ∅ := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨fun _ => labels i, fun _ => Finset.mem_map_of_mem _ hi, pathSupported_empty _ _⟩
  have fits (A : Finset (Fin (k+1))) : A.card ≤ k+1 := by simpa using A.card_le_univ
  obtain ⟨K⟩ := skeleton_exists P emptyCell
    (fun sub => paletteCarrier_mono (Finset.map_subset_map.mpr sub))
    (fun A ne => fills_palette_floor (A.map labels) ne.map hk positive (by have := fits A; omega) room)
    (k+1)
  refine ⟨{ cells := fun A => (K.chain A).support
            dimension := fun A _ C hC => (K.supported A (fits A) C hC).1
            augmentation := ?_
            incidence := ?_ }, fun A ne C hC => (K.supported A (fits A) C hC).2 ne⟩
  · intro a
    have eq : boundary (K.chain {a}) = cell ∅ := by simpa [K.empty] using K.commutes {a} (fits _)
    have nonzero : boundary (K.chain {a}) ≠ 0 := by simp [eq, cell]
    have odd := (vertex_cycle_iff_even _ ((K.supported {a} (fits _)).mono
      (fun C h => by simpa using h.1))).not.mp nonzero
    rw [Nat.even_iff] at odd
    omega
  · intro A _
    apply incidence_of_parity
    intro D
    rw [← reduce_count, ← reduce_count, reduce_boundary, map_sum, K.commutes A (fits A)]
    simp only [reduce_support]
```

#### incidence_of_parity

Equal parity at each facet lets pairs be added to each multiset until the two multiplicities agree exactly.

[Lean source](../DistributedAlgorithms/SetAgreementPaletteChains.lean#L105)

```lean
/-- Add the opposite side's pairs to each multiset. Equal parity then
gives an equality of natural multiplicities at every face. -/
theorem incidence_of_parity (l r : Multiset α)
    (h : ∀ a, (l.count a : ZMod 2) = (r.count a : ZMod 2)) :
    ∃ L R : Multiset α, l + (L + L) = r + (R + R) := by
  refine ⟨halfCounts r, halfCounts l, Multiset.ext.mpr fun a => ?_⟩
  have parity := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp (h a)
  simp only [Multiset.count_add, halfCounts, Finsupp.count_toMultiset, Finsupp.mapRange_apply,
    Multiset.toFinsupp_apply]
  omega
```

#### appendOutcome

Retain earlier stop times, stop newly lost names at the current boundary, and copy this round’s receiver-specific final sends.

[Lean source](../DistributedAlgorithms/SetAgreementPathReplay.lean#L22)

```lean
/-- Stop a previously permanent sender at this boundary if it disappears.
At that boundary its final sends are read from the receiver-indexed views. -/
def appendOutcome (e : Execution n V) (t : Nat) (Q : Output n L) : Execution n V where
  input := e.input
  stop p := match e.stop p with
    | some d => some d
    | none => if (Q p).isSome then none else some t
  fragment j := if j = t then viewFragment Q t else e.fragment j
```

#### histories_append_prefix

Extending the execution with the next outcome preserves every receiver’s history through the old boundary.

[Lean source](../DistributedAlgorithms/SetAgreementPathReplay.lean#L40)

```lean
/-- Every named history at every earlier boundary is preserved. -/
theorem histories_append_prefix (e : Execution n V) (Q : Output n L) (t j : Nat) (h : j ≤ t) :
    histories (appendOutcome e t Q) j = histories e j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have earlier : j < t := by omega
    have inbox (p) : received (histories e j) (appendOutcome e t Q).stop
        (appendOutcome e t Q).fragment j p = received (histories e j) e.stop e.fragment j p := by
      funext u
      simp only [received, emitted_prefix e Q earlier]
    funext p
    simp only [histories, step, ih earlier.le, live_prefix e Q h, inbox]
    rfl
```

#### realize_path

The constructed execution keeps the original assignment, spends at most the sum of the round budgets and reproduces every endpoint row with the same history conversion.

[Lean source](../DistributedAlgorithms/SetAgreementPathReplay.lean#L205)

```lean
/-- Realize the *entire* endpoint on the original input assignment. Every
stop lies in one of the rounds traversed, so every final row stays permanent. -/
theorem realize_path (x : Fin n → V) (bs : List Nat) {r : Nat} (len : bs.length = r) {T}
    (path : Path bs (fun p => some (x p)) T) : ∃ e : Execution n V,
      e.input = x ∧ (stopped e.stop).length ≤ bs.sum ∧
      (∀ p, e.stop p = none ↔ (T p).isSome) ∧
      ∀ p, histories e r p = (T p).map (timedHistory bs len) := by
  obtain ⟨e, inputs, past, budget, _, endpoint⟩ :=
    replay_from bs (faultFree x) 0 r (by omega) (by simp [PastStops, faultFree]) path
  change ∀ p, histories e r p = (T p).map (timedHistory bs len) at endpoint
  refine ⟨e, inputs, by simpa [stopped, faultFree] using budget, ?_, endpoint⟩
  intro p
  have dom := histories_domain e r p
  rw [endpoint] at dom
  rw [Option.isSome_map] at dom
  cases hs : e.stop p with
  | none => simpa [live, hs] using dom.symm
  | some d => simpa [live, hs, Nat.not_le.mpr (past p d hs)] using dom.symm
```

#### carrier_chains

All vertices in one cell have distinct names and occur together in one execution whose entire input assignment uses the cell’s permitted palette.

[Lean source](../DistributedAlgorithms/SetAgreementLowerBound.lean#L23)

```lean
/-- At positive depth the carried family is independent of the protocol.
Every cell has one execution and every input of that execution is on its face. -/
theorem carrier_chains [DecidableEq V] (labels : Fin (k+1) ↪ V)
    (hk : 0 < k) (positive : 0 < f/k) (room : f+k+1 ≤ n) :
    Nonempty (CarrierChains (Fin n × History n (List.replicate (f/k) k) V) n f k (f/k) labels) := by
  let bs := List.replicate (f/k) k
  have len : bs.length = f/k := List.length_replicate
  obtain ⟨K, support⟩ := palette_face_chains labels hk positive room
  refine ⟨{ toFaceChains := K
            vertex := fun v => (v.1, timedHistory bs len v.2)
            distinct := ?_
            realize := ?_ }⟩
  · intro A ne C hC
    obtain ⟨_, _, T, _, sub⟩ := support A ne C hC
    rintro ⟨p, a⟩ ha ⟨q, b⟩ hb (eq : p = q)
    subst q
    exact Prod.ext rfl (Option.some.inj ((mem_rows.mp (sub ha)).symm.trans (mem_rows.mp (sub hb))))
  · intro A ne C hC
    obtain ⟨x, allowed, T, path, sub⟩ := support A ne C hC
    obtain ⟨e, inputs, budget, _, endpoint⟩ := realize_path x bs len path
    have spent : bs.sum ≤ f := by
      simpa [bs, List.sum_replicate_nat] using Nat.div_mul_le_self f k
    refine ⟨e, budget.trans spent, ?_, ?_⟩
    · intro p
      obtain ⟨i, hi, value⟩ := Finset.mem_map.mp (allowed p)
      exact ⟨i, hi, inputs ▸ value.symm⟩
    · rintro ⟨p, a⟩ ha
      simp [endpoint p, mem_rows.mp (sub ha)]
```

<a id="byz-approx-agreement"></a>

## §7.2 · Byzantine approximate agreement · How do four observers turn conflicting reports into one value?

Five named processes have inputs 0, 10, 20, 30 and 40. Process 4 is Byzantine. It reports −90 to observers 0 and 2, and 90 to observers 1 and 3. The default for an invalid report or an unresolved majority is −40. Follow the instance for origin 4 through two EIG rounds.

| Observer | First report from 4 | EIG result for 4 | Decision after round 3 |
| --- | --- | --- | --- |
| 0 | -90 | -40 | 20 |
| 1 | 90 | -40 | 20 |
| 2 | -90 | -40 | 20 |
| 3 | 90 | -40 | 20 |

The four honest origins contribute 0, 10, 20 and 30 in every resolved vector. Sorting the five resolved values in descending order gives 30, 20, 10, 0, −40. Each observer selects the second entry.

#### initialValue

Each named port supplies one value. An invalid slot uses the common fallback.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L26)

```lean
/-- Each named port contributes one value, including the recipient's self-copy. -/
def initialValue (e : Execution n V) (origin recipient : Fin n) : V :=
  let received := if e.good origin then [some (e.input origin)] else e.faultyInitial origin recipient
  (ByzantineTree.normalizeSlot received).getD e.fallback
```

#### slotExecution

Each recipient starts this origin’s EIG instance with the value it received from that origin.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L35)

```lean
/-- The recipients' first-round slots for one origin are the inputs to its EIG instance. -/
def slotExecution (e : Execution n V) (origin : Fin n) : ByzantineTree.Execution n V where
  input := initialValue e origin
  good := e.good
  fallback := e.fallback
  faultyWire := e.faultyWire origin
```

#### decisionVector_agreement

EIG agreement makes each coordinate identical at every honest receiver.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L48)

```lean
/-- At honest recipients every coordinate agrees, including coordinates of faulty origins. -/
theorem decisionVector_agreement [DecidableEq V] (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (p q : Fin n) (hp : e.good p = true) (hq : e.good q = true) :
    decisionVector e f p = decisionVector e f q := by
  funext origin
  exact ByzantineTree.agreement (slotExecution e origin) f size budget p q hp hq
```

#### slotDecision_honest

All honest processes receive the same value from an honest sender, so its consensus instance preserves that value.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L56)

```lean
/-- Honest unanimity in an honest origin's instance preserves that origin's input. -/
theorem slotDecision_honest [DecidableEq V] (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (origin q : Fin n) (ho : e.good origin = true) (hq : e.good q = true) :
    slotDecision e f origin q = e.input origin :=
  ByzantineTree.honest_unanimity (slotExecution e origin) f size budget (e.input origin)
    (fun p _ => initialValue_honest e origin p ho) q hq
```

#### rank_bounds

The chosen entry and the entries above it contain more than f names. The suffix starting at that entry also contains more than f names.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L67)

```lean
theorem rank_bounds (size : 3 * f < n) : f < rank n ∧ rank n ≤ n - f := by
  unfold rank
  omega
```

#### sortedValues_perm

Sorting retains one entry per sender, even when several senders supply the same value.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L79)

```lean
theorem sortedValues_perm (values : Fin n → V) :
    (sortedValues values).Perm ((List.finRange n).map values) :=
  List.mergeSort_perm _ _
```

#### decision_hull

Two honest origins witness a lower and an upper bound on the selected value.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L157)

```lean
/-- The chosen value lies between two actual honest inputs. -/
theorem decision_hull (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (q : Fin n) (hq : e.good q = true) :
    ∃ lo hi, e.good lo = true ∧ e.good hi = true ∧
      e.input lo ≤ decision e f q ∧ decision e f q ≤ e.input hi := by
  obtain ⟨lo, hi, hlo, hhi, below, above⟩ :=
    rankedValue_hull (decisionVector e f q) e.good size budget
  refine ⟨lo, hi, hlo, hhi, ?_, ?_⟩
  · rw [← slotDecision_honest e size budget lo q hlo hq]
    exact below
  · rw [← slotDecision_honest e size budget hi q hhi hq]
    exact above
```

#### termination

No decision is visible before the initial round and f+1 EIG rounds have finished. The result is visible thereafter.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L182)

```lean
theorem termination (e : Execution n V) (f : Nat) (q : Fin n) :
    (∀ t < f + 2, observe e f t q = none) ∧
    (∀ t ≥ f + 2, observe e f t q = some (decision e f q)) :=
  ⟨fun _ h => by simp [observe, Nat.not_le_of_gt h], fun _ h => by simp [observe, h]⟩
```

#### solves_approximate_agreement

All honest observers decide the same real number in the honest input interval within f+2 rounds.

[Lean source](../DistributedAlgorithms/ByzApproxAgreement.lean#L189)

```lean
/-- Theorem 7.15. A common real decision in the honest input interval is fixed
from boundary f + 2 and satisfies every positive agreement tolerance. -/
theorem solves_approximate_agreement (e : Execution n ℝ) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ d lo hi, e.good lo = true ∧ e.good hi = true ∧ e.input lo ≤ d ∧ d ≤ e.input hi ∧
      (∀ q, e.good q = true → decision e f q = d ∧
        (∀ t < f + 2, observe e f t q = none) ∧ (∀ t ≥ f + 2, observe e f t q = some d)) ∧
      ∀ p q, e.good p = true → e.good q = true → dist (decision e f p) (decision e f q) ≤ ε := by
  obtain ⟨p, _, hp⟩ := honest_among e.good budget (List.finRange n) (List.nodup_finRange n)
    (by rw [List.length_finRange]; omega)
  obtain ⟨lo, hi, hlo, hhi, below, above⟩ := decision_hull e size budget p hp
  refine ⟨decision e f p, lo, hi, hlo, hhi, below, above, ?_, ?_⟩
  · intro q hq
    have eq := agreement e size budget q p hq hp
    exact ⟨eq, (termination e f q).1, fun t ht => eq ▸ (termination e f q).2 t ht⟩
  · intro q r hq hr
    simpa only [agreement e size budget q r hq hr, dist_self] using positive.le
```

<a id="converge-approx-agreement"></a>

## §7.2 · ConvergeApproxAgreement · When can an honest observer stop averaging?

Three honest processes start with 0, 2 and 4. A fourth, faulty process sends them 2, 64 and −8 respectively in round one, then omits all its reports. The omission default is 0 and the tolerance is 2. The final column shows a decision only once the observer reaches its own deadline.

| Round | Observer | Estimate | Deadline | Decision |
| --- | --- | --- | --- | --- |
| 1 | 0 | 2 | 1 | 2 |
| 1 | 1 | 3 | 5 | — |
| 1 | 2 | 1 | 3 | — |
| 3 | 2 | 3/2 | 3 | 3/2 |
| 5 | 1 | 3/2 | 5 | 3/2 |

Observer 0 announces its decision 2 with a halt tag in round 2. Observer 2 still uses that stored 2 in round 3, when the sender is silent. The values decided at rounds 1, 3 and 5 all lie between 1½ and 2.

#### Execution

One static set of faulty names, a positive tolerance and an input at each node determine the admissible executions.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L32)

```lean
structure Execution (n f : ℕ) (V : Type*) [Zero V] [LT V] where
  input : Fin n → V
  bad : Finset (Fin n)
  faulty : ℕ → Fin n → Fin n → Wire V
  fallback : ℕ → Fin n → Fin n → V
  ε : V
  positive : 0 < ε
  size : 3 * f < n
  budget : bad.card ≤ f
```

#### ranked_hull

A sorted rank with enough names on either side cannot lie outside the honest range. Equal values retain their separate sender names.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L59)

```lean
/-- A trimmed rank is bracketed by entries at honest sender names. -/
theorem ranked_hull (x : Fin n → V) (bad : Finset (Fin n)) (budget : bad.card ≤ f)
    (i : Fin n) (low : f ≤ i.val) (high : i.val + f < n) :
    ∃ a ∉ bad, ∃ b ∉ bad, x a ≤ ranked x i ∧ ranked x i ≤ x b := by
  obtain ⟨a, ha, ga⟩ := some_outside (names x (Finset.Iic i)) bad (by simp [names]; omega)
  obtain ⟨b, hb, gb⟩ := some_outside (names x (Finset.Ici i)) bad (by simp [names]; omega)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hb
  exact ⟨_, ga, _, gb, Tuple.monotone_sort x (Finset.mem_Iic.mp hj),
    Tuple.monotone_sort x (Finset.mem_Ici.mp hk)⟩
```

#### rank_shift

Two named observations that agree at every honest sender can differ at no more than f names. A sorted value in one is bounded by a shifted rank in the other.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L70)

```lean
/-- Losing at most the faulty names shifts an order statistic by at most f.
The larger prefix in y supplies more than i honest names; they cannot all
occupy the i positions strictly preceding i in x. -/
theorem rank_shift (x y : Fin n → V) (bad : Finset (Fin n)) (budget : bad.card ≤ f)
    (same : ∀ p ∉ bad, x p = y p) (i j : Fin n) (gap : i.val + f ≤ j.val) :
    ranked x i ≤ ranked y j := by
  by_contra! reversed
  let initialNames := names y (Finset.Iic j)
  have fits : initialNames \ bad ⊆ names x (Finset.Iio i) := by
    intro p hp
    obtain ⟨hs, good⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨l, hl, he⟩ := Finset.mem_map.mp hs
    let k := (Tuple.sort x).symm p
    have hx : Tuple.sort x k = p := Equiv.apply_symm_apply ..
    apply Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr ?_, hx⟩
    by_contra! hik
    have h₁ := Tuple.monotone_sort x hik
    have h₂ := Tuple.monotone_sort y (Finset.mem_Iic.mp hl)
    change ranked x i ≤ x (Tuple.sort x k) at h₁
    change y (Tuple.sort y l) ≤ ranked y j at h₂
    change Tuple.sort y l = p at he
    rw [hx, same p good, ← he] at h₁
    exact reversed.not_ge (h₁.trans h₂)
  have h₁ := Finset.card_le_card fits
  have h₂ := Finset.card_le_card_sdiff_add_card (s := initialNames) (t := bad)
  simp [initialNames, names] at h₁ h₂
  omega
```

#### interleaving

The stride between consecutive selected ranks absorbs the maximum displacement caused by faulty senders.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L108)

```lean
theorem interleaving (x y : Fin n → V) (bad : Finset (Fin n)) (budget : bad.card ≤ f)
    (same : ∀ p ∉ bad, x p = y p) (size : 3 * f < n) (i j : Fin (count n f))
    (step : j.val = i.val + 1) : selected x size i ≤ selected y size j := by
  apply rank_shift x y bad budget same
  simp [index, step, Nat.add_mul, Nat.add_assoc]
```

#### update_sub_le

The sum of the interleaved differences is bounded by the old width. Division by the sample count bounds the difference of the two averages.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementRanks.lean#L154)

```lean
/-- Lemma 7.17. With all honest slots in [a,b], the difference of two
updated estimates is at most (b-a)/c. -/
theorem update_sub_le (x y : Fin n → V) (size : 3 * f < n) (hf : 0 < f)
    (bad : Finset (Fin n)) (budget : bad.card ≤ f) (same : ∀ p ∉ bad, x p = y p)
    {a b : V} (bounds : ∀ p ∉ bad, a ≤ x p ∧ x p ≤ b) :
    update x size - update y size ≤ (b-a) / count n f := by
  have key := sum_sub_le_endpoints (selected x size) (selected y size)
    (fun i => interleaving x y bad budget same size i.castSucc i.succ rfl)
  have bound_y : ∀ p ∉ bad, a ≤ y p ∧ y p ≤ b := fun p hp => same p hp ▸ bounds p hp
  simp only [update, ite_eq_right hf.ne', mean, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact key.trans (sub_le_sub (selected_mem x size bad budget bounds _).2
    (selected_mem y size bad budget bound_y _).1)
```

#### diameter_le_fullWidth

Every honest input occupies a named first-round slot. Each local full width therefore bounds the honest input diameter.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L90)

```lean
theorem diameter_le_fullWidth (q : Fin n) : diameter e e.input ≤ fullWidth e q := by
  obtain ⟨a, ha, h₁⟩ := lower_attained e e.input
  obtain ⟨b, hb, h₂⟩ := upper_attained e e.input
  simpa only [diameter, h₁, h₂, firstSlots_honest e q a ha, firstSlots_honest e q b hb]
    using firstSlots_sub_le e q b a
```

#### deadline_width

Each process uses its own first-round width and the guaranteed rate to bound its finite decision round.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L118)

```lean
theorem deadline_width (q : Fin n) (hf : 0 < f) :
    fullWidth e q ≤ e.ε * (count n f : V)^(deadline e q) := by
  simpa [deadline, hf] using (Nat.find_spec (clock_exists e q hf)).2
```

#### honest_slot

An honest sender’s effective slot still equals its estimate after a halt announcement, including later rounds without a packet.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L189)

```lean
/-- Every honest effective entry equals the previous boundary's local value,
including in the tag round and every silent round that follows. -/
theorem honest_slot (t : ℕ) (q p : Fin n) (hp : p ∉ e.bad) :
    slots e t (run e t) q p = (run e t).value p := by
  rw [slots, honest_memory e t q p hp, transmit_run]
  rcases lt_trichotomy t (deadline e p) with h | h | h
  · simp [hp, h, h.not_gt, effective]
  · simp [hp, h, effective]
  · simp [h, effective]
```

#### decision_at_deadline

Before its deadline the observer has no decision. From that boundary onward the local decision stays at the estimate computed there.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L231)

```lean
theorem decision_at_deadline (q : Fin n) :
    (∀ t < deadline e q, observe e t q = none) ∧
      ∀ t ≥ deadline e q, observe e t q = some ((run e (deadline e q)).value q) := by
  exact ⟨fun t ht => by simp [observe, ht.not_ge],
    fun t ht => by simp [observe, ht, value_frozen e q ht]⟩
```

#### solves_approximate_agreement

Each honest process eventually decides within the honest input interval. Any two honest decisions differ by at most the chosen tolerance.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreement.lean#L69)

```lean
/-- Theorem 7.20. Every honest observer decides at its finite positive local
deadline, keeps that value, and decides in the actual honest input hull.
Decisions from any two honest observers are within ε, even at unequal clocks. -/
theorem solves_approximate_agreement (e : Execution n f ℝ) :
    ∃ lo ∉ e.bad, ∃ hi ∉ e.bad,
      (∀ q ∉ e.bad, 0 < deadline e q ∧
        (e.input lo ≤ decision e q ∧ decision e q ≤ e.input hi) ∧
        (∀ t < deadline e q, observe e t q = none) ∧
        (∀ t ≥ deadline e q, observe e t q = some (decision e q))) ∧
      ∀ p ∉ e.bad, ∀ q ∉ e.bad, dist (decision e p) (decision e q) ≤ e.ε := by
  obtain ⟨lo, hlo, low⟩ := lower_attained e e.input
  obtain ⟨hi, hhi, high⟩ := upper_attained e e.input
  refine ⟨lo, hlo, hi, hhi, ?_, ?_⟩
  · intro q hq
    have bounds := decision_in_hull e q hq (Nat.zero_le _)
    change lower e e.input ≤ decision e q ∧ decision e q ≤ upper e e.input at bounds
    rw [low, high] at bounds
    exact ⟨deadline_pos e q, bounds, decision_at_deadline e q⟩
  · intro p hp q hq
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [decision_sub_le e q p hq hp], decision_sub_le e p q hp hq⟩
```

#### boundary_mem_previous

An honest observer’s next estimate remains within the previous honest endpoints, including a frozen estimate.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L44)

```lean
theorem boundary_mem_previous (t : ℕ) (q : Fin n) (hq : q ∉ e.bad) :
    lower e (run e t).value ≤ (run e (t+1)).value q ∧
      (run e (t+1)).value q ≤ upper e (run e t).value := by
  rw [value_succ]
  split
  · apply update_mem _ e.size e.bad e.budget
    intro p hp
    rw [honest_slot e t q p hp]
    exact honest_bounds e _ hp
  · exact honest_bounds e _ hq
```

#### diameter_succ_le

Through the first honest decision, every honest process updates and the new diameter is at most the old diameter divided by c.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L67)

```lean
theorem diameter_succ_le (hf : 0 < f) {t : ℕ} (active : t < firstDeadline e) :
    diameter e (run e (t+1)).value ≤ diameter e (run e t).value / count n f := by
  obtain ⟨a, ha, low⟩ := lower_attained e (run e (t+1)).value
  obtain ⟨b, hb, high⟩ := upper_attained e (run e (t+1)).value
  rw [diameter, low, high, value_succ, value_succ,
    ite_eq_left (active.trans_le (deadline_between e hb).1),
    ite_eq_left (active.trans_le (deadline_between e ha).1)]
  apply update_sub_le _ _ e.size hf e.bad e.budget
  · intro p hp
    rw [honest_slot e t b p hp, honest_slot e t a p hp]
  · intro p hp
    rw [honest_slot e t b p hp]
    exact honest_bounds e _ hp
```

#### iterated_diameter

Iterating the one-round estimate bounds the diameter by its initial value divided by c to the power t while updates continue.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L81)

```lean
theorem iterated_diameter (hf : 0 < f) {t : ℕ} (through : t ≤ firstDeadline e) :
    diameter e (run e t).value ≤ diameter e e.input / (count n f : V)^t := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
    rw [pow_succ, ← div_div]
    exact (diameter_succ_le e hf (by omega)).trans
      (div_le_div_of_nonneg_right (ih (by omega)) (Nat.cast_nonneg _))
```

#### diameter_at_firstDeadline

The first honest deadline is sufficient for the actual honest diameter to be at most ε.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L105)

```lean
/-- By this boundary the diameter meets the tolerance. It may have met it
earlier, including before any decision. -/
theorem diameter_at_firstDeadline : diameter e (run e (firstDeadline e)).value ≤ e.ε := by
  obtain ⟨q, _, first⟩ := firstDeadline_attained e
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · rw [first, (no_fault_round_one e q).1]
    obtain ⟨a, _, low⟩ := lower_attained e (run e 1).value
    obtain ⟨b, _, high⟩ := upper_attained e (run e 1).value
    rw [diameter, low, high, (no_fault_round_one e a).2.1, (no_fault_round_one e b).2.1, sub_self]
    exact e.positive.le
  · have hc : (0 : V) < count n f := by exact_mod_cast Nat.zero_lt_succ _
    refine (iterated_diameter e hf (le_refl _)).trans ((div_le_iff₀ (pow_pos hc _)).2 ?_)
    rw [first]
    exact (diameter_le_fullWidth e q).trans (deadline_width e q hf)
```

#### no_fault_round_one

With f = 0 the first full vector is common, all honest observers take its mean and every local deadline is one.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementBounds.lean#L90)

```lean
/-- Without faults, every observer decides the same full-vector mean in
round one. This includes a one-process system. -/
theorem no_fault_round_one (e : Execution n 0 V) (q : Fin n) :
    deadline e q = 1 ∧ (run e 1).value q = mean e.input ∧
      (∀ t < 1, observe e t q = none) ∧ ∀ t ≥ 1, observe e t q = some (mean e.input) := by
  have clean : e.bad = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e.budget)
  have clock : deadline e q = 1 := by simp [deadline]
  have inputs : firstSlots e q = e.input := by
    funext p
    exact firstSlots_honest e q p (by simp [clean])
  have common : (run e 1).value q = mean e.input := by
    rw [value_succ, ite_eq_left (deadline_pos e q), slots_zero, inputs]
    simp [update]
  exact ⟨clock, common, by simpa only [clock, common] using decision_at_deadline e q⟩
```

#### lastDeadline_unbounded_fixed_honest_width

Changing one first-round faulty report can put an honest deadline beyond any proposed bound while keeping the honest inputs and other observers’ deadlines fixed.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreement.lean#L43)

```lean
/-- For *any* fixed honest inputs, fixed positive fault allowance, ε, and a
designated faulty sender, the last honest deadline has no finite uniform
bound. Only one faulty wire to one honest receiver varies. -/
theorem lastDeadline_unbounded_fixed_honest_width (e : Execution n f V) (hf : 0 < f)
    (q b : Fin n) (hq : q ∉ e.bad) (hb : b ∈ e.bad) (K : ℕ) :
    ∃ v : V, let e' := withFirstOutlier e q b v
      diameter e' e'.input = diameter e e.input ∧ K < deadline e' q ∧
      K < lastDeadline e' ∧ ∀ p ≠ q, deadline e' p = deadline e p := by
  let v := e.input q + e.ε * (count n f : V)^K + 1
  let e' := withFirstOutlier e q b v
  have outlier : firstSlots e' q b = v := by
    simp [firstSlots, firstWire, e', withFirstOutlier, hb, effective]
  have own : firstSlots e' q q = e.input q := firstSlots_honest e' q q hq
  have width := firstSlots_sub_le e' q b q
  rw [outlier, own] at width
  have late : K < deadline e' q := by
    by_contra! small
    have hc : (1 : V) ≤ count n f := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have bound := (deadline_width e' q hf).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc small) e.positive.le)
    change fullWidth e' q ≤ e.ε * (count n f : V)^K at bound
    dsimp [v] at width
    linarith
  exact ⟨v, rfl, late, late.trans_le (deadline_between e' hq).2,
    fun p hp => other_deadline_unchanged e q b p hp v⟩
```

#### localState_active_step

An active receiver reads the delivered sender slots against its own saved values, including the round of its final announcement.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L249)

```lean
/-- Every active step, including the tag round, reads the actual incoming
wires against the process's own saved row. The tag round keeps the decision. -/
theorem localState_active_step (q : Fin n) {t : ℕ} (active : t ≤ deadline e q) :
    let s := localState e t q
    let inbox := transmit e t (run e t) q
    s.halted = false ∧ localState e (t+1) q =
      ⟨if t < deadline e q then
         update (fun p => effective (s.saved p) (inbox p) (e.fallback (t+1) q p)) e.size
       else s.estimate,
       fun p => remember (s.saved p) (inbox p), decide (t = deadline e q)⟩ := by
  have tag : deadline e q < t+1 ↔ t = deadline e q := by omega
  simp [localState, min_eq_left (Nat.le_succ_of_le active), min_eq_left (Nat.succ_le_succ active),
    active.not_gt, tag, run, advance]
  rfl
```

#### localState_after_tag

Once the halt announcement has been sent, the honest local estimate and saved values stay fixed even if the network history records later traffic.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementWire.lean#L264)

```lean
theorem localState_after_tag (q : Fin n) {t : ℕ} (afterTag : deadline e q < t) :
    localState e t q = localState e (deadline e q + 1) q ∧ (localState e t q).halted = true := by
  simp [localState, min_eq_right (show deadline e q + 1 ≤ t from afterTag), afterTag]
```

#### run

Each synchronous round forms a fresh named vector and updates every honest estimate. There is no local stop in this execution.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L26)

```lean
/-- Boundary zero contains the inputs. Only honest coordinates of the
resulting vector are broadcast by the protocol. -/
def run : ℕ → Fin n → V
  | 0 => e.input
  | t+1 => fun q => update (slots e t (run t) q) e.size
```

#### range_preserved

Any interval containing all honest estimates at one boundary contains them at every later boundary of the nonterminating run.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L38)

```lean
/-- Lemma 7.16, from any boundary. In particular the honest input hull
contains every later honest estimate. -/
theorem range_preserved {r t : ℕ} (h : r ≤ t) {a b : V}
    (bounds : ∀ p ∉ e.bad, a ≤ run e r p ∧ run e r p ≤ b) :
    ∀ q ∉ e.bad, a ≤ run e t q ∧ run e t q ≤ b := by
  induction t, h using Nat.le_induction with
  | base => exact bounds
  | succ t _ ih =>
    intro q _
    apply update_mem _ e.size e.bad e.budget
    intro p hp
    rw [honest_slot e t _ q p hp]
    exact ih p hp
```

#### iterated_diameter

From any starting boundary, k more rounds divide the diameter bound by c to the power k in the nonterminating execution.

[Lean source](../DistributedAlgorithms/ConvergeApproxAgreementIteration.lean#L65)

```lean
theorem iterated_diameter (hf : 0 < f) (r k : ℕ) :
    diameter e (run e (r+k)) ≤ diameter e (run e r) / (count n f : V)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← div_div]
    exact (diameter_succ_le e hf (r+k)).trans
      (div_le_div_of_nonneg_right ih (Nat.cast_nonneg _))
```

## Supporting definitions and lemmas

#### allYes

All private inputs are true and every participant survives.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L72)

```lean
def allYes (n : Nat) : Execution n := .initial fun _ => true
```

#### mem_yesPackets

A directed pair belongs to the round exactly when the actual arrival is nonempty. The execution suppresses all self ports.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L78)

```lean
theorem mem_yesPackets {t u v} :
    (u,v) ∈ yesPackets P t ↔ (arrival P (allYes n) t u v).isSome = true := by
  rw [yesPackets, mem_ports]
  by_cases eq : u = v
  · subst v
    simp [arrival, StoppingRounds.slot, emitted]
  · simp [eq]
```

#### outside_live

A participant outside the cone at the observation boundary is live there in the alternative execution.

[Lean source](../DistributedAlgorithms/CommitLowerBounds.lean#L113)

```lean
theorem outside_live {s q : Fin n} {t horizon : Nat} (ht : t ≤ horizon)
    (outside : reaches (yesPackets P) t s q = false) :
    live (alternate P s horizon).stop t q = true := by
  cases h : (alternate P s horizon).stop q with
  | none => simp [live, h]
  | some k =>
    have later : ¬ k ≤ t := fun hk => by
      have := (stopped_by_iff P ht).mp ⟨k, hk, h⟩
      simp [outside] at this
    simp [live, h, Nat.le_of_lt (Nat.lt_of_not_ge later)]
```

#### Packet

The ordered pair names the sender first and the recipient second.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L14)

```lean
abbrev Packet (n : Nat) := Fin n × Fin n
```

#### Traffic

Each transition has its own list. Two uses of a wire in different rounds occupy separate entries.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L15)

```lean
abbrev Traffic (n : Nat) := Nat → List (Packet n)
```

#### history

Concatenate the packet lists with the latest round first so the counting proof can remove the most recent transmission.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L51)

```lean
/-- Most recent packets first. Each list entry costs one transmission. -/
def history (traffic : Traffic n) : Nat → List (Packet n)
  | 0 => []
  | t+1 => traffic t ++ history traffic t
```

#### mem_ports

A pair occurs exactly when its endpoints differ and the port carries a packet.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L22)

```lean
theorem mem_ports {occupied : Fin n → Fin n → Bool} {u v} :
    (u,v) ∈ ports occupied ↔ u ≠ v ∧ occupied u v = true := by
  simp [ports, List.mem_flatMap, List.mem_map]
```

#### packetCount

The length counts each recipient separately and includes repeated uses of a port. At boundary zero the list is empty.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L56)

```lean
def packetCount (traffic : Traffic n) (t : Nat) := (history traffic t).length
```

#### reaches_later

Once an origin reaches a process it still reaches that process at every later boundary.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L45)

```lean
theorem reaches_later {traffic : Traffic n} {s q k t} (hkt : k ≤ t)
    (h : reaches traffic k s q = true) : reaches traffic t s q = true := by
  induction hkt with
  | refl => exact h
  | step _ ih => exact reaches_succ.mpr (.inl ih)
```

#### reaches_succ

A path to boundary t+1 either waits at the receiver or ends with a packet whose sender was reached by t.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L33)

```lean
theorem reaches_succ {traffic : Traffic n} {t s q} :
    reaches traffic (t+1) s q = true ↔ reaches traffic t s q = true ∨
      ∃ u, (u,q) ∈ traffic t ∧ reaches traffic t s u = true := by
  simp only [reaches, Bool.or_eq_true, List.any_eq_true, Prod.exists,
    Bool.and_eq_true, beq_iff_eq]
  apply or_congr_right
  constructor
  · rintro ⟨u, v, packet, rfl, old⟩
    exact ⟨u, packet, old⟩
  · rintro ⟨u, packet, old⟩
    exact ⟨u, q, packet, rfl, old⟩
```

#### serial_send

An edge anywhere in the new round carries at least the origins its sender held before the round began.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L70)

```lean
theorem serial_send (round past : List (Packet n)) {s u q}
    (packet : (u,q) ∈ round) (old : serial past s u) : serial (round ++ past) s q := by
  induction round with
  | nil => simp at packet
  | cons wire rest ih =>
    rcases List.mem_cons.mp packet with eq | mem
    · subst wire
      exact Or.inr ⟨rfl, serial_wait rest past old⟩
    · exact Or.inl (ih mem)
```

#### serial_wait

Adding packets after a serial prefix preserves every path already present.

[Lean source](../DistributedAlgorithms/CommitTemporal.lean#L64)

```lean
theorem serial_wait (later past : List (Packet n)) {s q} (h : serial past s q) :
    serial (later ++ past) s q := by
  induction later with
  | nil => exact h
  | cons _ _ ih => exact Or.inl ih
```

#### candidates

The first entry is the receiver’s old minimum. Enumerating its incoming ports adds one entry for each packet it receives.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L25)

```lean
/-- Local memory supplies the first candidate. All other candidates are
payloads read from the incoming ports of this receiver. -/
def candidates (R t : Nat) (old : Vector V n) (v : Fin n) : List V :=
  old[v] :: (List.finRange n).filterMap (fun u => packet s g R t old u v)
```

#### crashes

Select the identities whose stop time is exactly this wire index. Several identities can have the same index.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L111)

```lean
/-- Identities whose unique stopping transition has index t. -/
def crashes (t : Nat) : Finset (Fin n) := Finset.univ.filter fun u => s u = some t
```

#### decision

From R onward, read the boundary-R minimum of each process live at R. A later crash preserves this record.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L183)

```lean
/-- At R every live process records its local minimum once. The decision
remains observable after a later crash. Earlier stops leave no record. -/
def decision (R t : Nat) (v : Fin n) : Option V :=
  if R ≤ t ∧ live s R v then some (run x s g R R)[v] else none
```

#### decisionValues

Collect nonempty process records, counting each distinct decision value once.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L207)

```lean
/-- Collect the actual nonempty decision records at a boundary and deduplicate. -/
def decisionValues (R t : Nat) : Finset V :=
  ((List.finRange n).filterMap (decision x s g R t)).toFinset
```

#### decisionValues_eq

At every observation from R onward, the distinct recorded decisions equal the live minima at R, regardless of later stops.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L211)

```lean
theorem decisionValues_eq {R t : Nat} (later : R ≤ t) :
    decisionValues x s g R t = liveValues x s g R R := by
  ext a
  simp [decisionValues, List.mem_filterMap, decision_iff, later, mem_liveValues]
```

#### decision_iff

A record contains a precisely when the boundary is at least R, the process was live at R, and its minimum there was a.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L188)

```lean
theorem decision_iff {R t : Nat} {v : Fin n} {a : V} :
    decision x s g R t v = some a ↔ R ≤ t ∧ live s R v = true ∧ (run x s g R R)[v] = a := by
  by_cases ht : R ≤ t <;> cases h : live s R v <;> simp [decision, ht, h]
```

#### frozen

A process that misses the update keeps its preceding minimum, including on the very round it stops.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L39)

```lean
theorem frozen (R t : Nat) (v : Fin n) (dead : live s (t+1) v = false) :
    (run x s g R (t+1))[v] = (run x s g R t)[v] := by
  simp [run, dead]
```

#### le_old_of_survivor

If u and v complete the round, the new minimum at v is at most the old minimum at u. For u = v, retention supplies the same inequality.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L96)

```lean
/-- Every survivor receives each other survivor's old value. Its own old
value enters the same minimum through local memory. -/
theorem le_old_of_survivor {R t : Nat} (before : t < R) (u v : Fin n)
    (hu : live s (t+1) u = true) (hv : live s (t+1) v = true) :
    (run x s g R (t+1))[v] ≤ (run x s g R t)[u] := by
  rw [updated x s g R t v hv]
  apply List.min_le_of_mem
  by_cases self : u = v
  · subst u
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    apply List.mem_filterMap.mpr
    exact ⟨u, List.mem_finRange u, by
      simp [packet, before, SparseStopping.emitted_of_survives s g t u v hu self]⟩
```

#### liveValues

Take the image of the live identities under their local states. Repeated inputs or multiple holders give just one entry per value.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L78)

```lean
/-- Distinct values at live processes; several holders of one value count once. -/
def liveValues (R t : Nat) : Finset V :=
  (Finset.univ.filter fun u => live s t u).image fun u => (run x s g R t)[u]
```

#### mem_liveValues

Membership supplies a live process whose scalar state equals the specified value.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L82)

```lean
theorem mem_liveValues {R t : Nat} {a : V} :
    a ∈ liveValues x s g R t ↔ ∃ u, live s t u = true ∧ (run x s g R t)[u] = a := by
  simp [liveValues]
```

#### messages

Add the length of the emitted payload list at each transition. Boundary zero starts with no traffic.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L243)

```lean
/-- Cumulative number of actual scalar packets through a boundary. -/
def messages (R : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => messages R t + (roundPayloads x s g R t).length
```

#### messages_bound

There are n(n−1) directed nonself ports per round and at most R sending rounds, including the final decision round.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L261)

```lean
/-- The total is bounded even when read after the last wire round. -/
theorem messages_bound (R t : Nat) : messages x s g R t ≤ R * (n * (n-1)) := by
  rw [messages_eq_emissions]
  exact (StoppingConsensus.messages_bound s g _).trans (Nat.mul_le_mul_right _ (min_le_right t R))
```

#### payloadBits

An injective code represents each possible scalar as a b-bit word. Serialize every emitted value in that representation and count the resulting bits.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L266)

```lean
/-- Serialize the scalar on each occupied port using an injective b-bit code.
Only payload bits enter the sum; the directed ports supply sender and receiver. -/
def payloadBits {b : Nat} (code : V ↪ BitVec b) (R : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => payloadBits code R t +
      ((roundPayloads x s g R t).flatMap fun a => List.ofFn (code a).getLsb).length
```

#### payloadBits_eq

Fixed width gives an exact product of the actual packet count and b, even when many packets carry the same minimum.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L273)

```lean
theorem payloadBits_eq {b : Nat} (code : V ↪ BitVec b) (R t : Nat) :
    payloadBits x s g code R t = messages x s g R t * b := by
  induction t with
  | zero => simp [payloadBits, messages]
  | succ t ih =>
    simp [payloadBits, messages, ih, List.length_flatMap, List.map_const',
      Nat.add_mul]
```

#### roundPayloads

Enumerate sender–receiver pairs and keep each occupied port’s payload. Equal values on different ports are separate packets.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L225)

```lean
/-- Enumerate one scalar per occupied nonself port, retaining duplicate values
and sends to stopped recipients. -/
def roundPayloads (R t : Nat) : List V :=
  let old := run x s g R t
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v => packet s g R t old u v
```

#### roundPayloads_after

Every port is empty from wire index R onward.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L240)

```lean
theorem roundPayloads_after {R t : Nat} (done : R ≤ t) : roundPayloads x s g R t = [] := by
  simp [roundPayloads, packet, Nat.not_lt_of_ge done]
```

#### roundPayloads_length

Before R, the number of scalars emitted equals the Chapter 6 count of directed sends in the same schedule and fragment.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L232)

```lean
theorem roundPayloads_length {R t : Nat} (before : t < R) :
    (roundPayloads x s g R t).length = StoppingConsensus.roundMessages s g t := by
  have occupied (u v : Fin n) :
      (packet s g R t (run x s g R t) u v).isSome = emitted s g t u v := by
    cases h : emitted s g t u v <;> simp [packet, h, before]
  simp only [roundPayloads, StoppingConsensus.roundMessages, List.length_flatMap,
    List.length_filterMap_eq_countP, List.countP_eq_length_filter, occupied]
```

#### rounds

For k ≥ 1, divide the failure budget by k, round down, and add one wire round.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L17)

```lean
/-- Number of wire rounds for a positive agreement parameter k. -/
def rounds (f k : Nat) : Nat := f / k + 1
```

#### stopped_no_decision

A process already stopped at R has an empty decision record at every observation.

[Lean source](../DistributedAlgorithms/FloodMin.lean#L197)

```lean
theorem stopped_no_decision (R t : Nat) (v : Fin n) (dead : live s R v = false) :
    decision x s g R t v = none := by simp [decision, dead]
```

#### History

At depth zero the history is its private input. Each next depth stores its own old history and a partial row indexed by named senders.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L20)

```lean
/-- An old local history and the sender-indexed histories visible at the next step. -/
def History (n : Nat) (V : Type w) : Nat → Type w
  | 0 => V
  | t+1 => History n V t × Simplex n (History n V t)
```

#### boundary

For each cell, erase each named vertex once. The resulting multiset retains repeated incidences of a shared facet.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L145)

```lean
/-- The boundary before reduction modulo two. A face appears once for
each incident cell and choice of its erased vertex. -/
def boundary (K : Finset (Finset U)) : Multiset (Finset U) :=
  ∑ C ∈ K, C.val.map C.erase
```

#### decodeEvent

Run the decision function on the local state decoded at this boundary.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L58)

```lean
/-- Decision output at this boundary, evaluated on the decoded state. -/
def decodeEvent (P : Protocol n V X M) (t : Nat) (q : Fin n) (h : History n V t) :=
  P.decide q t (decodeState P t q h)
```

#### decodeSeen

Keep the first event from the process’s own prefix. Consult the current event only when the earlier prefix has none.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L62)

```lean
/-- Search the observer's own history in increasing boundary order. -/
def decodeSeen (P : Protocol n V X M) : (t : Nat) → Fin n → History n V t → Option V
  | 0, q, h => decodeEvent P 0 q h
  | t+1, q, h => (decodeSeen P t q h.1).or (decodeEvent P (t+1) q h)
```

#### decodeState

Decode each visible sender’s old state, apply its send function for this receiver and time, then pass those optional messages to the receiver’s update.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L51)

```lean
/-- Each visible history is decoded at its sender, then sent to this receiver.
The diagonal is the local send port. A visible sender may intentionally send nothing. -/
def decodeState (P : Protocol n V X M) : (t : Nat) → Fin n → History n V t → X
  | 0, q, a => P.init q a
  | t+1, q, (own, inbox) => P.next q t (decodeState P t q own) fun u =>
      (inbox u).bind fun h => P.send u q t (decodeState P t u h)
```

#### histories_domain

At every boundary a named row exists exactly when its process is live there.

[Lean source](../DistributedAlgorithms/SetAgreementDecisions.lean#L35)

```lean
theorem histories_domain (e : Execution n V) (t : Nat) (q : Fin n) :
    (histories e t q).isSome = live e.stop t q := by
  induction t with
  | zero =>
    rw [StoppingRounds.live_zero]
    rfl
  | succ t ih =>
    cases alive : live e.stop (t+1) q with
    | false =>
      simp [histories, step, alive]
      rfl
    | true =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ih.trans (live_previous e alive))
      simp [histories, step, alive, ha]
      rfl
```

#### Face

Every occupied slot in the smaller simplex must have the same label in the larger simplex.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L21)

```lean
/-- Inclusion of labeled vertices. The same identity must carry the same label. -/
def Face (A B : Simplex n V) : Prop := ∀ p a, A p = some a → B p = some a
```

#### card_le

Inclusion of the finite domains gives the cardinality inequality used to count deletions.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L34)

```lean
theorem Face.card_le {A B : Simplex n V} (h : Face A B) : (ids A).card ≤ (ids B).card :=
  Finset.card_le_card h.ids_subset
```

#### ids_subset

A labeled vertex in the smaller simplex supplies a live identity in the larger one.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L29)

```lean
theorem Face.ids_subset {A B : Simplex n V} (h : Face A B) : ids A ⊆ ids B := by
  intro p hp
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2
  simp [ids, h p a ha]
```

#### trans

Following a labeled vertex through two inclusions preserves its identity and value.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L24)

```lean
theorem Face.trans {A B C : Simplex n V} (h : Face A B) (g : Face B C) : Face A C :=
  fun p a ha => g p a (h p a ha)
```

#### Image

Every surviving vertex comes from the parent. Deletions fit the budget, and each row contains all of F with labels drawn from S.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L55)

```lean
/-- F is read off Q itself. Each survivor must see F, and may see any
additional labeled vertices of S. -/
structure Image (ℓ : Nat) (S : Simplex n V) (Q : Output n V) : Prop where
  face : Face (survivors Q) S
  budget : (ids S).card - (ids (survivors Q)).card ≤ ℓ
  views : ∀ p a W, Q p = some (a, W) → Face (survivors Q) W ∧ Face W S
```

#### Output

Each surviving receiver has a row containing its own old label and a partial map of sender labels. A missing row records a stop.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L18)

```lean
/-- Each survivor records its own prior state and a view indexed by sender. -/
abbrev Output (n : Nat) (V : Type*) := Simplex n (V × Simplex n V)
```

#### Reachable

One stop time per sender and one directed fragment govern every row. The crash count bounds the stops on this transition.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L49)

```lean
/-- All survivors must occur in Q. Only newly crashing identities consume
this round's budget. Stops before t only determine the domain of S. -/
def Reachable (ℓ : Nat) (S : Simplex n V) (Q : Output n V) : Prop :=
  ∃ (t : Nat) (s : Schedule n) (g : PartialSends n),
    (∀ p, (S p).isSome = live s t p) ∧ (FloodMin.crashes s t).card ≤ ℓ ∧ step S s g t = Q
```

#### SetAgreementSafety

Each recorded value has an input origin. A set of distinct values witnessed by decision events in one admissible execution has size at most k.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L266)

```lean
/-- The safety requirements used below. Every decision in an admissible run
has an input origin. Any finite set of values witnessed by decision events
in that run, at any identities and times, has size at most k. -/
structure SetAgreementSafety (f k : Nat) : Prop where
  validity : ∀ (e : Execution n V), (StoppingRounds.stopped e.stop).length ≤ f →
    ∀ t p b, event completeNetwork P e t p = some b → ∃ q, e.input q = b
  agreement : ∀ (e : Execution n V), (StoppingRounds.stopped e.stop).length ≤ f →
    ∀ B : Finset V, (∀ b ∈ B, ∃ t p, event completeNetwork P e t p = some b) → B.card ≤ k
```

#### Simplex

A present slot is a vertex with a process ID and a local state. An absent slot denotes an earlier stop.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L15)

```lean
/-- A colored simplex. A present slot carries the label of its process. -/
abbrev Simplex (n : Nat) (V : Type*) := Fin n → Option V
```

#### codimension

Count the vertices that each parent loses on restriction to the intersection and take the finite maximum.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L214)

```lean
/-- Largest number of vertices lost by passing to the common labeled face. -/
def codimension (S : ι → Simplex n V) (i₀ : ι) : Nat :=
  Finset.univ.sup fun i => (ids (S i)).card - (ids (intersection S i₀)).card
```

#### completeNetwork

Every distinct sender and receiver have a connecting port. The zero-round argument takes place before any wire is used.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L257)

```lean
/-- All directed nonself ports are present. -/
def completeNetwork (u v : Fin n) : Bool := u != v
```

#### face_intersection_iff

Apply the membership criterion to each vertex of a proposed face. This works for both survivor sets and heard sets.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L209)

```lean
theorem face_intersection_iff (S : ι → Simplex n V) (i₀ : ι) (A : Simplex n V) :
    Face A (intersection S i₀) ↔ ∀ i, Face A (S i) := by
  exact ⟨fun h i p a ha => (intersection_some_iff S i₀ p a).mp (h p a ha) i,
    fun h p a ha => (intersection_some_iff S i₀ p a).mpr fun i => h i p a ha⟩
```

#### faultFree

Fix any private inputs and leave every stop time empty. Every process in this run is a permanent survivor.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L260)

```lean
/-- A run in which every process is a permanent survivor. -/
def faultFree (x : Fin n → V) : Execution n V := ⟨x, fun _ => none, fun _ _ _ => false⟩
```

#### ids

The domain of a partial map has one element per labeled vertex. Two live senders with equal values still occupy two slots.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L27)

```lean
def ids (S : Simplex n V) : Finset (Fin n) := Finset.univ.filter fun p => (S p).isSome
```

#### intersection

Choose one member of a nonempty finite family. Keep a slot only when every member agrees there, including on its label.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L196)

```lean
/-- An index i₀ witnesses nonemptiness. Keep a slot of S i₀ exactly when
every family member has the same entry there. -/
def intersection (S : ι → Simplex n V) (i₀ : ι) : Simplex n V := fun p =>
  if ∀ i, S i p = S i₀ p then S i₀ p else none
```

#### intersection_some_iff

A vertex occurs in the intersection exactly when every parent contains this identity with this value.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L201)

```lean
theorem intersection_some_iff (S : ι → Simplex n V) (i₀ : ι) (p : Fin n) (a : V) :
    intersection S i₀ p = some a ↔ ∀ i, S i p = some a := by
  unfold intersection
  split
  · next same => exact ⟨fun h i => (same i).trans h, fun h => h i₀⟩
  · next different =>
      exact ⟨fun h => by contradiction, fun h => (different fun i => (h i).trans (h i₀).symm).elim⟩
```

#### received

Read local memory at the receiver’s own index. At each other index read the old label exactly when the directed port emits.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L40)

```lean
/-- At a survivor the self slot comes from memory. All other slots use the
book's directed emission rule, evaluated on the old boundary. -/
def received (S : Simplex n V) (s : Schedule n) (g : PartialSends n)
    (t : Nat) (p : Fin n) : Simplex n V := fun u =>
  if u = p ∨ emitted s g t u p = true then S u else none
```

#### roundSchedule

Observe transition one. Earlier stops have time zero, new crashes have time one and the survivors have no scheduled stop.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L110)

```lean
/-- Realize an arbitrary predecessor at boundary one. An absent process
stopped at zero, a new crash stops at one, and a survivor never stops. -/
def roundSchedule (S : Simplex n V) (after : Fin n → Bool) : Schedule n := fun p =>
  if (S p).isSome then (if after p then none else some 1) else some 0
```

#### roundSchedule_after

A process completes the transition exactly when its old slot is occupied and its survivor bit is set.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L119)

```lean
theorem roundSchedule_after (S : Simplex n V) (after : Fin n → Bool) (p : Fin n) :
    live (roundSchedule S after) 2 p = ((S p).isSome && after p) := by
  cases hp : S p <;> cases ha : after p <;> simp [roundSchedule, live, hp, ha]
```

#### roundSchedule_before

At boundary one the live identities are precisely the occupied predecessor slots.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L115)

```lean
theorem roundSchedule_before (S : Simplex n V) (after : Fin n → Bool) (p : Fin n) :
    live (roundSchedule S after) 1 p = (S p).isSome := by
  cases hp : S p <;> cases ha : after p <;> simp [roundSchedule, live, hp, ha]
```

#### roundSchedule_emitted

A nonself port emits when its sender was live and either survives or selects this port in its final fragment.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L123)

```lean
theorem roundSchedule_emitted (S : Simplex n V) (after : Fin n → Bool) (g : PartialSends n)
    (u p : Fin n) : emitted (roundSchedule S after) g 1 u p =
      (u != p && (S u).isSome && (after u || g 1 u p)) := by
  cases hp : S u <;> cases ha : after u <;> simp [roundSchedule, emitted, hp, ha]
```

#### survivors

Read the old label from each surviving row. Together those labels form the face every survivor must see.

[Lean source](../DistributedAlgorithms/SetAgreementRounds.lean#L37)

```lean
/-- Forget the inbox, keeping the old label of every survivor. -/
def survivors (Q : Output n V) : Simplex n V := fun p => (Q p).map Prod.fst
```

#### Allows

Ready and commit require unanimous yes. The restrictions on uncertain and ready also depend on survival.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L187)

```lean
def Allows (m : Regime) (yes : Prop) (alive : Bool) : Status → Prop
  | uncertain => alive = true → m ≠ .committing
  | ready => yes ∧ (alive = true → m ≠ .aborting)
  | abort => m = .aborting
  | commit => yes ∧ m = .committing
```

#### Fits

One proof case must explain every local status at the same boundary, including frozen entries.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L193)

```lean
def Fits (t : Nat) (x : Fin n → Status) (m : Regime) : Prop :=
  ∀ q, Allows m (∀ p, e.input p = true) (live e.stop t q) (x q)
```

#### Message

A status report identifies all four states. A coordinator can announce ready, abort or commit.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L34)

```lean
inductive Message where
  | vote (yes : Bool)
  | report (status : Status)
  | announceReady | announceAbort | announceCommit
  deriving DecidableEq, Repr
```

#### Phase

A round collects votes, collects status reports, carries a coordinator broadcast or is silent.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L40)

```lean
inductive Phase (n : Nat) where
  | votes (c : Fin n)
  | reports (c : Fin n)
  | broadcast (c : Fin n) (last : Bool)
  | halt
  deriving DecidableEq
```

#### Regime

The proof classifies each boundary according to whether abort, commit or neither decision is permitted.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L179)

```lean
/-- A proof classification of the entire configuration. Before a decision
there may be both uncertain and ready live participants. After an abort a
frozen ready record is possible. After a commit a frozen uncertain record
is possible. The program never reads this classification. -/
inductive Regime where
  | openVote | aborting | committing
  deriving DecidableEq
```

#### Status

A participant starts uncertain, may become ready and can decide abort or commit.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L16)

```lean
inductive Status where
  | uncertain | ready | abort | commit
  deriving DecidableEq, Repr, Inhabited
```

#### adopt

An abort or commit record survives every proposed update.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L27)

```lean
/-- A decided participant still sends. Its own record is absorbing. -/
def adopt (old proposed : Status) : Status :=
  match old with
  | abort => abort
  | commit => commit
  | _ => proposed
```

#### adopt_self

Proposing the current status preserves it in all four cases.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L177)

```lean
@[simp] theorem adopt_self (s : Status) : adopt s s = s := by cases s <;> rfl
```

#### after_halt

Any number of silent suffix rounds leaves the count at boundary 3n unchanged.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L627)

```lean
theorem after_halt (k : Nat) : messages e (3*n+k) = messages e (3*n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, messages, halt_count e (phase_halt (by omega)), Nat.add_zero, ih]
```

#### allYes

The coordinator needs its own affirmative vote and an affirmative packet from every peer.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L72)

```lean
def allYes (c : Fin n) (yes : Bool) (box : Fin n → Option Message) : Bool :=
  yes && decide (∀ u, u ≠ c → box u = some (.vote true))
```

#### allows_adopt

Keeping a permitted decision or adopting a permitted proposal stays within the same case.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L199)

```lean
theorem allows_adopt {m yes a s v} (hs : Allows m yes a s) (hv : Allows m yes a v) :
    Allows m yes a (adopt s v) := by cases s <;> assumption
```

#### allows_shrink

The restrictions on a live record can be weakened when its owner stops.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L196)

```lean
theorem allows_shrink {m yes a b s} (h : Allows m yes a s) (le : b = true → a = true) :
    Allows m yes b s := by cases s <;> simp_all [Allows]
```

#### broadcast_count

During a broadcast only the coordinator's sender row can contain packets.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L590)

```lean
theorem broadcast_count {t : Nat} {c : Fin n} {last : Bool} (h : phase n t = .broadcast c last) :
    roundMessages e t = (List.finRange n).countP (fun v => (packet e t c v).isSome) := by
  unfold roundMessages countWires
  rw [TwoPhaseCommit.sum_single_port c]
  · apply TwoPhaseCommit.sum_occupied
  · intro u ne
    simp [packet, wire, h, offer, ne, List.map_const', List.sum_replicate_nat]
```

#### broadcast_peer

When coordinator and peer complete a broadcast, the peer can use exactly the scheduled announcement.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L468)

```lean
theorem broadcast_peer {t : Nat} {c q : Fin n} {last : Bool}
    (ph : phase n t = .broadcast c last) (ne : q ≠ c)
    (hc : live e.stop (t+1) c = true) (hq : live e.stop (t+1) q = true) :
    state e (t+1) q = adopt (state e t q) (receive (state e t q) (signal last (state e t c))) := by
  rw [state_succ, ph, broadcast_step]
  simp [ne, hq, survivor_sends e hc (Ne.symm ne)]
```

#### broadcast_step

The coordinator promotes ready to commit after its middle send. A peer needs an actual announcement on that coordinator's port.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L283)

```lean
theorem broadcast_step (t : Nat) (c : Fin n) (last : Bool) (x : Fin n → Status) (q : Fin n) :
    step e t (.broadcast c last) x q =
      (if live e.stop (t+1) q then
        if q = c then (if last = false ∧ x q = ready then commit else x q)
        else if emitted e.stop e.fragment t c q then adopt (x q) (receive (x q) (signal last (x c)))
        else x q
      else x q) := by
  by_cases eq : q = c
  · subst q
    cases hs : x c <;> cases last <;> simp [step, update, hs, adopt]
  · cases gate : emitted e.stop e.fragment t c q <;>
      simp [step, update, wire, eq, gate, offer, receive]
```

#### clean_broadcast_count

An announcement reaches n−1 peers. An empty announcement round costs zero.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L648)

```lean
theorem clean_broadcast_count (clean : ∀ p, e.stop p = none) {t c last}
    (ph : phase n t = .broadcast c last) :
    roundMessages e t = if (signal last (state e t c)).isSome then n-1 else 0 := by
  rw [broadcast_count e ph]
  have slots (v : Fin n) : (packet e t c v).isSome =
      (v != c && (signal last (state e t c)).isSome) := by
    by_cases eq : v = c <;> simp [packet, wire, ph, offer, emitted, clean, eq, Ne.symm]
  cases hs : (signal last (state e t c)).isSome <;> simp [slots, hs, TwoPhaseCommit.count_peers]
```

#### clean_collect_count

Every peer sends one vote or status report to the coordinator.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L638)

```lean
/-- With reliable delivery all peers send their vote or status, including
peers that already decided. -/
theorem clean_collect_count (clean : ∀ p, e.stop p = none) {t c}
    (ph : phase n t = .votes c ∨ phase n t = .reports c) :
    roundMessages e t = n-1 := by
  rw [collect_count e ph, ← TwoPhaseCommit.count_peers c]
  congr 1
  funext u
  rcases ph with h | h <;> by_cases eq : u = c <;> simp [packet, wire, h, offer, emitted, clean, eq]
```

#### clean_collected

Only the initial coordinator can newly become ready. Later coordinators already hold the common decision.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L657)

```lean
/-- The initial coordinator enters ready or abort. Later clean coordinators
already have the common decision when their own poll completes. -/
theorem clean_collected (clean : ∀ p, e.stop p = none) (c : Fin n) :
    state e (3*c.val+1) c =
      if decide (∀ p, e.input p = true) then (if c.val = 0 then ready else commit) else abort := by
  by_cases first : c.val = 0
  · have ph : phase n 0 = .votes c := by simpa [first] using phase_collect c
    simp only [first, Nat.mul_zero, Nat.zero_add, ite_true]
    rw [state_succ, ph, votes_step, clean_tally e c clean]
    simp [live, clean]
  · have h := decision_persistent e (failure_free_decision e clean c) (show 3 ≤ 3*c.val+1 by omega)
    cases hs : state e (3*c.val+1) c <;> cases hv : decide (∀ p, e.input p = true) <;>
      simp_all [decision]
```

#### clean_tally

Without stops the tally equals the conjunction of all original votes.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L522)

```lean
theorem clean_tally (c : Fin n) (clean : ∀ p, e.stop p = none) :
    tally e c = decide (∀ p, e.input p = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine ⟨tally_requires_yes e c, fun yes => ?_⟩
  simp only [tally, allYes, yes, Bool.true_and, decide_eq_true_eq]
  intro u ne
  simp [wire, emitted, clean, ne, offer, yes]
```

#### clean_triple_messages

A committing triple has three nonempty communication rounds for n greater than one. An aborting triple has two.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L671)

```lean
/-- Clean abort uses two stars per triple. Clean commit uses three. -/
theorem clean_triple_messages (clean : ∀ p, e.stop p = none) (c : Fin n) :
    messages e (3*c.val+3) = messages e (3*c.val) +
      (if decide (∀ p, e.input p = true) then 3 else 2)*(n-1) := by
  have collect := phase_collect c
  have poll : phase n (3*c.val) = .votes c ∨ phase n (3*c.val) = .reports c := by
    rw [collect]; split <;> simp
  have mid := middle_coordinator e c (by simp [live, clean])
  rw [clean_collected e clean c] at mid
  rw [messages, messages, messages, clean_collect_count e clean poll,
    clean_broadcast_count e clean (phase_middle c), clean_broadcast_count e clean (phase_last c),
    mid, clean_collected e clean c]
  cases hv : decide (∀ p, e.input p = true) <;> by_cases first : c.val = 0 <;>
    simp [first, signal] <;> omega
```

#### collect_count

During collection only the coordinator's column in the packet matrix can contain messages.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L582)

```lean
theorem collect_count {t : Nat} {c : Fin n} (h : phase n t = .votes c ∨ phase n t = .reports c) :
    roundMessages e t = (List.finRange n).countP (fun u => (packet e t u c).isSome) := by
  unfold roundMessages countWires
  have row (u : Fin n) := TwoPhaseCommit.sum_single_port c (fun v => (packet e t u v).isSome.toNat)
    (fun v ne => by rcases h with h | h <;> simp [packet, wire, h, offer, ne])
  simp only [row]
  apply TwoPhaseCommit.sum_occupied
```

#### coordinator_collected

After the collection round a live coordinator is ready or has a decision.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L449)

```lean
theorem coordinator_collected (c : Fin n) (hc : live e.stop (3*c.val+1) c = true) :
    state e (3*c.val+1) c ≠ uncertain := by
  rw [state_succ, phase_collect]
  unfold step
  simp only [hc, ite_true]
  by_cases first : c.val = 0
  · simp only [first, ite_true, update, adopt, Nat.mul_zero, state_zero]
    split <;> decide
  · simp only [first, ite_false, update, ite_true]
    cases hs : state e (3*c.val) c <;> simp only [adopt, recover] <;>
      repeat' split
    all_goals decide
```

#### countWires

Sum the nonempty entries of the sender-by-receiver packet matrix.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L559)

```lean
/-- Each occupied directed port counts once, even if its receiver has stopped. -/
def countWires (w : Fin n → Fin n → Option Message) :=
  ((List.finRange n).map fun u => ((List.finRange n).map fun v => (w u v).isSome.toNat).sum).sum
```

#### decision

Uncertain and ready have no decision bit. Abort yields false and commit yields true.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L22)

```lean
def decision : Status → Option Bool
  | abort => some false
  | commit => some true
  | _ => none
```

#### decision_of_adopt

Adopting a decision leaves a decided record, whether the receiver was previously decided or undecided.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L475)

```lean
theorem decision_of_adopt {x y : Status} (h : decision y ≠ none) :
    ∃ b, decision (adopt x y) = some b := by
  cases x <;> cases y <;> simp_all [adopt, decision]
```

#### fits_next

The old records obey the old case with the smaller set of live participants at the next boundary.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L202)

```lean
theorem fits_next {t x m} (fit : Fits e t x m) (q : Fin n) :
    Allows m (∀ p, e.input p = true) (live e.stop (t+1) q) (x q) :=
  allows_shrink (fit q) (live_before e (Nat.le_succ t))
```

#### frozen

A participant that skips this round keeps its status even if it sent part of a broadcast.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L152)

```lean
theorem frozen {t : Nat} {q : Fin n} (h : live e.stop (t+1) q = false) :
    state e (t+1) q = state e t q := by simp [state_succ, step, h]
```

#### halt_count

A round scheduled as halt has no occupied ports.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L604)

```lean
theorem halt_count {t : Nat} (h : phase n t = .halt) : roundMessages e t = 0 := by
  simp [roundMessages, countWires, packet, wire, h, offer, List.map_const', List.sum_replicate_nat]
```

#### heard

A status is present if the coordinator holds it or a port contains that report.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L75)

```lean
/-- The coordinator counts its own status locally. Empty report slots
contribute no status. A poll with only uncertain reports resolves to abort. -/
def heard (own : Status) (box : Fin n → Option Message) (s : Status) : Bool :=
  decide (own = s ∨ ∃ u, box u = some (.report s))
```

#### live_before

A participant live at the later boundary was live throughout the earlier prefix.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L165)

```lean
theorem live_before {k t : Nat} {q : Fin n} (le : k ≤ t) (h : live e.stop t q = true) :
    live e.stop k q = true := by
  cases hs : e.stop q <;> simp_all [live] <;> omega
```

#### messages

The count at boundary t sums exactly the wire rounds with indices below t.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L565)

```lean
def messages : Nat → Nat
  | 0 => 0
  | t+1 => messages t + roundMessages e t
```

#### middle_coordinator

A coordinator that completes its middle round promotes ready to commit and otherwise keeps its status.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L462)

```lean
theorem middle_coordinator (c : Fin n) (hc : live e.stop (3*c.val+2) c = true) :
    state e (3*c.val+2) c =
      (if state e (3*c.val+1) c = ready then commit else state e (3*c.val+1) c) := by
  rw [state_succ, phase_middle, broadcast_step]
  simp [hc]
```

#### offer

Polls send to the coordinator. Announcements go from the coordinator to its peers.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L65)

```lean
def offer (ph : Phase n) (u v : Fin n) (yes : Bool) (s : Status) : Option Message :=
  match ph with
  | .votes c => if v = c ∧ u ≠ c then some (.vote yes) else none
  | .reports c => if v = c ∧ u ≠ c then some (.report s) else none
  | .broadcast c last => if u = c ∧ v ≠ c then signal last s else none
  | .halt => none
```

#### phase_collect

Wire index 3c collects votes for c = 0 and status reports for each later coordinator.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L433)

```lean
theorem phase_collect (c : Fin n) :
    phase n (3*c.val) = if c.val = 0 then .votes c else .reports c := by
  have div : 3*c.val / 3 = c.val := by omega
  have remd : 3*c.val % 3 = 0 := by omega
  simp [phase, div, remd, c.isLt, show 3*c.val = 0 ↔ c.val = 0 by omega]
```

#### phase_halt

The calendar selects halt at every wire index at least 3n.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L598)

```lean
theorem phase_halt {t : Nat} (h : 3*n ≤ t) : phase n t = .halt := by
  simp [phase, show ¬t/3 < n by omega]
```

#### phase_last

At wire index 3c+2, participant c can broadcast commit.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L444)

```lean
theorem phase_last (c : Fin n) : phase n (3*c.val+2) = .broadcast c true := by
  have div : (3*c.val+2) / 3 = c.val := by omega
  have remd : (3*c.val+2) % 3 = 2 := by omega
  simp [phase, div, remd, c.isLt]
```

#### phase_middle

At wire index 3c+1, participant c makes the middle announcement.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L439)

```lean
theorem phase_middle (c : Fin n) : phase n (3*c.val+1) = .broadcast c false := by
  have div : (3*c.val+1) / 3 = c.val := by omega
  have remd : (3*c.val+1) % 3 = 1 := by omega
  simp [phase, div, remd, c.isLt]
```

#### prefix_bound

Multiply the per-round bound by the number of elapsed rounds.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L620)

```lean
theorem prefix_bound (t : Nat) : messages e t ≤ t*(n-1) := by
  induction t with
  | zero => simp [messages]
  | succ t ih => rw [messages, Nat.succ_mul]; exact Nat.add_le_add ih (roundMessages_bound e t)
```

#### receive

An empty coordinator port leaves a peer's status alone.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L85)

```lean
def receive (own : Status) : Option Message → Status
  | some .announceReady => ready
  | some .announceAbort => abort
  | some .announceCommit => commit
  | _ => own
```

#### round_accounting

The count from the vector evaluator equals the count over all physical arrivals of the round program.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L569)

```lean
theorem round_accounting (t : Nat) :
    roundMessages e t = countWires (StoppingRounds.arrival (program n) e t) := by
  simp only [roundMessages, funext (fun u => funext (arrival_eq_packet e t u))]
```

#### runMessages

Accumulate the Chapter 6 round interpreter's physical arrivals from boundary zero.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L573)

```lean
def runMessages : Nat → Nat
  | 0 => 0
  | t+1 => runMessages t + countWires (StoppingRounds.arrival (program n) e t)
```

#### self_silent

A participant's own directed slot is always empty.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L607)

```lean
theorem self_silent (t : Nat) (q : Fin n) : packet e t q q = none := by
  simp [packet, wire, StoppingConsensus.no_self_send]
```

#### sender_live

Emission requires a sender still live before the round. It may stop during that round.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L169)

```lean
theorem sender_live {t : Nat} {u v : Fin n} (gate : emitted e.stop e.fragment t u v = true) :
    live e.stop t u = true := by
  cases hs : e.stop u <;> simp_all [emitted, live] <;> omega
```

#### signal

The middle round can carry any of the three announcements. The last carries commit only.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L56)

```lean
/-- The middle round announces ready or an existing decision. The last
round repeats commit only. -/
def signal (last : Bool) (s : Status) : Option Message :=
  match s with
  | commit => some .announceCommit
  | ready => if last then none else some .announceReady
  | abort => if last then none else some .announceAbort
  | uncertain => none
```

#### snapshot

Build a vector of statuses from the previous vector so polling a peer reads an already computed value.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L118)

```lean
/-- Tabulate all local statuses once per boundary. Each inbox reads the
previous vector, including when several senders stop on the same transition. -/
def snapshot : Nat → Vector Status n
  | 0 => Vector.replicate n uncertain
  | t+1 =>
    let old := snapshot t
    Vector.ofFn (step e t (phase n t) old.get)
```

#### state_succ

The next vector entry comes from applying the selected phase to this boundary.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L133)

```lean
theorem state_succ (t : Nat) (q : Fin n) :
    state e (t+1) q = step e t (phase n t) (state e t) q := by
  simp [state, snapshot, Vector.get] <;> rfl
```

#### state_zero

All participants are uncertain before the first vote is sent.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L130)

```lean
@[simp] theorem state_zero (q : Fin n) : state e 0 q = uncertain := by
  simp [state, snapshot, Vector.get]
```

#### step

Every process completing the round uses the actual inbox. Others retain their old state.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L113)

```lean
def step (t : Nat) (ph : Phase n) (x : Fin n → Status) (q : Fin n) : Status :=
  if live e.stop (t+1) q then
    update ph q (e.input q) (x q) (fun u => wire e t ph x u q)
  else x q
```

#### survivor_sends

The stopping gate permits every nonself port when the sender completes the round.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L173)

```lean
theorem survivor_sends {t : Nat} {u v : Fin n} (alive : live e.stop (t+1) u = true)
    (ne : u ≠ v) : emitted e.stop e.fragment t u v = true := by
  cases hs : e.stop u <;> simp_all [emitted, live] <;> omega
```

#### tally

Only the coordinator's vote is counted locally. The remaining entries come from the physical vote round.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L334)

```lean
def tally (c : Fin n) := allYes c (e.input c) (fun u => wire e 0 (.votes c) (state e 0) u c)
```

#### tally_requires_yes

A positive tally certifies that every original vote was yes.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L336)

```lean
theorem tally_requires_yes (c : Fin n) (h : tally e c = true) : ∀ p, e.input p = true := by
  simp only [tally, allYes, Bool.and_eq_true, decide_eq_true_eq] at h
  intro p
  by_cases eq : p = c
  · exact eq ▸ h.1
  · have pkt := h.2 p eq
    unfold wire at pkt
    split at pkt
    · simpa [offer, eq] using pkt
    · contradiction
```

#### update

Vote collection, recovery and both broadcasts each have their own local update. Decided participants retain their decision.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L91)

```lean
def update (ph : Phase n) (q : Fin n) (yes : Bool) (own : Status)
    (box : Fin n → Option Message) : Status :=
  adopt own <| match ph with
  | .votes c => if q = c then (if allYes c yes box then ready else abort)
                else (if yes then own else abort)
  | .reports c => if q = c then recover own box else own
  | .broadcast c last =>
    if q = c then (if last = false ∧ own = ready then commit else own)
    else receive own (box c)
  | .halt => own
```

#### votes_safe

The first tally either certifies unanimity or leaves the population in states compatible with abort.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L355)

```lean
theorem votes_safe (c : Fin n) : ∃ m, Fits e 1 (step e 0 (.votes c) (state e 0)) m := by
  cases ht : tally e c with
  | true =>
    have allVotes := tally_requires_yes e c ht
    refine ⟨.openVote, fun q => ?_⟩
    rw [votes_step]
    cases hl : live e.stop 1 q <;> by_cases eq : q = c <;>
      simp [ht, allVotes, eq, Allows]
  | false =>
    refine ⟨.aborting, fun q => ?_⟩
    rw [votes_step]
    cases hl : live e.stop 1 q <;> by_cases eq : q = c <;> cases hv : e.input q <;>
      simp [ht, eq, Allows]
```

#### votes_step

A surviving no voter aborts. The coordinator becomes ready exactly when its tally succeeds.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L347)

```lean
theorem votes_step (c q : Fin n) : step e 0 (.votes c) (state e 0) q =
    (if live e.stop 1 q then
      if q = c then (if tally e c then ready else abort) else if e.input q then uncertain else abort
     else uncertain) := by
  by_cases eq : q = c
  · subst q; simp [step, update, adopt, tally, wire, offer]
  · simp [step, update, eq, adopt]
```

#### votes_time

The initial wire index is the only index at which the calendar collects votes.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L369)

```lean
theorem votes_time {t : Nat} {c : Fin n} (h : phase n t = .votes c) : t = 0 := by
  unfold phase at h
  repeat' split at h
  all_goals simp_all
```

#### wire

A physical packet requires both a nominal message and a directed send allowed by the sender's schedule and fragment.

[Lean source](../DistributedAlgorithms/ThreePhaseCommit.lean#L110)

```lean
def wire (t : Nat) (ph : Phase n) (x : Fin n → Status) (u v : Fin n) : Option Message :=
  if emitted e.stop e.fragment t u v then offer ph u v (e.input u) (x u) else none
```

#### History

Keep the input, successive inboxes indexed by sender, and the decision record at every boundary of the prefix.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L380)

```lean
structure History (n : Nat) where
  input : Bool
  inboxes : List (Fin n → Option Bool)
  records : List (Option Bool)
```

#### Local

The input bit and the optional decision are separate fields. A no vote is present even at a boundary where the decision is empty.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L21)

```lean
structure Local where
  vote : Bool
  decision : Option Bool
  deriving DecidableEq, Repr
```

#### abort_of_missing_vote

One empty remote slot suffices for a coordinator taking its first update to record abort.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L139)

```lean
theorem abort_of_missing_vote (p : Fin n) (ne : p ≠ c) (missing : packet c e 0 p c = none)
    (alive : live e.stop 1 c = true) : (run c e 1 c).decision = some false := by
  simp only [coordinator_one, alive, ↓reduceIte]
  cases r : result c e with
  | false => rfl
  | true =>
    have yes := ((result_yes_iff c e).mp r).2 p ne
    simp [missing] at yes
```

#### coordinator_crash_zero

A coordinator stopping at index zero skips its first update and stays undecided at all boundaries.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L332)

```lean
/-- Stopping at wire index zero prevents even the coordinator's first update. -/
theorem coordinator_crash_zero (stop : e.stop c = some 0) (t : Nat) :
    (run c e t c).decision = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [frozen c e t c (by simp [live, stop]), ih]
```

#### count_peers

Removing the coordinator from the list of all participants leaves exactly n−1 identities.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L289)

```lean
theorem count_peers : (List.finRange n).countP (fun p => p != c) = n-1 := by
  rw [List.countP_eq_length_filter, ← (List.nodup_finRange n).erase_eq_filter,
    List.length_erase_of_mem (List.mem_finRange c), List.length_finRange]
```

#### first_agrees

A peer that aborts early holds a no vote. An affirmative tally would require a yes from that very voter.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L156)

```lean
theorem first_agrees (q : Fin n) {b : Bool} (h : (run c e 1 q).decision = some b) :
    b = result c e := by
  by_cases eq : q = c
  · subst q
    rw [coordinator_one] at h
    split at h <;> simp_all
  · rw [peer_one c e q eq] at h
    split at h
    · rename_i early
      cases r : result c e with
      | false => simpa using h.symm
      | true =>
        have yes := result_requires_yes c e r q
        simp [early.2] at yes
    · contradiction
```

#### frozen

A process that misses an update carries its entire previous state across the transition.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L62)

```lean
theorem frozen (t : Nat) (q : Fin n) (h : live e.stop (t+1) q = false) :
    run c e (t+1) q = run c e t q :=
  congrArg StoppingRounds.Local.state (StoppingRounds.frozen (program c) e t q h)
```

#### hidden_peer_packet

In either execution every incoming slot of every peer is empty at every round. The only first-round receiver is the coordinator.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L355)

```lean
theorem hidden_peer_packet (b : Bool) (q : Fin n) (ne : q ≠ c) (t : Nat) (p : Fin n) :
    packet c (hiddenVoteRun c b) t p q = none := by
  match t with
  | 0 => simp [packet_zero, ne]
  | 1 =>
    by_cases eq : p = c
    · subst p
      simp [packet_one, emitted, hiddenVoteRun]
    · simp [packet_one, eq]
  | k+2 => exact packet_silent c _ (by omega) p q
```

#### messages

The total at boundary t counts the packets sent in transitions zero through t−1.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L247)

```lean
/-- Boundary t has seen exactly the transitions with indices less than t. -/
def messages : Nat → Nat
  | 0 => 0
  | t+1 => messages t + roundMessages c e t
```

#### messages_after_two

At every boundary from two onward, the cumulative number of packets equals the boundary-two total.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L308)

```lean
theorem messages_after_two (k : Nat) : messages c e (k+2) = messages c e 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, messages, roundMessages_silent c e (by omega), Nat.add_zero, ih]
```

#### newDecision

The coordinator tallies its first inbox. A peer with a no input can abort on that same update. In the next round a peer reads the coordinator's port.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L38)

```lean
/-- A negative voter can decide during its first update. In round two a peer
consults only the coordinator's port. The program latches the first decision. -/
def newDecision (t : Nat) (q : Fin n) (own : Local) (inbox : Fin n → Option Bool) : Option Bool :=
  match t with
  | 0 => if q = c then some (tally c own.vote inbox) else if own.vote then none else some false
  | 1 => if q = c then none else inbox c
  | _ + 2 => none
```

#### offer

At index 0 a peer offers its vote to the coordinator. At index 1 the coordinator offers its recorded decision to each peer. Later rounds offer nothing.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L31)

```lean
/-- The only two wire formats are distinguished by the synchronous round. -/
def offer (t : Nat) (u v : Fin n) (own : Local) : Option Bool :=
  match t with
  | 0 => if u ≠ c ∧ v = c then some own.vote else none
  | 1 => if u = c ∧ v ≠ c then own.decision else none
  | _ + 2 => none
```

#### packet_one

Each permitted notification carries the coordinator's record at boundary one. An empty record yields an empty wire.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L91)

```lean
theorem packet_one (u v : Fin n) :
    packet c e 1 u v = (if emitted e.stop e.fragment 1 u v ∧ u = c ∧ v ≠ c
      then (run c e 1 c).decision else none) := by
  by_cases eq : u = c
  · subst u
    cases gate : emitted e.stop e.fragment 1 c v <;>
      simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer, run, gate]
  · simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer, eq]
```

#### packet_silent

At transition indices two and above every directed slot is empty for every schedule and fragment.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L100)

```lean
theorem packet_silent {t : Nat} (ht : 2 ≤ t) (u v : Fin n) : packet c e t u v = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer]
```

#### packet_zero

Only a peer-to-coordinator port can carry a vote. If the mask permits the send, its payload is the peer's actual input.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L85)

```lean
theorem packet_zero (u v : Fin n) :
    packet c e 0 u v = (if emitted e.stop e.fragment 0 u v ∧ u ≠ c ∧ v = c
      then some (e.input u) else none) := by
  cases gate : emitted e.stop e.fragment 0 u v <;>
    simp [packet, StoppingRounds.arrival, StoppingRounds.slot, program, offer, StoppingRounds.run, gate]
```

#### result

Evaluate the coordinator's rule on its input and all its first-round wire slots. The execution records this value only if the coordinator updates.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L112)

```lean
/-- Value of the round-one tally on the actual incoming wires. It enters the
coordinator's record only if the coordinator takes that update. -/
def result := tally c (e.input c) (fun p => packet c e 0 p c)
```

#### result_of_delivery

If each peer's first-round packet gets through, the tally is the conjunction of all inputs, counting the coordinator locally.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L202)

```lean
theorem result_of_delivery (delivered : ∀ p, p ≠ c → emitted e.stop e.fragment 0 p c = true) :
    result c e = decide (∀ p, e.input p = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [result_yes_iff, decide_eq_true_eq]
  constructor
  · intro h
    exact result_requires_yes c e ((result_yes_iff c e).mpr h)
  · intro h
    exact ⟨h c, fun p ne => by simp [packet_zero, delivered p ne, ne, h p]⟩
```

#### result_requires_yes

An affirmative tally implies an affirmative input at every participant. Each successful remote slot can only contain that sender's vote.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L148)

```lean
theorem result_requires_yes (h : result c e = true) (p : Fin n) : e.input p = true := by
  obtain ⟨own, peers⟩ := (result_yes_iff c e).mp h
  by_cases eq : p = c
  · simpa [eq] using own
  · have wire := peers p eq
    rw [packet_zero] at wire
    split at wire <;> simp_all
```

#### roundMessages_bound

The vote column and the notification row each exclude the coordinator's self port. All later rounds are silent.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L293)

```lean
theorem roundMessages_bound (t : Nat) : roundMessages c e t ≤ n-1 := by
  rw [← count_peers c]
  match t with
  | 0 =>
    rw [roundMessages_zero]
    apply List.countP_mono_left
    intro p _ h
    by_cases eq : p = c <;> simp_all [packet_zero]
  | 1 =>
    rw [roundMessages_one]
    apply List.countP_mono_left
    intro p _ h
    by_cases eq : p = c <;> simp_all [packet_one]
  | k+2 => simp [roundMessages_silent c e (show 2 ≤ k+2 by omega)]
```

#### run_after_two

The local program has no further updates to make after the notification round. Every later local state equals the boundary-two state.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L104)

```lean
/-- No local field changes after the second update, even when a later crash occurs. -/
theorem run_after_two (k : Nat) (q : Fin n) : run c e (k+2) q = run c e 2 q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, run_succ]
    split <;> simp [newDecision, ih]
```

#### run_succ

A live process consults the actual sender-indexed inbox. A stopped process keeps the state it had before the round.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L66)

```lean
theorem run_succ (t : Nat) (q : Fin n) :
    run c e (t+1) q =
      let own := run c e t q
      if live e.stop (t+1) q then
        {own with decision := own.decision.or (newDecision c t q own (fun p => packet c e t p q))}
      else own := by
  cases h : live e.stop (t+1) q <;> simp [run, StoppingRounds.run, h] <;> rfl
```

#### run_zero

At boundary zero the process has its own input and an empty decision record.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L60)

```lean
theorem run_zero (q : Fin n) : run c e 0 q = ⟨e.input q, none⟩ := rfl
```

#### sum_occupied

Summing the natural-number encodings of a Boolean predicate counts the elements that satisfy it.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L264)

```lean
theorem sum_occupied (xs : List (Fin n)) (f : Fin n → Bool) :
    (xs.map fun p => (f p).toNat).sum = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases h : f p <;> simp [h, ih, Nat.add_comm]
```

#### sum_single_port

In a finite port sum supported on one identity, the sum equals the value at that identity.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L252)

```lean
/-- A sum with one possible nonzero position reduces to that position. -/
theorem sum_single_port (f : Fin n → Nat) (silent : ∀ p, p ≠ c → f p = 0) :
    ((List.finRange n).map f).sum = f c := by
  have forList (xs : List (Fin n)) : (xs.map f).sum = xs.count c * f c := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      by_cases eq : p = c
      · simp [eq, ih, Nat.add_mul, Nat.add_comm]
      · simp [eq, ih, silent p eq]
  simpa [(List.nodup_finRange n).count_of_mem (List.mem_finRange c)] using forList (List.finRange n)
```

#### tally

For the coordinator's own position, read its local vote. Every other position must contain an affirmative packet.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L26)

```lean
/-- The coordinator fills its own position from local storage. Every remote
position must actually contain a yes for the tally to succeed. -/
def tally (own : Bool) (inbox : Fin n → Option Bool) : Bool :=
  decide (∀ p, (if p = c then some own else inbox p) = some true)
```

#### vote_immutable

At every boundary the stored vote equals that process's original input, including after it stops.

[Lean source](../DistributedAlgorithms/TwoPhaseCommit.lean#L74)

```lean
theorem vote_immutable (t : Nat) (q : Fin n) : (run c e t q).vote = e.input q := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ]; split <;> exact ih
```
