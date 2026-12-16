"""Regression check for adding a chapter to the same atlas."""
from copy import deepcopy
from functools import cache
import json
import re
import unittest
from xml.etree import ElementTree
from star_chart import build_atlas


# Section numbers are public bookmarks.
EXERCISES = 25 - 1
TRACE = 26 - 1
SECTION_MAP = 27 - 1
LINK = re.compile(r"\[\[([^|]+)\|([^|]+)\|([^\]]+)\]\]")


PUBLISHED_READER = "https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html"


def published_markdown_target(href):
    if href.startswith("index.en.html#stars"):
        return PUBLISHED_READER + href.removeprefix("index.en.html")
    return href


@cache
def extracted_declarations():
    from build import declarations

    return declarations()


def declarations():
    """Reuse this run's extraction while giving each test its own data."""
    return deepcopy(extracted_declarations())


class ChapterEightReadingMapTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nodes = declarations()

    def check_links(self, text, sections):
        """Resolve both halves of every link and return the reader destinations."""
        destinations = []
        for label, md, route in LINK.findall(text):
            if route.startswith("#source/"):
                name = route.removeprefix("#source/")
                self.assertIn(name, self.nodes)
                node = self.nodes[name]
                self.assertEqual(md, f"../{node['path']}#L{node['line']}")
                self.assertEqual(label, name.rsplit(".", 1)[-1])
                destinations.append(name.removeprefix("DistributedAlgorithms.IOA."))
            elif route.startswith("#chapter/8/section/"):
                index = int(route.rsplit("/", 1)[1])
                self.assertIn(index, range(1, len(sections) + 1))
                self.assertEqual(md, f"#section-8-{index}")
                self.assertEqual(label, sections[index - 1]["title"])
                destinations.append(index)
            else:
                self.assertTrue(md.startswith("https://"))
                self.assertEqual(md, route)
                destinations.append(md)
        return destinations

    def test_public_bookmarks(self):
        from build import DOCS, load

        headings = [
            '8.1–8.2 · Finite schedules and hiding',
            '§8.2.1 · Theorem 8.1 · Projecting an execution and its trace',
            '§8.2.1 · Theorems 8.2–8.3 · Pasting local executions',
            '§8.2.2 · Hiding output actions',
            '§8.3 · Theorem 8.4 · Projecting a fair execution',
            '§8.3 · Theorems 8.5–8.6 · Pasting fair executions',
            '§8.3 · Theorem 8.7 · Extending a finite execution fairly',
            '§§8.4–8.5.3 · Theorem 8.8 · When safety and liveness coincide',
            '§8.5.3 · Theorem 8.9 · Decomposing a trace property',
            '§8.5.4 · Theorem 8.10 · Composing trace guarantees',
            '§8.5.4 · Theorem 8.11 · Preserving a safety property',
            '§8.5.5 · Theorems 8.12–8.13 · Matching an execution by simulation',
            '§8.5.1 · Reachable-state invariants and observed histories',
            '§8.6 · Time bounds for asynchronous tasks',
            '§8.7 · Indistinguishable executions',
            '§8.8 · Randomized executions',
            '§8.5.5 · Example 8.5.6 · Two FIFO channels in series',
            '§8.5.3 · Example 8.5.3 · Decisions after an input',
            '§8.5.2 · Example 8.5.1 · Which actions can fairness guarantee?',
            '§8.5.4 · Example 8.5.5 · Alternating handshake',
            '§8.5.4 · Example 8.5.4 · Process and channel safety',
            '§8.9 · Origins and further reading',
            '§8.10 · Exercise guide',
        ]
        sections = load("sections.json")["8"]
        chapter = (DOCS / "chapter-08.en.md").read_text()
        anchors = re.findall(r'<a id="section-8-(\d+)"></a>\n\n## ([^\n]+)', chapter)
        expected = [(str(i), titles) for i, titles in enumerate(headings, 1)]
        self.assertEqual(anchors[:23], expected)
        self.assertEqual([s["title"] for s in sections[:23]], [title for _, title in expected])
        self.assertIn(("24", sections[23]["title"]), anchors)
        self.assertIn(("#section-8-24", "#chapter/8/section/24"),
                      [(md, route) for _, md, route in LINK.findall(sections[0]["text"])])

    def test_section_map(self):
        from build import load

        paper = "https://groups.csail.mit.edu/tds/papers/Lynch/CWI89.pdf"
        publisher = next(url for label, url in load("rights.json")["links"]
                         if label == "Publisher’s book record")
        # Printed section, then example or theorem number(s) where applicable.
        # Repeated printed headings must lead to their individual reader stops.
        stops = [
            ("8.1", 1, "Automaton Execution"),
            ("8.1 8.1.1", 17, "SerialFIFO.channel"),
            ("8.1 8.1.2", 21, "ProcessChannelSafety.ProcessStep"),
            ("8.1 8.1.3", 25, "FIFOExecutions.drained_execution FIFOExecutions.pending_execution "
                               "FIFOExecutions.sends_execution FIFOExecutions.sends_stateAt"),
            ("8.2.1 8.2.1", 26, "TwoProcessAddition.history TwoProcessAddition.initialized_execution "
                                 "TwoProcessAddition.addition_trace"),
            ("8.2.1 8.1", 2, "family_execution_projection family_trace_projection"),
            ("8.2.1 8.2 8.3", 3, "family_execution_pasting family_trace_pasting"),
            ("8.2.2", 4, "isTrace_hideOutputs_iff"),
            ("8.3 8.3.1", 25, "FIFOExecutions.enabled_iff FIFOExecutions.drained_fair "
                               "FIFOExecutions.pending_unfair FIFOExecutions.sends_unfair"),
            ("8.3 8.3.2", 27, "ClockRequestFairness.finite_unfair ClockRequestFairness.unanswered_suffix "
                              "ClockRequestFairness.clock_executions"),
            ("8.3 8.3.3", 28, "FairNetworkProgress.fifo_delivery FairNetworkProgress.recurring_sends "
                               "FairNetworkProgress.recurring_decisions FairNetworkProgress.missing_init_no_decision "
                               "FairNetworkProgress.no_finite_all_initialized"),
            ("8.3 8.4", 5, "family_fair_execution_projection family_fair_trace_projection"),
            ("8.3 8.5 8.6", 6, "family_fair_execution_pasting family_fair_trace_pasting"),
            ("8.3 8.7", 7, "fair_execution_extension_with_inputs fair_trace_extension_with_inputs"),
            ("8.4", 8, "ExternalSignature.Matches TraceProperty"),
            ("8.5.1", 13, "Automaton.isInvariant_of_step"),
            ("8.5.2 8.5.1", 19, "TraceProperty.Satisfies TraceProperty.FairSatisfies"),
            ("8.5.3 8.5.2", 13, "Validity.satisfies_iff_invariant"),
            ("8.5.3 8.5.3", 18, "DecisionLiveness.singleDecision_isLive DecisionLiveness.recurringDecision_isLive"),
            ("8.5.3 8.8", 8, "TraceProperty.accepts_iff_over_of_safety_liveness"),
            ("8.5.3 8.9", 9, "TraceProperty.exists_safety_liveness_decomposition"),
            ("8.5.4 8.10", 10, "TraceProperty.satisfies_product TraceProperty.fairSatisfies_product"),
            ("8.5.4 8.5.4", 21, "ProcessChannelSafety.trace_safety"),
            ("8.5.4 8.11", 11, "TraceProperty.family_safety_preservation"),
            ("8.5.4 8.5.5", 20, "HandshakePreservation.trace_alternates"),
            ("8.5.5 8.12", 12, "IsSimulation.trace_inclusion"),
            ("8.5.5 8.13", 12, "IsSimulation.execution_correspondence"),
            ("8.5.5 8.5.6", 17, "SerialFIFO.trace_inclusion"),
            ("8.6 8.6.1", 14, "DecisionNetwork.timeToDecide_le"),
            ("8.7", 15, "Path.IndistinguishableTo.coordinate_eq_of_localCount_eq"),
            ("8.8", 16, "ProbAutomaton.Scheduler.fair_iff"),
            ("8.9", 22, f"{paper} {publisher}"),
            ("8.10", 23, ""),
        ]

        sections = load("sections.json")["8"]
        self.assertGreaterEqual(len(sections), 24)
        history = self.check_links(sections[21]["text"], sections)
        self.assertLessEqual({paper, publisher, 9, 11, 16}, set(history))
        rows = sections[23]["table"]["rows"]
        self.assertEqual(len(rows), len(stops))
        for (numbers, index, evidence), (heading, _, sources) in zip(stops, rows):
            with self.subTest(stop=heading):
                self.assertEqual(re.findall(r"8(?:\.\d+)+", heading), numbers.split())
                if numbers in ("8.1 8.1.3", "8.2.1 8.2.1", "8.3 8.3.1", "8.3 8.3.2", "8.3 8.3.3"):
                    self.assertEqual(heading, f"§{numbers.split()[0]} · "
                                     f"Example {numbers.split()[1]}")
                targets = self.check_links(sources, sections)
                self.assertIn(index, targets)
                self.assertLessEqual(set(evidence.split()), set(targets))

    def test_exercise_evidence(self):
        from build import load

        # Include each assigned theorem clause, and both ingredients of the partial proof.
        evidence = {
            1: [21],
            2: [2, 3, "family_execution_projection", "family_trace_projection",
                "family_execution_pasting", "family_trace_pasting"],
            3: [5, 6, "family_task_enabled_iff", "family_fair_execution_projection", "family_fair_trace_projection",
                "family_fair_execution_pasting", "family_fair_trace_pasting"],
            7: [7, "fair_execution_extension", "fair_trace_extension",
                "fair_execution_extension_with_inputs", "fair_trace_extension_with_inputs"],
            12: [13, 7, "TraceProperty.finiteTrace_iff_all_traces", "fair_trace_extension"],
            15: [11, "TraceProperty.preserves_familyProduct", "TraceProperty.accepts_filter_of_preserves",
                 "TraceProperty.accepts_of_preserves", "TraceProperty.family_safety_preservation"],
            16: [12, "IsSimulation.trace_inclusion", "IsSimulation.execution_correspondence"],
        }

        proved, partial, deferred = "Proved", "Partial", "Deferred"
        sections = load("sections.json")["8"]
        rows = sections[22]["table"]["rows"]
        self.assertEqual([r[0] for r in rows], [f"8.{i}" for i in range(1, 17)])
        statuses = {i: proved for i in (2, 3, 7, 15, 16)}
        statuses[12] = partial
        for i, row in enumerate(rows, 1):
            with self.subTest(exercise=i):
                self.assertEqual(len(row), 4)
                _, task, status, refs = row
                self.assertEqual(status, statuses.get(i, deferred))
                if i in (8, 9, 10):
                    self.assertIn("fairtraces(B) ⊆ fairtraces(A)", task)
                targets = self.check_links(refs, sections)
                self.assertLessEqual(set(evidence.get(i, [])), set(targets))
                if i == 16:
                    for number, name in (("8.12", "trace_inclusion"), ("8.13", "execution_correspondence")):
                        self.assertIn(f"{number} · [[{name}|", refs)




class AtlasGrowthTest(unittest.TestCase):

    def test_bounded_bypass_lockout(self):
        from build import DOCS

        prefix = "DistributedAlgorithms.MutualExclusion."
        key = "bounded-bypass-lockout"
        theorem = prefix + "theorem_10_8"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["steps"][-1], theorem)
        routes = {route for section in book["sections"]["10"]
                  for _, _, route in LINK.findall(section["text"])}
        page = (DOCS / "chapter-10.en.md").read_text()
        self.assertIn("277–278", page)
        self.assertIn(f'<a id="{key}"></a>', page)
        self.assertIn("#read/" + key, routes)
        self.assertIn("#stars/chapter/10/" + theorem, routes)
        for name in question["steps"]:
            node = book["nodes"][name]
            self.assertEqual(node["chapter"], 10)
            self.assertIn("#source/" + name, routes)
            self.assertIn(f"(../{node['path']}#L{node['line']})", page)
            self.assertIsNotNone(plate.find(f'.//*[@data-star="{name}"]'))
        for caller, callees in {
            "eventually_trying_step": ["enabled_of_active"],
            "trying_service_of_bounded_bypass": ["eventually_trying_step", "grants_during_persistent_try"],
            "theorem_10_8": ["trying_service_of_bounded_bypass"],
        }.items():
            refs = book["nodes"][prefix + caller]["refs"]
            for callee in callees:
                self.assertIn(prefix + callee, refs)

    def test_individual_time_bounds(self):
        from build import DOCS

        prefix = "DistributedAlgorithms.MutualExclusion."
        key = "individual-time-bounds"
        theorem = prefix + "theorem_10_9"
        epochs = "DistributedAlgorithms.IOA.Path.clock_for_windows"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        self.assertGreaterEqual(len(book["sections"]["10"]), 12)
        section = book["sections"]["10"][11]
        self.assertIn("10.9", section["title"])
        self.assertIn("277–278", section["text"])
        links = LINK.findall(section["text"])
        for row in section["table"]["rows"]:
            for cell in row:
                links.extend(LINK.findall(cell))
        routes = [route for _, _, route in links]
        self.assertIn("#read/" + key, routes)
        self.assertIn("#stars/chapter/10/" + theorem, routes)
        page = (DOCS / "chapter-10.en.md").read_text()
        for anchor in ("section-10-12", key):
            self.assertIn(f'<a id="{anchor}"></a>', page)
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["steps"][-1], theorem)
        nodes = book["nodes"]
        for _, href, route in links:
            self.assertIn(f"({published_markdown_target(href)})", page)
            if route.startswith("#source/"):
                node = nodes[route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        for name in question["steps"]:
            self.assertIn("#source/" + name, routes)
            self.assertIsNotNone(plate.find(f'.//*[@data-star="{name}"]'))
        clock = prefix + "fair_process_clock_of_service"
        implication = prefix + "lockoutFree_of_time_bounds"
        self.assertIn(epochs, nodes[clock]["refs"])
        self.assertIn(clock, nodes[prefix + "fair_process_clock"]["refs"])
        active_step = prefix + "eventually_active_step"
        self.assertIn(prefix + "enabled_of_active", nodes[active_step]["refs"])
        self.assertIn(prefix + "eventually_active_step_of_enabled", nodes[active_step]["refs"])
        self.assertIn(prefix + "pending_request", nodes[prefix + "individual_service_of_timed"]["refs"])
        for name in (clock, prefix + "individual_service_of_timed"):
            self.assertIn(name, nodes[implication]["refs"])
        for name in (active_step, implication):
            self.assertIn(name, nodes[theorem]["refs"])

    def test_dijkstra_entry_time(self):
        from build import DOCS

        prefix = "DistributedAlgorithms.MutualExclusion.Dijkstra."
        key = "dijkstra-entry-time"
        theorem = prefix + "literal_theorem_10_7"
        plate = ElementTree.parse(DOCS / "stars.svg")
        self.assertIsNotNone(plate.find(f'.//*[@data-star="{theorem}"]'))
        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["steps"][-1], theorem)
        routes = {route for section in book["sections"]["10"]
                  for _, _, route in LINK.findall(section["text"])}
        for name in question["steps"]:
            self.assertEqual(book["nodes"][name]["chapter"], 10)
            self.assertIn("#source/" + name, routes)
        self.assertIn("#read/" + key, routes)
        self.assertIn("#stars/chapter/10/" + theorem, routes)
        for dep in ("deadline_round", "grant_in_rounds", "grantRounds_eq"):
            self.assertIn(prefix + dep, book["nodes"][theorem]["refs"])
        chapter = (DOCS / "chapter-10.en.md").read_text()
        self.assertIn("274–276", chapter)
        self.assertIn("13nℓ", chapter)

    def test_dijkstra_scan_and_progress(self):
        from build import DOCS

        prefix = "DistributedAlgorithms.MutualExclusion.Dijkstra."
        key = "dijkstra-mutual-exclusion"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        chapter = (DOCS / "chapter-10.en.md").read_text()
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["steps"][-1], prefix + "literal_theorem_10_6")
        self.assertIn(f'<a id="{key}"></a>', chapter)
        self.assertIn("265–269", chapter)
        links = [link for section in book["sections"]["10"] for link in LINK.findall(section["text"])]
        routes = {route for _, _, route in links}
        for short in ("machine", "reachable_mutex", "global_progress", "literal_theorem_10_6",
                      "literal_singleton_not_solves", "machine_eq_with_peers", "vacuous_theorem_10_6"):
            name = prefix + short
            node = book["nodes"][name]
            self.assertIn("#source/" + name, routes)
            self.assertIn(f"(../{node['path']}#L{node['line']})", chapter)
            self.assertEqual(node["chapter"], 10)
            self.assertIsNotNone(plate.find(f'.//*[@data-star="{name}"]'))
        self.assertIn("#read/" + key, routes)
        self.assertIn("#stars/chapter/10/" + prefix + "literal_theorem_10_6", routes)
        for caller, callees in {
            "literal_theorem_10_6": ["solves_of_scanOK"],
            "vacuous_theorem_10_6": ["solves_of_scanOK"],
            "solves_of_scanOK": ["reachable_mutex", "reachable_cyclic", "global_progress"],
            "global_progress": ["entry_progress", "exit_progress"],
            "entry_progress": ["cohort", "contender_turn", "final_owner", "others_clear"],
            "literal_singleton_not_solves": ["literal_closed_singleton_fair"],
        }.items():
            refs = book["nodes"][prefix + caller]["refs"]
            for callee in callees:
                self.assertIn(prefix + callee, refs)

    def test_mutual_exclusion_enabledness(self):
        from build import DOCS

        prefix = "DistributedAlgorithms.MutualExclusion."
        key = "mutual-exclusion-enabledness"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-10.en.md").read_text()
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 10)
        self.assertEqual(question["steps"][-1], prefix + "enabled_at_raw_prefix")
        self.assertIn(f'<a id="{key}"></a>', page)
        self.assertIn("264–265", page)
        sections = book["sections"]["10"]
        routes = []
        for section in sections:
            for _, href, route in LINK.findall(section["text"]):
                self.assertIn(f"({published_markdown_target(href)})", page)
                if route.startswith("#source/"):
                    node = book["nodes"][route.removeprefix("#source/")]
                    self.assertEqual(href, f"../{node['path']}#L{node['line']}")
                routes.append(route)
        self.assertIn("#source/" + prefix + "fair_terminal_holder", routes)
        self.assertIn("#stars/chapter/10/" + prefix + "enabled_of_active", routes)
        for name in question["steps"] + [prefix + "terminal_remainder", prefix + "fair_terminal_holder"]:
            self.assertEqual(book["nodes"][name]["chapter"], 10)
            self.assertEqual(book["stars"]["paths"][name][-1], name)
            self.assertIsNotNone(plate.find(f'.//*[@data-star="{name}"]'))
        for caller, callees in {
            "enabled_at_raw_prefix": ["observe_prefix", "enabled_of_active"],
            "enabled_of_active": ["enabled_of_active_of_drain", "finite_drain"],
            "enabled_of_active_of_drain": ["returning_extension", "disabled_stays", "enabled_iff_local"],
            "finite_drain": ["finite_drain_of_progress"],
            "finite_drain_of_progress": ["remaining_step_of_wellFormed", "holder_returns_of_wellFormed"],
            "remaining_step": ["remaining_step_of_wellFormed"],
            "holder_returns": ["holder_returns_of_wellFormed"],
            "returning_extension": ["replay_prefix", "DistributedAlgorithms.IOA.fair_execution_extension"],
            "fair_terminal_holder": ["DistributedAlgorithms.IOA.Path.fair_iff_of_finite"],
            "disabled_stays": ["disabled_step", "enabled_iff_local"],
            "closed": ["DistributedAlgorithms.SharedMemory.LocalReplay.systemEffect"],
        }.items():
            refs = book["nodes"][prefix + caller]["refs"]
            for callee in callees:
                self.assertIn(callee if "." in callee else prefix + callee, refs)

    def test_shared_memory_probabilistic_and_exercise_evidence(self):
        from build import DOCS

        module = "DistributedAlgorithms.SharedMemory.Probabilistic"
        key = "shared-memory-probabilistic"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        sections = book["sections"]["9"]
        model, guide, exercises = sections[10:13]
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertEqual(question["table"]["rows"], [
            [b, "1/2", "true", "true", "false"] for b in ("false", "true")])
        for num, section in enumerate((model, guide, exercises), 11):
            self.assertIn(f"§9.{num - 4}", section["title"])
            self.assertIn(f'<a id="section-9-{num}"></a>', page)
        self.assertIn(f'<a id="{key}"></a>', page)
        self.assertEqual([r[0] for r in guide["table"]["rows"]], [
            "Lynch–Fischer [216]", "Kruskal–Rudolph–Snir [171]",
            "Dwork–Herlihy–Waarts [103]", "Lynch–Saias–Segala [208]"])
        for row, evidence in zip(guide["table"]["rows"], (
                "LocalReplay.heap_frame", "SplitRegisterAgreement.AccessRule.outcome",
                "Complexity.one_access_two_timings", "Probabilistic.Example.selected")):
            self.assertIn("#source/DistributedAlgorithms.SharedMemory." + evidence, row[2])
        proved, witness, deferred = (('Proved as assigned', 'Verified witness', 'Deferred'))
        rows = exercises["table"]["rows"]
        self.assertEqual([(r[0], r[2]) for r in rows], [
            ("9.1(a)", proved), ("9.1(b)", deferred), ("9.2", proved), ("9.3", deferred),
            ("9.4", witness), ("9.4", deferred), ("9.5", deferred)])
        for row, evidence in ((0, "AtomicFirstAgreement.fair_satisfies"),
                              (2, "ClosedUserAgreement.fair_satisfies"),
                              (4, "SplitRegisterAgreement.reachable_disagreement")):
            self.assertIn("#source/DistributedAlgorithms.SharedMemory." + evidence, rows[row][3])

        fields = [model["text"], guide["text"], exercises["text"]]
        fields.extend(row[-1] for row in guide["table"]["rows"] + rows)
        routes = []
        for _, href, route in LINK.findall(" ".join(fields)):
            self.assertIn(f"({published_markdown_target(href)})", page)
            routes.append(route)
            if route.startswith("#source/"):
                node = book["nodes"][route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
            elif route.startswith("#chapter/9/section/"):
                i = int(route.rsplit("/", 1)[1])
                self.assertEqual(href, f"#section-9-{i}")
                self.assertIn(f'<a id="section-9-{i}"></a>', page)
        self.assertIn(f"#read/{key}", routes)
        self.assertIn(f"#stars/chapter/9/{module}.Example.one_step_mass", routes)

        for name in ("Rules", "algorithm", "access_enabled_iff", "proc_support_iff",
                     "access_support_iff", "algorithm_step_iff", "algorithm_resolution",
                     "algorithm_sampled_frame", "Example.variable_free_coin", "withUsers",
                     "closed_step_iff", "Example.initialized_access"):
            self.assertIn(f"#source/{module}.{name}", routes)
            self.assertIn(f"{module}.{name}", question["steps"])
        for name in ("Scheduler", "Scheduler.Resolves", "Scheduler.Fair"):
            self.assertIn(f"#source/DistributedAlgorithms.IOA.ProbAutomaton.{name}", routes)

        for name in question["steps"]:
            self.assertEqual(book["nodes"][name]["module"], module)
            self.assertEqual(book["stars"]["paths"][name][-1], name)
            self.assertIsNotNone(plate.find(f".//*[@data-star='{name}'][@data-sector='{module}']"))
        for target, dependency in (("sampled_frame", "resolution_execution"),
                                   ("resolution_execution", "closed_step_iff"),
                                   ("closed_step_iff", "algorithm_step_iff"),
                                   ("algorithm_step_iff", "access_support_iff"),
                                   ("algorithm_step_iff", "proc_support_iff"),
                                   ("algorithm_resolution", "algorithm_step_iff"),
                                   ("Example.variable_free_coin", "installProc"),
                                   ("Example.one_step_mass", "Example.chosen_law"),
                                   ("Example.resolves", "Example.one_step_mass"),
                                   ("Example.initialized_access", "Example.resolves")):
            self.assertIn(f"{module}.{dependency}", book["nodes"][f"{module}.{target}"]["refs"])

    def test_shared_memory_stopping_failures(self):
        from build import DOCS

        module = "DistributedAlgorithms.SharedMemory.StoppingFailures"
        key = "shared-memory-stopping-failures"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        prior, section = book["sections"]["9"][8:10]
        self.assertIn("#section-9-10|#chapter/9/section/10", prior["text"])
        self.assertIn("§9.6", section["title"])
        for text in ("251", "#chapter/9/section/11", "#chapter/9/section/13"):
            self.assertIn(text, section["text"])
        for anchor in ("section-9-10", key):
            self.assertIn(f'<a id="{anchor}"></a>', page)

        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertEqual(question["table"]["rows"], [
            ["init₁(false)", "none", "false", "read"], ["stop₀", "some false", "true", "read"],
            ["init₀(true)", "some true", "true", "read"], ["read₁", "some true", "true", "write"]])
        links = LINK.findall(section["text"])
        for _, sources in section["table"]["rows"]:
            links.extend(LINK.findall(sources))
        routes = []
        for _, href, route in links:
            routes.append(route)
            self.assertIn(f"({published_markdown_target(href)})", page)
            if route.startswith("#source/"):
                name = route.removeprefix("#source/")
                node = book["nodes"][name]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
                self.assertIn(name, question["steps"])
                self.assertEqual(node["chapter"], 9)
                self.assertEqual(book["stars"]["paths"][name][-1], name)
                self.assertIsNotNone(plate.find(f".//*[@data-star='{name}'][@data-sector='{module}']"))
        self.assertIn(f"#read/{key}", routes)
        self.assertIn(f"#stars/chapter/9/{module}.changing_input_peer_access", routes)
        for theorem in ("halt", "stop_frame", "peerView", "peer_opportunity", "no_controlled_after_stop",
                        "tasks_disabled_after_stop", "closed_tasks_disabled_after_stop",
                        "changing_input_peer_access"):
            self.assertIn(f"#source/{module}.{theorem}", routes)
        refs = book["nodes"][f"{module}.tasks_disabled_after_stop"]["refs"]
        for theorem in ("stopped_after_stop", "task_disabled"):
            self.assertIn(f"{module}.{theorem}", refs)
        example = book["nodes"][f"{module}.changing_input_peer_access"]["refs"]
        self.assertIn("DistributedAlgorithms.SharedMemory.SplitRegisterAgreement.read_step", example)

    def test_shared_memory_complexity(self):
        from build import DOCS

        key = "shared-memory-complexity"
        module = "DistributedAlgorithms.SharedMemory.Complexity"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        previous, section = book["sections"]["9"][7:9]
        self.assertIn("#section-9-9|#chapter/9/section/9", previous["text"])
        self.assertIn("§9.5", section["title"])
        self.assertIn("250–251", section["text"])
        self.assertIn("ℵ₀", section["text"])
        for anchor in ("section-9-9", key):
            self.assertIn(f'<a id="{anchor}"></a>', page)

        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertEqual(question["table"]["rows"], [
            ["init", "0", "0", "0"], ["access", "1", "1", "2"], ["decide", "1", "2", "4"]])
        links = LINK.findall(section["text"])
        for _, sources in section["table"]["rows"]:
            links.extend(LINK.findall(sources))
        routes = []
        for _, href, route in links:
            routes.append(route)
            self.assertIn(f"({published_markdown_target(href)})", page)
            if route.startswith("#source/"):
                name = route.removeprefix("#source/")
                node = book["nodes"][name]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
                self.assertEqual(node["chapter"], 9)
                self.assertIn(name, question["steps"])
                self.assertEqual(book["stars"]["paths"][name][-1], name)
                self.assertIsNotNone(plate.find(f".//*[@data-star='{name}'][@data-sector='{module}']"))
        self.assertIn(f"#read/{key}", routes)
        self.assertIn(f"#stars/chapter/9/{module}.one_access_two_timings", routes)
        for result in ("process_opportunity", "clock_nonempty", "event_time_isLUB",
                       "elapsed_time_isLUB", "one_access_two_timings", "signatureSpace",
                       "finite_space", "nat_cell_space", "example_elapsed_time"):
            self.assertIn(f"#source/{module}.{result}", routes)
        for name in ("Admissible", "timeUntil", "timeBetween"):
            self.assertIn(f"DistributedAlgorithms.IOA.Path.{name}", question["steps"])
        nodes = book["nodes"]
        self.assertIn("DistributedAlgorithms.IOA.Path.clock_nonempty_of_finite_tasks",
                      nodes[f"{module}.clock_nonempty"]["refs"])
        self.assertIn(f"{module}.exampleClock", nodes[f"{module}.one_access_two_timings"]["refs"])
        dependencies = set(nodes[f"{module}.example_elapsed_time"]["refs"])
        for lemma in ("process_opportunity", "elapsed_time_isLUB", "one_access_two_timings"):
            self.assertIn(f"{module}.{lemma}", dependencies)
        self.assertIn(f"{module}.sharedSpace", nodes[f"{module}.signatureSpace"]["refs"])

    def test_variable_type_composition(self):
        from build import DOCS

        key = "variable-type-composition"
        module = "DistributedAlgorithms.SharedMemory.VariableTypeComposition"
        typed = "DistributedAlgorithms.SharedMemory.SplitRegisterAgreement"
        operations = ("read_x", "read_y", "write_x", "write_y")
        edges = {
            "compose": [f"{typed}.VariableType"],
            "components": [f"{typed}.register"],
            "twoRegisters": [f"{module}.compose", f"{module}.components"],
            "compose_initial": [f"{module}.compose"],
            "unique_owner": [f"{module}.compose"],
            "apply_eq_iff": [f"{module}.compose"],
            "twoRegisters_initial": [f"{module}.twoRegisters", f"{module}.compose_initial"],
            **{op: [f"{module}.twoRegisters", f"{module}.apply_eq_iff"] for op in operations},
            "write_responses_ne": [f"{module}.write_x", f"{module}.write_y"],
        }
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        sections = book["sections"]["9"]
        for i in (3, 5, 6):
            self.assertIn("#section-9-8|#chapter/9/section/8", sections[i]["text"])
        section = sections[7]
        for locator in ("9.4.5", "249–250", "9.5"):
            self.assertIn(locator, section["text"])
        self.assertIn('<a id="section-9-8"></a>', page)
        self.assertIn(f'<a id="{key}"></a>', page)
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertEqual(question["table"]["rows"], [
            ['(4, "red")', "read-x", "(x, 4)", '(4, "red")'],
            ['(4, "red")', "read-y", '(y, "red")', '(4, "red")'],
            ['(4, "red")', "write-x(8)", "(x, ack)", '(8, "red")'],
            ['(8, "red")', 'write-y("blue")', "(y, ack)", '(8, "blue")']])
        nodes = book["nodes"]
        links = LINK.findall(section["text"])
        for _, sources in section["table"]["rows"]:
            links.extend(LINK.findall(sources))
        routes = []
        for _, href, route in links:
            self.assertIn(f"({published_markdown_target(href)})", page)
            routes.append(route)
            if route.startswith("#source/"):
                node = nodes[route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        self.assertIn(f"#read/{key}", routes)
        self.assertIn(f"#stars/chapter/9/{module}.write_responses_ne", routes)
        for caller, callees in edges.items():
            name = f"{module}.{caller}"
            self.assertLessEqual(set(callees), set(nodes[name]["refs"]))
            self.assertIn(name, question["steps"])
            self.assertEqual(nodes[name]["chapter"], 9)
            self.assertEqual(book["stars"]["paths"][name][-1], name)
            self.assertIsNotNone(plate.find(f".//*[@data-star='{name}'][@data-sector='{module}']"))
            if nodes[name]["kind"] == "theorem":
                self.assertIn(f"#source/{name}", routes)

    def test_legal_register_traces(self):
        from build import DOCS

        key = "legal-register-traces"
        module = "DistributedAlgorithms.SharedMemory.LegalRegisterTraces"
        names = [f"{module}.{leaf}" for leaf in (
            "legalFiniteTrace_iff_replay", "infiniteExecution_trace",
            "printed_trace", "stale_read_illegal")]
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        section = book["sections"]["9"][6]["text"]
        self.assertIn('<a id="section-9-7"></a>', page)
        self.assertIn(f'<a id="{key}"></a>', page)
        self.assertNotIn("9.4.4–9.4.5", page)
        for text in ("9.4.4", "249", "read/0, write(8)/ack, read/8", "9.4.5"):
            self.assertIn(text, section)
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertEqual(question["table"]["rows"], [
            ["0", "read", "0", "0"], ["0", "write(8)", "ack", "8"],
            ["8", "read", "8", "8"]])
        nodes = book["nodes"]
        routes = []
        for _, href, route in LINK.findall(section):
            self.assertIn(f"({published_markdown_target(href)})", page)
            routes.append(route)
            if route.startswith("#source/"):
                node = nodes[route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        self.assertIn(f"#read/{key}", routes)
        for name in names:
            self.assertIn(f"#source/{name}", routes)
            self.assertIn(name, question["steps"])
            self.assertEqual(nodes[name]["kind"], "theorem")
            self.assertEqual(book["stars"]["paths"][name][-1], name)
        for name in names[-2:]:
            self.assertIn(f"#stars/chapter/9/{name}", routes)
            self.assertIn(f"{module}.read_write_read_iff", nodes[name]["refs"])
            self.assertIsNotNone(plate.find(f".//*[@data-star='{name}'][@data-sector='{module}']"))
        self.assertIn(names[0], nodes[f"{module}.read_write_read_iff"]["refs"])
        self.assertIn(f"{module}.replay_invocations", nodes[names[0]]["refs"])

    def test_restricted_read_modify_write(self):
        from build import DOCS

        key = "restricted-read-modify-write"
        module = "DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite"
        rmw = "DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement.rmw"
        operations = ("compareAndSwap", "swap", "testAndSet", "fetchAndAdd")
        result = f"{module}.restrict_apply"
        plate = ElementTree.parse(DOCS / "stars.svg")

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        self.assertNotIn("9.4.3–9.4.5", page)
        self.assertIn('<a id="section-9-6"></a>', page)
        self.assertIn(f'<a id="{key}"></a>', page)
        section = book["sections"]["9"][5]["text"]
        for locator in ("9.4.3", "248–249", "9.4.4", "9.4.5"):
            self.assertIn(locator, section)
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertEqual(question["table"]["rows"], [
            ["CAS(4, 9)", "4", "4", "9"], ["CAS(4, 9)", "7", "7", "7"],
            ["swap(9)", "7", "7", "9"], ["test-and-set()", "0", "0", "1"],
            ['fetch-and-add("b")', '"a"', '"a"', '"ab"']])
        nodes = book["nodes"]
        routes = []
        for _, href, route in LINK.findall(section):
            self.assertIn(f"({published_markdown_target(href)})", page)
            routes.append(route)
            if route.startswith("#source/"):
                node = nodes[route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        self.assertIn(f"#read/{key}", routes)
        self.assertIn(f"#stars/chapter/9/{result}", routes)
        self.assertIn(rmw, nodes[f"{module}.restrict"]["refs"])
        for op in operations:
            name = f"{module}.{op}"
            law = name + "_apply"
            self.assertIn(f"{module}.restrict", nodes[name]["refs"])
            self.assertIn(law, question["steps"])
            self.assertIn(f"#source/{law}", routes)
            self.assertEqual(nodes[law]["kind"], "theorem")
        for name in question["steps"]:
            self.assertEqual(nodes[name]["chapter"], 9)
            self.assertEqual(book["stars"]["paths"][name][-1], name)


        self.assertIsNotNone(plate.find(f".//*[@data-star='{result}'][@data-sector='{module}']"))

    def test_read_modify_write_agreement(self):
        from build import DOCS

        module = "DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement"
        atomic = "DistributedAlgorithms.SharedMemory.AtomicFirstAgreement"
        typed = "DistributedAlgorithms.SharedMemory.SplitRegisterAgreement"
        key = "read-modify-write-agreement"
        result = f"{module}.system_eq"

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        self.assertNotIn("9.4.2–9.4.5", page)
        self.assertIn('<a id="section-9-5"></a>', page)
        self.assertIn(f'<a id="{key}"></a>', page)
        section = book["sections"]["9"][4]["text"]
        for locator in ("247–248", "9.4.2", "9.1.1"):
            self.assertIn(locator, section)
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertEqual(question["table"]["rows"], [
            ["access(0)", "9", "∅", "9", "9"], ["access(1)", "7", "9", "9", "9"]])
        nodes = book["nodes"]
        routes = []
        for _, href, route in LINK.findall(section):
            self.assertIn(f"({published_markdown_target(href)})", page)
            routes.append(route)
            if route.startswith("#source/"):
                node = nodes[route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        self.assertIn(f"#read/{key}", routes)
        self.assertIn(f"#stars/chapter/9/{result}", routes)
        self.assertIn(f"#source/{module}.access_iff", routes)
        self.assertIn(f"#source/{atomic}.ready_input", routes)
        for name in question["steps"]:
            self.assertEqual(nodes[name]["chapter"], 9)
            self.assertEqual(book["stars"]["paths"][name][-1], name)
        for caller, callee in [
            ("Access", f"{typed}.AccessRule.outcome"),
            ("accessRule", f"{module}.offer"),
            ("accessRule", f"{module}.afterReturn"),
            ("access_iff", f"{atomic}.access"),
            ("step_iff", f"{module}.access_iff"),
            ("system_eq", f"{module}.step_iff"),
            ("trace_safety", f"{atomic}.trace_safety"),
            ("fair_satisfies", f"{atomic}.fair_trace_transfer"),
            ("fair_satisfies", f"{module}.fair_trace_iff"),
        ]:
            self.assertIn(callee, nodes[f"{module}.{caller}"]["refs"])


        plate = ElementTree.parse(DOCS / "stars.svg")
        self.assertIsNotNone(plate.find(f".//*[@data-star='{result}'][@data-sector='{module}']"))

    def test_split_register_agreement(self):
        from build import DOCS

        module = "DistributedAlgorithms.SharedMemory.SplitRegisterAgreement"
        atomic = "DistributedAlgorithms.SharedMemory.AtomicFirstAgreement"
        key = "split-register-agreement"
        witness = f"{module}.reachable_disagreement"
        mismatch = f"{module}.single_invocation_mismatch"

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        nodes = book["nodes"]
        page = (DOCS / "chapter-09.en.md").read_text()
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertIn(f'<a id="{key}"></a>', page)
        self.assertIn('<a id="section-9-4"></a>', page)
        rows = question["table"]["rows"]
        self.assertEqual([r[0] for r in rows], [
            "init(0,4)", "init(1,9)", "read(0)", "read(1)", "write(0,4)",
            "write(1,9)", "decide(0,4)", "decide(1,9)"])
        self.assertEqual(rows[3][1:], ["∅", "4", "9"])
        self.assertEqual(rows[-1][1:], ["9", "4", "9"])
        section = book["sections"]["9"][3]["text"]
        for locator in ("244–247", "9.4.1", "9.4.5"):
            self.assertIn(locator, section)
        routes = []
        for _, href, route in LINK.findall(section):
            self.assertIn(f"({published_markdown_target(href)})", page)
            routes.append(route)
            if route.startswith("#source/"):
                node = nodes[route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        self.assertIn(f"#read/{key}", routes)
        self.assertIn(f"#stars/chapter/9/{witness}", routes)
        self.assertIn(f"#source/{mismatch}", routes)
        self.assertIn(f"#stars/chapter/9/{mismatch}", routes)
        self.assertIn(mismatch, question["steps"])
        self.assertEqual(nodes[mismatch]["kind"], "theorem")
        self.assertIn(f"#source/{atomic}.agreement", routes)
        for name in question["steps"]:
            self.assertEqual(nodes[name]["module"], module)
            self.assertEqual(book["stars"]["paths"][name][-1], name)
        for caller, callee in [
            ("system", "DistributedAlgorithms.SharedMemory.LocalReplay.system"),
            ("rules", f"{module}.AccessRule.outcome"),
            ("initialized_execution", f"{module}.read_step"),
            ("initialized_execution", f"{module}.write_step"),
            ("visible_trace", f"{module}.initialized_execution"),
            ("disagreement", f"{module}.visible_trace"),
            ("reachable_disagreement", f"{module}.disagreement"),
            ("atomic_excludes_trace", f"{atomic}.trace_safety"),
            ("single_invocation_mismatch", f"{atomic}.receive"),
            ("single_invocation_mismatch", f"{atomic}.access"),
            ("single_invocation_mismatch", f"{module}.cell"),
        ]:
            self.assertIn(callee, nodes[f"{module}.{caller}"]["refs"])


        plate = ElementTree.parse(DOCS / "stars.svg")
        self.assertIsNotNone(plate.find(f".//*[@data-star='{witness}'][@data-sector='{module}']"))
        self.assertIsNotNone(plate.find(f".//*[@data-star='{mismatch}'][@data-sector='{module}']"))

    def test_shared_memory_local_replay(self):
        from build import DOCS

        module = "DistributedAlgorithms.SharedMemory.LocalReplay"
        projection = "DistributedAlgorithms.IOA.Path.IndistinguishableTo"
        key = "shared-memory-local-replay"
        step, fragment = (f"{module}.{leaf}" for leaf in ("replay_step", "replay_fragment"))

        html = (DOCS / "index.en.html").read_text()
        book = json.loads(re.search(r'<script type="application/json" id="book">(.*?)</script>',
                                    html, re.DOTALL)[1])
        page = (DOCS / "chapter-09.en.md").read_text()
        nodes = book["nodes"]
        question, = (q for q in book["questions"] if q["id"] == key)
        self.assertEqual(question["chapter"], 9)
        self.assertIn(f'<a id="{key}"></a>', page)
        section = book["sections"]["9"][2]
        self.assertIn("239–244", section["text"])
        self.assertIn('<a id="section-9-3"></a>', page)
        links = LINK.findall(section["text"])
        routes = [route for _, _, route in links]
        self.assertIn(f"#source/{projection}", routes)
        self.assertIn(f"#source/{module}.Indistinguishable", routes)
        self.assertIn(f"#source/{step}", routes)
        self.assertIn(f"#stars/chapter/9/{fragment}", routes)
        self.assertIn(f"#read/{key}", routes)
        for _, href, route in links:
            self.assertIn(f"({published_markdown_target(href)})", page)
            if route.startswith("#source/"):
                node = nodes[route.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        self.assertEqual(question["steps"][-1], fragment)
        for name in question["steps"]:
            self.assertEqual(nodes[name]["chapter"], 9)
            self.assertEqual(nodes[name]["module"], module)
            self.assertEqual(book["stars"]["paths"][name][-1], name)
        for caller, callee in [(fragment, step), (step, f"{module}.closed_step_iff"),
                               (f"{module}.enabled_iff_of_view", step)]:
            self.assertIn(callee, nodes[caller]["refs"])


        plate = ElementTree.parse(DOCS / "stars.svg")
        self.assertIsNotNone(plate.find(f".//*[@data-star='{fragment}'][@data-sector='{module}']"))

    def test_closed_user_agreement(self):
        from build import DOCS, load

        nodes = declarations()
        module = "DistributedAlgorithms.SharedMemory.ClosedUserAgreement"
        algorithm = "DistributedAlgorithms.SharedMemory.AtomicFirstAgreement"
        ioa = "DistributedAlgorithms.IOA"
        key = "closed-user-agreement"
        route, = (q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(route["chapter"], 9)
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 9)
        edges = {
            "reachable_sync": [f"{module}.local_step"],
            "error_free": [f"{module}.reachable_sync"],
            "init_unique": [f"{module}.init_first"],
            "fair_supply": [f"{module}.error_free", f"{ioa}.family_task_enabled_iff"],
            "fair_response": [f"{algorithm}.input_has_decision", f"{ioa}.family_fair_execution_projection"],
            "projected_word": [f"{ioa}.family_observable_projection"],
            "trace_safety": [f"{algorithm}.trace_safety", f"{module}.init_unique"],
            "fair_trace_outcome": [f"{module}.fair_supply", f"{algorithm}.trace_first_input"],
            "fair_satisfies": [f"{module}.fair_trace_outcome"],
        }
        for caller, dependencies in edges.items():
            with self.subTest(caller=caller):
                self.assertTrue(set(dependencies) <= set(nodes[f"{module}.{caller}"]["refs"]))

        page = (DOCS / "chapter-09.en.md").read_text()
        section, = (s for s in load("sections.json")["9"] if f"#read/{key}]]" in s["text"])
        for locator in ["9.2.1", "241–243", "9.2", "9.3"]:
            self.assertIn(locator, section["text"])
        links = LINK.findall(section["text"])
        self.assertIn(f"#stars/chapter/9/{module}.fair_satisfies", [target for _, _, target in links])
        for _, href, target in links:
            self.assertIn(f"({published_markdown_target(href)})", page)
            if target.startswith("#source/"):
                node = nodes[target.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        for name in route["steps"]:
            node = nodes[name]
            self.assertEqual(node["module"], module)
            self.assertIn(f"../{node['path']}#L{node['line']}", page)
        question = next(q for q in load("questions.json") if q["id"] == key)
        rows = question["table"]["rows"]
        self.assertEqual(rows[2], ["access(1)", "9", "wait", "wait"])
        self.assertEqual(rows[-1], ["decide(1,9)", "9", "done(9)", "done(9)"])

    def test_atomic_first_agreement(self):
        from build import DOCS, load

        nodes = declarations()
        module = "DistributedAlgorithms.SharedMemory.AtomicFirstAgreement"
        key = "atomic-first-agreement"
        route, = (q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(route["chapter"], 9)
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 9)
        for caller, callee in [
            ("validity", "history"),
            ("agreement", "register_stable"),
            ("first_input_progress", "input_has_decision"),
            ("input_has_decision", "fair_reaches_done"),
            ("trace_safety", "decision_unique"),
            ("trace_first_input", "first_input_progress"),
            ("fair_trace_clauses", "trace_first_input"),
            ("fair_trace_clauses", "trace_safety"),
            ("fair_satisfies", "fair_trace_clauses"),
            ("fair_trace_transfer", "fair_satisfies"),
        ]:
            self.assertIn(f"{module}.{callee}", nodes[f"{module}.{caller}"]["refs"])
        page = (DOCS / "chapter-09.en.md").read_text()
        section, = (s for s in load("sections.json")["9"]
                    if f"#read/{key}]]" in s["text"])
        for locator in ["240–241", "9.1(a)", "9.1(b)", "9.2"]:
            self.assertIn(locator, section["text"])
        links = LINK.findall(section["text"])
        self.assertIn(f"#read/{key}", [target for _, _, target in links])
        self.assertIn(f"#stars/chapter/9/{module}.fair_satisfies",
                      [target for _, _, target in links])
        for _, href, target in links:
            self.assertIn(f"({published_markdown_target(href)})", page)
            if target.startswith("#source/"):
                node = nodes[target.removeprefix("#source/")]
                self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        for name in route["steps"]:
            node = nodes[name]
            self.assertEqual(node["module"], module)
            self.assertIn(f"../{node['path']}#L{node['line']}", page)
        entry = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(entry["table"]["rows"][-1], ["init(0,13)", "done", "13", "9", "9"])

    def test_indexed_execution_routes(self):
        from build import DOCS, load

        nodes = declarations()
        expected = {
            "ioa-indexed-projection": ("8.1", "family_trace_projection"),
            "ioa-indexed-pasting": ("8.2–8.3", "family_trace_pasting"),
            "ioa-probabilistic-executions": ("8.8", "ProbAutomaton.Scheduler.fair_iff"),
            "ioa-local-execution-indistinguishability": ("8.7", "Path.IndistinguishableTo.coordinate_eq_of_localCount_eq"),
            "ioa-asynchronous-task-deadlines": ("8.6", "DecisionNetwork.timeToDecide_le"),
            "ioa-reachable-state-invariants": ("8.5.1", "Validity.satisfies_of_step"),
            "ioa-simulation-execution-correspondence": ("8.12", "IsSimulation.trace_inclusion"),
            "ioa-fair-output-traces": ("8.5.1", "FairOutputTraces.not_fairly_satisfies_zero"),
            "ioa-decision-liveness": ("8.5.3", "DecisionLiveness.recurringDecision_isLive"),
            "ioa-fifo-executions": ("8.3.1", "FIFOExecutions.sends_unfair"),
            "ioa-two-process-addition": ("8.2.1", "TwoProcessAddition.addition_trace"),
            "ioa-clock-request-fairness": ("8.3.2", "ClockRequestFairness.clock_executions"),
            "ioa-fair-network-progress": ("8.3.3", "FairNetworkProgress.fair_network_progress"),
            "ioa-serial-fifo": ("8.5.6", "SerialFIFO.trace_inclusion"),
            "ioa-handshake-preservation": ("8.5.5", "HandshakePreservation.trace_alternates"),
            "ioa-process-channel-safety": ("8.5.4", "ProcessChannelSafety.trace_safety"),
            "ioa-safety-property-preservation": ("8.11", "TraceProperty.family_safety_preservation"),
            "ioa-trace-property-composition": ("8.10", "TraceProperty.fairSatisfies_product"),
            "ioa-trace-property-decomposition": ("8.9", "TraceProperty.exists_safety_liveness_decomposition"),
            "ioa-trace-safety-liveness": ("8.8", "TraceProperty.accepts_iff_over_of_safety_liveness"),
            "ioa-fair-execution-extension": ("8.7", "fair_trace_extension_with_inputs"),
            "ioa-fair-execution-pasting": ("8.5–8.6", "family_fair_trace_pasting"),
            "ioa-fair-execution-projection": ("8.4", "family_fair_trace_projection"),
            "ioa-execution-hiding": ("§8.2.2", "isTrace_hideOutputs_iff"),
        }
        for key, (number, theorem) in expected.items():
            route, = (q for q in load("questions.json") if q["id"] == key)
            self.assertEqual(route["chapter"], 8)
            self.assertEqual(route["steps"][-1], "DistributedAlgorithms.IOA." + theorem)
            with self.subTest(key=key):
                chapter = (DOCS / "chapter-08.en.md").read_text()
                section, = (s for s in load("sections.json")["8"] if f"#read/{key}]]" in s["text"])
                self.assertIn(number, section["title"])
                targets = {target for row in section["table"]["rows"] for _, _, target in LINK.findall(row[2])}
                self.assertEqual(targets, {"#source/" + n for n in route["steps"]})
                for name in route["steps"]:
                    node = nodes[name]
                    self.assertEqual(load("atlas-modules.json")[node["module"]]["chapter"], 8)
                    self.assertIn(f"../{node['path']}#L{node['line']}", chapter)
                self.assertEqual(nodes[route["steps"][-1]]["kind"], "theorem")

    def test_fair_network_progress_controls(self):
        from build import ROOT, load

        key = "ioa-fair-network-progress"
        check = "checks/IOAFairNetworkProgress.lean"
        route, = (q for q in load("questions.json") if q["id"] == key)
        actions = ["send x", "send 7", "send 7", "receive x", "receive 7", "receive 7"]
        question = next(q for q in load("questions.json") if q["id"] == key)
        rows = question["table"]["rows"]
        self.assertEqual([row[0] for row in rows], actions)
        sent, received, queue = [], [], []
        for event, *histories in rows:
            kind, message = event.split()
            if kind == "send":
                sent.append(message)
                queue.append(message)
            else:
                self.assertEqual(queue.pop(0), message)
                received.append(message)
            self.assertEqual(histories, ["[" + ", ".join(xs) + "]" for xs in (sent, received, queue)])

        section, = (s for s in load("sections.json")["8"] if f"#read/{key}]]" in s["text"])
        _, md, url = next(link for link in LINK.findall(section["text"]) if check in link[1])
        self.assertTrue(url.endswith(md.removeprefix("..")))
        first, last = map(int, re.fullmatch(rf"\.\./{re.escape(check)}#L(\d+)-L(\d+)", md).groups())
        lines = (ROOT / check).read_text().splitlines()[first - 1:last]
        controls = {line.split()[1] for line in lines if line.startswith("theorem ")}
        self.assertLessEqual({"duplicate_pending", "singleton_stop", "idle_fair", "extra_without_init"},
                             controls)

    def test_process_channel_safety_links(self):
        from build import DOCS, ROOT, load

        key = "ioa-process-channel-safety"
        theorem = "DistributedAlgorithms.IOA.ProcessChannelSafety.trace_safety"
        check = "checks/IOAProcessChannelSafety.lean"
        github = "https://github.com/substratum-labs/distributed-algorithms-in-lean/blob/main/"
        section, = (s for s in load("sections.json")["8"]
                    if f"#read/{key}]]" in s["text"])
        links = LINK.findall(section["text"])
        _, md, web = next(link for link in links if link[1].startswith("../" + check))
        self.assertEqual(web, github + md.removeprefix("../"))
        first, last = map(int, re.fullmatch(r".*#L(\d+)-L(\d+)", md).groups())
        checked = (ROOT / check).read_text().splitlines()[first - 1:last]
        for witness in ("out_of_order", "future_send", "decision_too_early",
                        "different_decision", "extra_trace", "finite_projections_of_infinite_run"):
            self.assertTrue(any(line.split()[:2] == ["theorem", witness] for line in checked))
        _, source, _ = next(link for link in links if link[2] == "#source/" + theorem)
        path, start, end = re.fullmatch(r"(.*)#L(\d+)-L(\d+)", source).groups()
        lines = (DOCS / path).read_text().splitlines()[int(start) - 1:int(end)]
        self.assertTrue(any(line.startswith("theorem trace_safety ") for line in lines))
        chapter = (DOCS / "chapter-08.en.md").read_text()
        self.assertIn(md, chapter)
        self.assertIn(source, chapter)

    def test_crash_image_gluing_and_reader(self):
        import json
        import subprocess
        from build import DOCS, load, ROOT

        key = "crash-image-gluing"
        route = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(route["chapter"], 7)
        nodes = declarations()
        parents = [[1, 1, 1], [1, 1, 2]]
        cases = [[budget, parents] for budget in (0, 1)]
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/CrashImageGluingTrace.lean"],
            cwd=ROOT, text=True, input="".join(json.dumps(case) + "\n" for case in cases))
        rendered = []
        for (budget, _), line in zip(cases, output.splitlines(), strict=True):
            common, union, _ = json.loads(line)
            counts = [sum(len(face) == size for face in group)
                      for group in (common, union) for size in (1, 2)]
            rendered.append([str(budget), *map(str, counts)])
        self.assertEqual(rendered, [["0", "0", "0", "6", "6"], ["1", "2", "1", "16", "23"]])

        question = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(question["table"]["rows"], rendered)
        section, = (s for s in load("sections.json")["7"] if "#read/" + key + "]]" in s["text"])
        links = {target for _, _, target in LINK.findall(section["text"])}
        for name in route["steps"]:
            self.assertIn("#source/" + name, links)
            self.assertEqual(load("atlas-modules.json")[nodes[name]["module"]]["chapter"], 7)
        self.assertEqual(nodes[route["steps"][-1]]["kind"], "theorem")
        chapter = (DOCS / "chapter-07.en.md").read_text()
        for row in [question["table"]["headers"], *rendered]:
            self.assertIn("| " + " | ".join(row) + " |", chapter)

    def test_iterated_crash_overlap_and_reader(self):
        import json
        import subprocess
        from build import DOCS, load, ROOT

        key = "iterated-crash-overlap"
        route = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(route["chapter"], 7)
        nodes = declarations()
        parents = [[1, 1, 1], [1, 1, 2]]
        cases = [[budgets, parents] for budgets in ([0, 1], [1, 0], [1, 1], [1, 1, 1])]
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/IteratedCrashOverlapTrace.lean"],
            cwd=ROOT, text=True, input="".join(json.dumps(case) + "\n" for case in cases))
        rendered = []
        for (budgets, _), line in zip(cases, output.splitlines(), strict=True):
            common, _ = json.loads(line)
            counts = [sum(len(face) == size for face in common) for size in (1, 2)]
            rendered.append([",".join(map(str, budgets)), *map(str, counts)])
        self.assertEqual(rendered, [["0,1", "0", "0"], ["1,0", "2", "1"],
                                    ["1,1", "4", "1"], ["1,1,1", "6", "1"]])

        question = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(question["table"]["rows"], rendered)
        section, = (s for s in load("sections.json")["7"] if "#read/" + key + "]]" in s["text"])
        links = {target for _, _, target in LINK.findall(section["text"])}
        for name in route["steps"]:
            self.assertIn("#source/" + name, links)
            self.assertEqual(load("atlas-modules.json")[nodes[name]["module"]]["chapter"], 7)
        self.assertEqual(nodes[route["steps"][-1]]["kind"], "theorem")
        chapter = (DOCS / "chapter-07.en.md").read_text()
        for row in [question["table"]["headers"], *rendered]:
            self.assertIn("| " + " | ".join(row) + " |", chapter)

    def test_ordered_crash_attachments_and_reader(self):
        from build import DOCS, load, ROOT
        import json
        import subprocess

        key = "ordered-crash-attachments"
        route = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(route["chapter"], 7)
        nodes = declarations()
        pairs = [([7, 7, 7], [7, 0, 7]), ([7, 7, 0], [3, 7, 0]), ([7, 7, 0], [7, 0, 7])]
        queries = "".join(json.dumps([[1, 1, 1], 1, a, b]) + "\n" for a, b in pairs)
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/OrderedCrashAttachmentsTrace.lean"],
            cwd=ROOT, text=True, input=queries)

        def inboxes(masks):
            return " / ".join("".join(str(i) for i in range(3) if mask & (1 << i)) or "–"
                              for mask in masks)

        rendered = []
        for (a, b), line in zip(pairs, output.splitlines(), strict=True):
            left, right, repairs = json.loads(line)
            rendered.append([inboxes(a), inboxes(b), ",".join(map(str, left)),
                             ",".join(map(str, right)), str(len(repairs))])
        self.assertEqual([row[-1] for row in rendered], ["1", "1", "2"])
        question = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(question["table"]["rows"], rendered)
        section, = (s for s in load("sections.json")["7"] if "#read/" + key + "]]" in s["text"])
        links = {target for _, _, target in LINK.findall(section["text"])}
        for name in route["steps"]:
            self.assertIn("#source/" + name, links)
            self.assertEqual(load("atlas-modules.json")[nodes[name]["module"]]["chapter"], 7)
        self.assertEqual(nodes[route["steps"][-1]]["kind"], "theorem")
        chapter = (DOCS / "chapter-07.en.md").read_text()
        for row in [question["table"]["headers"], *rendered]:
            self.assertIn("| " + " | ".join(row) + " |", chapter)

    def test_iterated_crash_fillings_and_reader(self):
        from build import DOCS, load, ROOT
        import sys
        from unittest.mock import patch

        key = "iterated-crash-fillings"
        with patch.object(sys, "path", [str(ROOT / "checks"), *sys.path]):
            from iterated_crash_fillings_reference import (
                READER_PARENT, READER_SCHEDULES, lean_images, reader_row,
            )
            cases = [(READER_PARENT, schedule) for schedule in READER_SCHEDULES]
            rows = [reader_row(bs, image) for (_, bs), image in zip(cases, lean_images(cases), strict=True)]
        self.assertEqual([row[-1] for row in rows], ["0", "12", "18"])
        question = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(question["chapter"], 7)
        nodes = declarations()
        text = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(text["table"]["rows"], rows)
        section, = (s for s in load("sections.json")["7"] if "#read/" + key + "]]" in s["text"])
        links = {target for _, _, target in LINK.findall(section["text"])}
        for name in question["steps"]:
            self.assertIn("#source/" + name, links)
            self.assertEqual(load("atlas-modules.json")[nodes[name]["module"]]["chapter"], 7)
        chapter = (DOCS / "chapter-07.en.md").read_text()
        for row in [text["table"]["headers"], *rows]:
            self.assertIn("| " + " | ".join(row) + " |", chapter)

    def test_iterative_approximate_agreement_and_chapter_seven_map(self):
        import sys
        from build import ROOT, load

        sys.path.insert(0, str(ROOT / 'checks'))
        try:
            from converge_approx_agreement_reference import lean_trace, reader_rows
            rows = reader_rows(lean_trace())
        finally:
            sys.path.pop(0)
        self.assertEqual(len(rows), 5)
        key = 'converge-approx-agreement'
        name = 'DistributedAlgorithms.ConvergeApproxAgreement.solves_approximate_agreement'
        path = next(q for q in load('questions.json') if q['id'] == key)
        self.assertIn(name, path['steps'])
        nodes = declarations()
        self.assertEqual(nodes[name]['kind'], 'theorem')
        q = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(q['table']['rows'], rows)
        sections = load('sections.json')['7']
        section, = [s for s in sections if '#read/' + key + ']]' in s['text']]
        self.assertIn('#source/' + name, section['text'])
        exercises, = [s for s in sections if s['title'].startswith('§7.5')]
        evidence = exercises['table']['rows']
        self.assertEqual([r[0] for r in evidence], [f'7.{i}' for i in range(1, 22)])
        research = 'Research · open'
        self.assertEqual([r[0] for r in evidence if r[2] == research], ['7.10', '7.19'])
        proof_map = sections[-1]['table']['rows']
        self.assertEqual({r[0][:4] for r in proof_map}, {f'§7.{i}' for i in range(1, 6)})
        self.assertTrue(any('#source/' + name in r[2] for r in proof_map))
        chapter = (ROOT / 'docs' / 'chapter-07.en.md').read_text()
        for row in rows:
            self.assertIn('| ' + ' | '.join(row) + ' |', chapter)

    def test_byz_approx_agreement_parallel_origins(self):
        import sys
        from build import ROOT, load

        sys.path.insert(0, str(ROOT / 'checks'))
        try:
            from byz_approx_agreement_reference import lean_trace, reader_rows
            rows = reader_rows(lean_trace())
        finally:
            sys.path.pop(0)
        self.assertEqual(len(rows), 4)
        name = 'DistributedAlgorithms.ByzApproxAgreement.solves_approximate_agreement'
        self.assertEqual(declarations()[name]['kind'], 'theorem')
        key = 'byz-approx-agreement'
        path = next(q for q in load('questions.json') if q['id'] == key)
        self.assertIn(name, path['steps'])
        question = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(question['table']['rows'], rows)
        section, = [s for s in load('sections.json')['7']
                    if '#read/' + key + ']]' in s['text']]
        self.assertIn('#source/' + name, section['text'])
        chapter = (ROOT / 'docs' / 'chapter-07.en.md').read_text()
        for row in rows:
            self.assertIn('| ' + ' | '.join(row) + ' |', chapter)

    def test_set_agreement_lower_bound_reader_and_timed_views(self):
        import sys
        from build import ROOT, load

        sys.path.insert(0, str(ROOT / 'checks'))
        try:
            from set_agreement_lower_bound_reference import READER_MASKS, lean_trace, reader_row, reader_run
            exported = lean_trace([reader_run(m) for m in READER_MASKS])
            rows = [reader_row(m, view) for m, view in zip(READER_MASKS, exported, strict=True)]
        finally:
            sys.path.pop(0)
        name = 'DistributedAlgorithms.SetAgreementLowerBound.round_lower_bound'
        nodes = declarations()
        self.assertEqual(nodes[name]['kind'], 'theorem')
        key = 'set-agreement-lower-bound'
        path = next(q for q in load('questions.json') if q['id'] == key)
        self.assertIn(name, path['steps'])
        question = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(question['table']['rows'], rows)
        text, = [s['text'] for s in load('sections.json')['7'] if '#read/' + key + ']]' in s['text']]
        self.assertIn('#source/' + name, text)
        self.assertIn('#read/' + key, text)
        for row in rows:
            self.assertIn('| ' + ' | '.join(row) + ' |',
                          (ROOT / 'docs' / 'chapter-07.en.md').read_text())

    def test_input_carrier_fillings_and_reader(self):
        from build import DOCS, load, ROOT
        from itertools import product
        import sys
        from unittest.mock import patch

        key = 'input-carrier-fillings'
        with patch.object(sys, 'path', [str(ROOT / 'checks'), *sys.path]):
            from input_carrier_fillings_reference import example_rows, sample_from_lean
            cases = list(product(product((1, 2), repeat=3), ((0,), (1,))))
            rows = example_rows(sample_from_lean(cases))
        self.assertEqual([row[-1] for row in rows], ['0', '7', '0'])
        question = next(q for q in load('questions.json') if q['id'] == key)
        self.assertEqual(question['chapter'], 7)
        nodes = declarations()
        text = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(text['table']['rows'], rows)
        section, = (s for s in load('sections.json')['7'] if '#read/' + key + ']]' in s['text'])
        links = {route for _, _, route in LINK.findall(section['text'])}
        for name in question['steps']:
            self.assertIn('#source/' + name, links)
            self.assertEqual(load('atlas-modules.json')[nodes[name]['module']]['chapter'], 7)
        chapter = (DOCS / 'chapter-07.en.md').read_text()
        for row in [text['table']['headers'], *rows]:
            self.assertIn('| ' + ' | '.join(row) + ' |', chapter)

    def test_crash_filling_views_and_reader(self):
        import itertools
        import json
        import subprocess
        from build import DOCS, load, ROOT

        key = "crash-complex-fillings"
        route = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(route["chapter"], 7)
        nodes = declarations()
        cases = [[3, 7, 1], [4, 15, 1]]
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/CrashComplexTrace.lean"],
            cwd=ROOT, text=True, input="".join(json.dumps(case) + "\n" for case in cases))
        rendered = []
        for (n, _, _), line in zip(cases, output.splitlines(), strict=True):
            faces = [set() for _ in range(4)]
            for outcome in json.loads(line):
                vertices = [(p, mask) for p, mask in enumerate(outcome) if mask]
                for size in range(1, n + 1):
                    faces[size - 1].update(itertools.combinations(vertices, size))
            rendered.append([str(n), *(str(len(cells)) for cells in faces)])
        self.assertEqual(rendered, [["3", "9", "12", "1", "0"], ["4", "16", "42", "32", "1"]])

        question = next(q for q in load("questions.json") if q["id"] == key)
        self.assertEqual(question["table"]["rows"], rendered)
        section, = (s for s in load("sections.json")["7"] if "#read/" + key + "]]" in s["text"])
        links = {target for _, _, target in LINK.findall(section["text"])}
        for name in route["steps"]:
            self.assertIn("#source/" + name, links)
            self.assertEqual(load("atlas-modules.json")[nodes[name]["module"]]["chapter"], 7)
        self.assertEqual(nodes[route["steps"][-1]]["kind"], "theorem")
        chapter = (DOCS / "chapter-07.en.md").read_text()
        for row in [question["table"]["headers"], *rendered]:
            self.assertIn("| " + " | ".join(row) + " |", chapter)

    def test_set_agreement_decisions_proof_links(self):
        from build import load

        module = "DistributedAlgorithms.SetAgreementDecisions"
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 7)
        route = next(q for q in load("questions.json") if q["id"] == "set-agreement-decisions")
        self.assertEqual(route["chapter"], 7)
        nodes = declarations()
        for caller, callees in (
            ("decode_event_eq", ("histories_domain", "decode_state_eq")),
            ("decode_seen_eq", ("decode_event_eq",)),
            ("sperner_parity", ("boundary_count", "facet_parity")),
            ("sperner_cell", ("sperner_parity",)),
            ("decision_obstruction", ("cutoff_prefix", "decode_seen_eq", "sperner_cell")),
        ):
            name = f"{module}.{caller}"
            self.assertIn(name, route["steps"])
            for callee in callees:
                self.assertIn(f"{module}.{callee}", nodes[name]["refs"])
        self.assertIn("DistributedAlgorithms.SetAgreementRounds.step", nodes[module + ".decode_state_eq"]["refs"])
        self.assertIn("DistributedAlgorithms.StoppingPrefix.extend_survivor_iff",
                      nodes[module + ".cutoff_prefix"]["refs"])

        section = load("sections.json")["7"][8]
        self.assertTrue(section["title"].startswith("7.1.3 "))
        links = {target: href for _, href, target in LINK.findall(section["text"])}
        for name in route["steps"]:
            node = nodes[name]
            self.assertEqual(links["#source/" + name], f"../{node['path']}#L{node['line']}")
        self.assertEqual(links["#read/set-agreement-decisions"], "#set-agreement-decisions")

    def test_set_agreement_decisions_reader_trace(self):
        import json
        import subprocess
        from build import DOCS, ROOT, load

        cases = [
            [[3, 5, 7], [0, None, None], [2, 0, 0, 0, 0]],
            [[1], [None], [0, 0, 0]],
            [[4], [1], [1, 1]],
        ]
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/SetAgreementDecisionsTrace.lean"],
            cwd=ROOT, input="".join(json.dumps(case) + "\n" for case in cases), text=True)
        trace, self_port, silent = map(json.loads, output.splitlines())
        expected = [
            [[3, 3, 3], [5, None, None], [7, None, None]],
            [None, [3, None, None], [18, 5, 5]],
            [None, [7, 2, 2], [1, None, 5]],
            [None, [16, None, 2], [4, None, 5]],
            [None, [18, None, 2], [11, 1, 5]],
            [None, [7, 5, 2], [8, None, 5]],
        ]
        self.assertEqual(trace, expected)
        self.assertEqual(self_port, [[[1, 1, 1]], [[4, None, 1]], [[15, None, 1]], [[10, 6, 1]]])
        self.assertEqual(silent, [[[4, 4, 4]], [[8, None, 4]], [None]])

        rows = [[str(t), str(p), *["—" if a is None else str(a) for a in observers[p]]]
                for t, observers in enumerate(trace[:4]) for p in (1, 2)]
        questions = load("questions.json")
        route = next(q for q in questions if q["id"] == "set-agreement-decisions")
        headers = (['Boundary', 'Process', 'State', 'Event', 'Earliest event'])
        self.assertEqual(route["table"]["headers"], headers)
        self.assertEqual(route["table"]["rows"], rows)
        chapter = (DOCS / "chapter-07.en.md").read_text()
        for row in [headers, *rows]:
            self.assertIn("| " + " | ".join(row) + " |", chapter)

    def test_set_agreement_rounds_proof_links(self):
        from build import load

        module = "DistributedAlgorithms.SetAgreementRounds"
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 7)
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "set-agreement-rounds")
        self.assertEqual(route["chapter"], 7)
        for caller, callees in (
            ("reachable_iff_image", ("image_of_reachable", "reachable_of_image")),
            ("reachable_of_image", ("viewFragment", "roundSchedule_emitted")),
            ("extend_predecessor", ("image_of_reachable", "reachable_of_image")),
            ("common_successor_iff", ("face_intersection_iff", "extend_predecessor", "budget_mono")),
            ("immediate_eq_input", ("zero_locality",)),
            ("zero_round_lower_bound", ("immediate_eq_input",)),
            ("lower_bound_of_lt", ("zero_round_lower_bound",)),
        ):
            name = f"{module}.{caller}"
            self.assertIn(name, route["steps"])
            for callee in callees:
                self.assertIn(f"{module}.{callee}", nodes[name]["refs"])
        self.assertIn("DistributedAlgorithms.StoppingConsensus.emitted", nodes[module + ".received"]["refs"])
        self.assertIn("DistributedAlgorithms.FloodMin.rounds", nodes[module + ".lower_bound_of_lt"]["refs"])

        section = load("sections.json")["7"][7]
        self.assertTrue(section["title"].startswith("7.1.3 "))
        links = {target: href for _, href, target in LINK.findall(section["text"])}
        for name in route["steps"]:
            node = nodes[name]
            self.assertEqual(links["#source/" + name], f"../{node['path']}#L{node['line']}")
        self.assertEqual(links["#read/set-agreement-rounds"], "#set-agreement-rounds")
        for url in ("https://www.markrtuttle.com/data/papers/hrt01-disc.pdf",
                    "https://www.educate.elsevier.com/book/details/9781558603486"):
            self.assertEqual(links[url], url)
        for claim in ("F ⊆ Vₚ ⊆ S", "⋂ᵢ Succ(ℓ, Sᵢ) = Succ(ℓ−c, I)", "ℓ ≥ c",
                      "k > 0", "n ≥ f+k+1", "f < k", "k > 1", "f ≥ k", "⌊f/k⌋"):
            self.assertIn(claim, section["text"])

    def test_set_agreement_rounds_reader_views(self):
        import json
        import subprocess
        from build import DOCS, ROOT, load

        old = [3, 5, 7, 11, None]
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/SetAgreementRoundsTrace.lean"],
            cwd=ROOT, input=json.dumps([old, 12, 260]) + "\n", text=True)
        views = json.loads(output)
        self.assertEqual(views, [None, None, [3, None, 7, 11, None], [None, 5, 7, 11, None], None])

        def cell(value):
            return "—" if value is None else str(value)

        rows = [[str(p), cell(a), "—" if view is None else "[" + ", ".join(map(cell, view)) + "]"]
                for p, (a, view) in enumerate(zip(old, views))]
        question = "set-agreement-rounds"
        q = (next(q for q in load("questions.json") if q["id"] == question))
        headers = (['Process ID', 'Prior state', 'View after the round'])
        self.assertEqual(q["table"]["headers"], headers)
        self.assertEqual(q["table"]["rows"], rows)
        for selection in ("0→2", "1→3", "12", "260"):
            self.assertIn(selection, q["intro"])
        markdown = (DOCS / "chapter-07.en.md").read_text()
        for row in [headers, *rows]:
            self.assertIn("| " + " | ".join(row) + " |", markdown)

    def test_floodmin_proof_links(self):
        from build import load

        module = "DistributedAlgorithms.FloodMin"
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 7)
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "floodmin")
        self.assertEqual(route["chapter"], 7)
        for caller, callee in (
            ("old_holder", "packet"), ("liveValues_nested", "old_holder"),
            ("smaller_from_crash", "le_old_of_survivor"), ("one_round_bound", "smaller_from_crash"),
            ("exists_light_round", "crashes_sum_le"), ("k_agreement", "exists_light_round"),
            ("k_agreement", "one_round_bound"), ("k_agreement", "liveValues_nested"),
            ("k_agreement", "decisionValues_eq"), ("validity", "liveValues_nested"),
            ("messages_eq_emissions", "roundPayloads_length"), ("payloadBits_bound", "payloadBits_eq"),
        ):
            self.assertIn(f"{module}.{caller}", route["steps"])
            self.assertIn(f"{module}.{callee}", nodes[f"{module}.{caller}"]["refs"])
        self.assertIn("DistributedAlgorithms.StoppingConsensus.messages_bound",
                      nodes[module + ".messages_bound"]["refs"])

        sections = load("sections.json")["7"]
        task = next(s for s in sections if s["title"].startswith("7.1.1 "))
        protocol = next(s for s in sections if s["title"].startswith("7.1.2 "))
        for section, claims in (
            (task, ("decision_iff", "termination", "stopped_no_decision", "validity", "k_agreement")),
            (protocol, ("packet", "run", "frozen", "liveValues_nested", "smaller_from_crash",
                        "one_round_bound", "crashes_sum_le", "exists_light_round",
                        "k_agreement", "messages_bound", "payloadBits_bound")),
        ):
            links = {(href, target) for _, href, target in LINK.findall(section["text"])}
            for claim in claims:
                name = f"{module}.{claim}"
                node = nodes[name]
                self.assertIn((f"../{node['path']}#L{node['line']}", "#source/" + name), links)
            for href, target in links:
                if target.startswith("#source/"):
                    node = nodes[target.removeprefix("#source/")]
                    self.assertEqual(href, f"../{node['path']}#L{node['line']}")
        self.assertIn("|#floodmin|#read/floodmin]]", protocol["text"])
        self.assertIn("n ≥ f+k+1", task["text"])
        self.assertIn("§7.2", sections[3]["text"])
        self.assertIn("6.852J", protocol["text"])

    def test_floodmin_reader_trace(self):
        import json
        import subprocess
        from build import DOCS, ROOT, load

        fixture = [[0, 1, 4, 5, 6], [0, 0, None, None, None], [(1 << 2) | (1 << 8), 0], 2, 2]
        trace = json.loads(subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/FloodMinTrace.lean"],
            cwd=ROOT, input=json.dumps(fixture) + "\n", text=True))
        self.assertEqual(trace, [
            [[0, 1, 4, 5, 6], 31, 0, [None] * 5],
            [[0, 1, 0, 1, 4], 28, 14, [None] * 5],
            [[0, 1, 0, 0, 0], 28, 26, [None, None, 0, 0, 0]],
        ])

        def cells(values):
            return ", ".join("–" if a is None else str(a) for a in values)

        rows = [[str(t), cells(mins), cells(p for p in range(len(mins)) if mask & (1 << p)),
                 str(count), cells(decisions)] for t, (mins, mask, count, decisions) in enumerate(trace)]
        q = (next(q for q in load("questions.json") if q["id"] == 'floodmin'))
        self.assertEqual(q["table"]["rows"], rows)
        markdown = (DOCS / "chapter-07.en.md").read_text()
        for row in rows:
            self.assertIn("| " + " | ".join(row) + " |", markdown)

    def test_commit_lower_bound_paths_scope_and_gather_trace(self):
        import json
        import subprocess
        from build import ROOT, load

        nodes = declarations()
        commit = "DistributedAlgorithms.CommitLowerBounds."
        temporal = "DistributedAlgorithms.CommitTemporal."
        rounds = "DistributedAlgorithms.StoppingRounds."
        for module in (commit, temporal):
            self.assertEqual(load("atlas-modules.json")[module[:-1]]["chapter"], 7)

        questions = {q["id"]: q for q in load("questions.json")}
        message_path = questions["commit-message-bound"]
        round_path = questions["commit-round-bound"]
        for path, edges in (
            (message_path, [
                (commit+"outside_inbox", commit+"alternate_emitted"),
                (commit+"outside_state", commit+"outside_inbox"),
                (commit+"outside_history", commit+"outside_state"),
                (commit+"lemma_7_26", commit+"outside_history"),
                (temporal+"serial_count", temporal+"serial_senders"),
                (temporal+"lemma_7_27", temporal+"reaches_serial"),
                (temporal+"lemma_7_27", temporal+"serial_count"),
                (commit+"messages_by_decision", commit+"lemma_7_26"),
                (commit+"messages_by_decision", temporal+"lemma_7_27"),
                (commit+"theorem_7_25", commit+"messages_by_decision"),
                (commit+"theorem_7_25", commit+"common_horizon"),
            ]),
            (round_path, [
                (commit+"strong_round_lower_bound", commit+"strong_solves"),
                (commit+"strong_round_lower_bound", rounds+"stopping_round_lower_bound"),
                (commit+"strong_population_round_bound", commit+"strong_round_lower_bound"),
            ]),
        ):
            self.assertEqual(path["chapter"], 7)
            for caller, callee in edges:
                self.assertIn(caller, path["steps"])
                self.assertIn(callee, nodes[caller]["refs"])

        trace = subprocess.check_output(
            ["lake", "env", "lean", "--run", "checks/CommitLowerBoundsTrace.lean"],
            cwd=ROOT, input="[3,[72,6]]\n", text=True)
        boundaries = json.loads(trace)
        self.assertEqual(boundaries, [[0, [1, 2, 4]], [2, [7, 2, 4]], [4, [7, 7, 7]]])
        table = [[str(t), *map(str, masks), str(count)]
                 for t, (count, masks) in enumerate(boundaries)]
        sections = load("sections.json")["7"]
        checklist = sections[3]
        section = next(s for s in sections if s["title"].startswith("7.3.1 ") and "7.3.4" in s["title"])
        for scope in ("§7.1", "§7.2", f"#chapter/7/section/{len(sections)}"):
            self.assertIn(scope, checklist["text"])
        self.assertFalse(any("Chapter 7 remains open" in item["text"] for item in sections))
        rows = checklist["table"]["rows"]
        self.assertEqual([r[1] for r in rows[-2:]], ['Formalized'] * 2)
        self.assertIn(commit+"theorem_7_25", rows[-2][2])
        self.assertTrue(rows[-1][0].startswith("§7.3.1 "))
        self.assertTrue(rows[-2][0].startswith("§7.3.4 "))
        self.assertIn(commit+"strong_population_round_bound", rows[-1][2])
        links = {(md, html) for _, md, html in LINK.findall(section["text"])}
        for path in (message_path, round_path):
            self.assertIn(("#"+path["id"], "#read/"+path["id"]), links)
        for name in (commit+"alternate", commit+"outside_history", commit+"lemma_7_26",
                     temporal+"reaches_serial", temporal+"serial_count", temporal+"lemma_7_27",
                     commit+"common_horizon", commit+"messages_by_decision", commit+"theorem_7_25",
                     commit+"strong_solves", commit+"strong_population_round_bound"):
            self.assertIn((f"../{nodes[name]['path']}#L{nodes[name]['line']}", "#source/"+name), links)
        for claim in ("n+m−2", "2n−2", "f+2 ≤ n", "f = n−2", "n ≥ 2"):
            self.assertIn(claim, section["text"])
        self.assertIn('unrestricted stopping', section["text"])
        self.assertIn("7.20", section["text"])
        self.assertIn("190–192", section["text"])

        self.assertEqual(message_path["table"]["rows"], table)
        self.assertEqual(round_path["table"]["rows"][-1], ["4", "2", "2", "3"])

    def test_three_phase_recovery_proofs_and_reader_trace(self):
        from build import load

        module = "DistributedAlgorithms.ThreePhaseCommit"
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "three-phase-commit")
        self.assertEqual(route["chapter"], 7)
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 7)
        for caller, callee in (
            ("arrival_eq_packet", "run_state"),
            ("poll_preserves", "report_from_survivor"),
            ("reachable_fits", "poll_preserves"),
            ("reachable_fits", "broadcast_preserves"),
            ("ready_commit_provenance", "reachable_fits"),
            ("abort_excludes", "reachable_fits"),
            ("commit_excludes", "reachable_fits"),
            ("uniform_agreement", "decision_persistent"),
            ("first_triple_termination", "completed_triple"),
            ("strong_termination", "completed_triple"),
            ("theorem_7_24", "strong_termination"),
            ("roundMessages", "packet"),
            ("cumulative_accounting", "round_accounting"),
            ("failure_free_total_messages", "clean_triple_messages"),
        ):
            name = f"{module}.{caller}"
            self.assertIn(name, route["steps"])
            self.assertIn(f"{module}.{callee}", nodes[name]["refs"])

        states = ["UUUU", "RUUU", "RURU", "RURU", "RRRU", "RRRU", "RRRU",
                  "RRRU", "RRCR", "RRCC", "RRCC", "RRCC", "RRCC", "RRCC"]
        totals = [0, 3, 4, 4, 6, 7, 7, 8, 11, 14, 15, 18, 21, 21]
        sends = ["1→0 Y, 2→0 Y, 3→0 Y", "0→2 !R", "∅", "2→1 ?R, 3→1 ?U",
                 "1→2 !R", "∅", "3→2 ?U", "2→0 !R, 2→1 !R, 2→3 !R",
                 "2→0 !C, 2→1 !C, 2→3 !C", "2→3 ?C", "3→0 !C, 3→1 !C, 3→2 !C",
                 "3→0 !C, 3→1 !C, 3→2 !C", "∅", "∅"]
        expected = [[str(t), " ".join(s), w, str(k)] for t, (s, w, k) in
                    enumerate(zip(states, sends, totals))]
        sections = load("sections.json")["7"]
        self.assertEqual([s["title"].split()[0] for s in sections[:3]], ["7.3.1", "7.3.2", "7.3.3"])
        links = {(md, html) for _, md, html in LINK.findall(sections[2]["text"])}
        self.assertIn(("#three-phase-commit", "#read/three-phase-commit"), links)
        for name in ("program", "ready_commit_provenance", "abort_excludes", "commit_excludes",
                     "first_triple_termination", "completed_triple", "theorem_7_24",
                     "failure_free_first_messages", "failure_free_total_messages"):
            node = nodes[f"{module}.{name}"]
            self.assertIn((f"../{node['path']}#L{node['line']}", f"#source/{module}.{name}"), links)
        checklist = sections[3]["table"]["rows"]
        self.assertEqual([r[0].split(" · ")[0] for r in checklist[:2]], ["§§7.3.1–7.3.2", "§7.3.3"])
        self.assertEqual(checklist[2][1], 'Unimplemented')
        q = next(q for q in load("questions.json") if q["id"] == route['id'])
        self.assertEqual(q["table"]["rows"], expected)
        self.assertIn("[2,5,0,0]", q["table"]["caption"])
        self.assertIn("68", q["table"]["caption"])

    def test_two_phase_commit_links_the_protocol_to_its_wire_counts_and_views(self):
        from build import load

        module = "DistributedAlgorithms.TwoPhaseCommit"
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "two-phase-commit")
        self.assertEqual(route["chapter"], 7)
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 7)
        for caller, callee in (
            ("theorem_7_21", "uniform_agreement"),
            ("uniform_agreement", "record_agrees"),
            ("record_agrees", "packet_one"),
            ("roundMessages", "packet"),
            ("messages_bound", "roundMessages_bound"),
            ("failure_free_messages", "roundMessages_zero"),
            ("failure_free_messages", "roundMessages_one"),
            ("paired_witness", "hidden_coordinator"),
            ("paired_witness", "blocking_peer"),
        ):
            name = f"{module}.{caller}"
            self.assertEqual(nodes[name]["module"], module)
            self.assertIn(name, route["steps"])
            self.assertIn(f"{module}.{callee}", nodes[name]["refs"])

        sections = load("sections.json")["7"]
        self.assertEqual([s["title"].split()[0] for s in sections[:2]], ["7.3.1", "7.3.2"])
        links = {(md, html) for s in sections for _, md, html in LINK.findall(s["text"])}
        self.assertIn(("#section-7-2", "#chapter/7/section/2"), links)
        self.assertIn(("#two-phase-commit", "#read/two-phase-commit"), links)
        for name in ("peer_one", "theorem_7_21", "roundMessages_silent", "messages_bound",
                     "failure_free_messages", "blocking_peer", "paired_witness"):
            node = nodes[f"{module}.{name}"]
            self.assertIn((f"../{node['path']}#L{node['line']}", f"#source/{module}.{name}"), links)
        question = next(q for q in load("questions.json") if q["id"] == route['id'])
        self.assertEqual(question["table"]["rows"][1], ["1", "–, –, C, –", "2→0, 2→3", "3"])
        self.assertEqual(question["table"]["rows"][-1], ["3", "C, –, C, –", "∅", "5"])

    def test_source_signed_agreement_in_reader(self):
        from build import load

        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "authenticated-agreement")
        evidence = [
            "DistributedAlgorithms.SourceSignedEIG.agreement",
            "DistributedAlgorithms.SourceSignedEIG.singleton_validity",
            "DistributedAlgorithms.SourceSignedEIG.observe_from",
        ]
        status = 'Partial'
        sections = load("sections.json")["6"]
        section = next(s for s in sections if s["title"].startswith("6.2.4 "))
        row = next(r for r in sections[EXERCISES]["table"]["rows"] if r[0] == "6.16")
        self.assertEqual(row[1], status)
        for decl in evidence:
            self.assertIn(decl, nodes)
            self.assertIn(decl, route["steps"])
            self.assertIn("#source/" + decl, section["text"])
            self.assertIn("#source/" + decl, row[3])

    def test_optimized_tree_refinement_in_reader(self):
        from build import load

        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "stopping-eig")
        evidence = [
            "DistributedAlgorithms.OptEIGStop.offered_parent",
            "DistributedAlgorithms.OptEIGStop.decision_matches_sparse",
            "DistributedAlgorithms.OptEIGStop.agreement",
            "DistributedAlgorithms.OptEIGStop.offerRounds_bound",
        ]
        status = 'Theorem'
        sections = load("sections.json")["6"]
        row = next(r for r in sections[EXERCISES]["table"]["rows"] if r[0] == "6.15")
        self.assertEqual(row[1], status)
        section = next(s for s in sections if s["title"].startswith("6.2.3 "))
        for name in evidence:
            self.assertIn(name, nodes)
            self.assertIn(name, route["steps"])
            self.assertIn("#source/" + name, row[3])
            self.assertIn("#source/" + name, section["text"])

    def test_stopping_tree_labels_in_reader(self):
        from build import load

        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "stopping-eig")
        expected = {
            "6.11": [
                "DistributedAlgorithms.StoppingTree.lookup_root",
                "DistributedAlgorithms.StoppingTree.lemma_6_11_child_some",
                "DistributedAlgorithms.StoppingTree.lemma_6_11_null_parent_or_missed",
            ],
            "6.12": [
                "DistributedAlgorithms.StoppingTree.lemma_6_12_prefix",
            ],
        }
        rows = load("sections.json")["6"][EXERCISES]["table"]["rows"]
        for number, names in expected.items():
            row = next(entry for entry in rows if entry[0] == number)
            expected_status = {"6.11": "Partial", "6.12": "Theorem"}
            self.assertEqual(row[1], expected_status[number])
            for name in names:
                self.assertIn(name, nodes)
                self.assertIn(name, route["steps"])
                self.assertIn("#source/" + name, row[3])

    def test_optfloodset_main_text_lemmas(self):
        from build import load

        nodes = declarations()
        names = [
            "DistributedAlgorithms.OptFloodSet.lemma_6_5_full_delivery",
            "DistributedAlgorithms.OptFloodSet.lemma_6_6_sparse_propagation",
            "DistributedAlgorithms.OptFloodSet.lemma_6_7_learned_subset_full",
        ]
        route = next(q for q in load("questions.json") if q["id"] == "sparse-stopping")
        for name in names:
            self.assertIn(name, nodes)
            self.assertIn(name, route["steps"])
        status = 'Theorem'
        entries = load("sections.json")["6"][EXERCISES]["table"]["rows"]
        row = next(entry for entry in entries if entry[0] == "6.8")
        self.assertEqual(row[1], status)
        for name in names:
            self.assertIn("#source/" + name, row[3])

    def test_floodset_agreement_persists_from_any_boundary(self):
        from build import load

        prefix = "DistributedAlgorithms.StoppingConsensus."
        nodes = declarations()
        interval = prefix + "equalLiveSets_of_le"
        self.assertIn(prefix + "equal_stable", nodes[interval]["refs"])
        exercise = prefix + "exercise_6_3"
        self.assertIn(interval, nodes[exercise]["refs"])
        self.assertIn(interval, nodes[prefix + "sets_at_deadline"]["refs"])
        route = next(q for q in load("questions.json") if q["id"] == "stopping-consensus")
        self.assertIn(interval, route["steps"])
        status = 'Theorem'
        rows = load("sections.json")["6"][EXERCISES]["table"]["rows"]
        entry = next(row for row in rows if row[0] == "6.3")
        self.assertEqual(entry[1], status)
        self.assertIn("#source/" + exercise, entry[3])
        self.assertIn("#source/" + interval, entry[3])

    def test_simultaneous_stopping_replays_first_events_at_the_cutoff(self):
        from build import load

        prefix = "DistributedAlgorithms.SimultaneousStopping."
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "simultaneous-stopping")
        for caller, callee in (("exercise_6_2", "exercise_6_2_of_stopping"),
                               ("exercise_6_2", "survivorSimultaneous_of_honest"),
                               ("all_event_agreement", "firstEvent_same_value"),
                               ("firstEvent_agreement", "firstEvent_agreement_of_le"),
                               ("firstEvent_agreement_of_le", "firstEvent_extend_iff")):
            self.assertIn(prefix + caller, route["steps"])
            self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        self.assertIn("DistributedAlgorithms.GraphStopping.exercise_6_1",
                      nodes[prefix + "exercise_6_2"]["refs"])
        self.assertEqual(route["table"]["rows"][7], ["3", "2", "1", "9", "–", "5", "9"])

    def test_graph_stopping_uses_typed_decisions_on_the_original_graph(self):
        from build import load

        prefix = "DistributedAlgorithms.GraphStopping."
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "graph-stopping")
        for caller, callee in (("exercise_6_1", "event_validity"),
                               ("recorded_validity", "event_validity"),
                               ("event_validity", "event_extend")):
            self.assertIn(prefix + caller, route["steps"])
            self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        self.assertEqual(route["table"]["rows"][7], ["2", "1", "0", "13", "–", "13", "19, –, 11"])

    def test_stopping_prefix_preserves_decisions_through_the_cutoff(self):
        from build import load

        prefix = "DistributedAlgorithms.StoppingPrefix."
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "stopping-prefix")
        for caller, callee in (("recorded_validity", "event_validity"),
                               ("event_validity", "event_extend"),
                               ("exercise_6_1", "event_validity")):
            self.assertIn(prefix + caller, route["steps"])
            self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        self.assertIn("DistributedAlgorithms.StoppingReplay.survivor_validity",
                      nodes[prefix + "event_validity"]["refs"])
        self.assertEqual(route["table"]["rows"][2],
                         ["2", "0", "1", "6", "14", "–", "–", "0"])

    def test_stopping_replay_transfers_the_round_bound(self):
        from build import load

        prefix = "DistributedAlgorithms.StoppingReplay."
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "stopping-replay")
        bound = nodes[prefix + "byzantine_round_lower_bound"]
        self.assertIn("DistributedAlgorithms.StoppingRounds.stopping_round_lower_bound", bound["refs"])
        for name in ("stopping_solves", "replay_latch_none_iff"):
            self.assertIn(prefix + name, bound["refs"])
        for name in ("survivor_agreement", "survivor_validity", "replay_seen"):
            self.assertIn(prefix + name, route["steps"])
        rows = route["table"]["rows"]
        self.assertEqual(len(rows), 6)
        self.assertEqual(rows[3][4:], ["15", "14", "–", "1"])

    def test_byzantine_decision_quorums_and_deadline(self):
        from build import load

        ident = "byzantine-early-decision"
        route = next(q for q in load("questions.json") if q["id"] == ident)
        prefix = "DistributedAlgorithms.ByzantineEarly."
        nodes = declarations()
        for caller, target in (("Phase.strong_flags", "Phase.flagCount_bounds"),
                               ("Phase.event_aligns", "Phase.strong_flags"),
                               ("early_decision", "first_good_king"),
                               ("early_decision", "Phase.honest_king_aligns"),
                               ("early_decision", "agreement")):
            self.assertIn(prefix + caller, route["steps"])
            self.assertIn(prefix + target, nodes[prefix + caller]["refs"])
        self.assertEqual(route["table"]["rows"], [
            ["3", "3 / 0", "2 / —", "2 / —"],
            ["6", "3 / 0", "3 / 0", "4 / 0"],
        ])

    def test_early_decision_bounds_and_local_observations(self):
        from build import load

        name = "early-stopping"
        route = next(q for q in load("questions.json") if q["id"] == name)
        nodes = declarations()
        prefix = "DistributedAlgorithms.EarlyStopping."
        for caller, target in (
                ("early_stopping_consensus", "agreement"),
                ("early_stopping_consensus", "termination"),
                ("agreement", "event_agreement"),
                ("event_agreement", "membership_across_times")):
            self.assertIn(prefix + target, nodes[prefix + caller]["refs"])
        self.assertIn(prefix + "localCandidate", route["steps"])
        self.assertIn(prefix + "early_stopping_consensus", route["steps"])
        self.assertEqual(route["table"]["rows"], [
            ["1", "0 / —", "0 / —", "0 / —"],
            ["2", "0 / 0", "1 / —", "1 / —"],
            ["3", "1 / 0", "1 / 0", "1 / 0"],
        ])

    def test_compact_frames_recover_packets_and_save_overhead(self):
        from build import load

        module = "DistributedAlgorithms.CompactTraffic."
        route = next(q for q in load("questions.json") if q["id"] == "compact-framing")
        rows = [["0", "0", "0", "0", "0"], ["1", "148", "126", "0", "0"],
                ["2", "198", "168", "79", "75"], ["3", "346", "294", "79", "75"],
                ["4", "396", "336", "158", "150"]]
        self.assertEqual(route["table"]["rows"], rows)
        nodes = declarations()
        for caller, target in (
            ("decode_goodPort", module + "decode_encode"),
            ("decode_goodPort_eq_baseline", "DistributedAlgorithms.EncodedTraffic.decode_goodPort"),
            ("baseline_bits_eq", module + "bits_eq"),
            ("bits_complete_windows_le", "DistributedAlgorithms.WindowTraffic.entries_complete_windows_le"),
        ):
            self.assertIn(module + caller, route["steps"])
            self.assertIn(target, nodes[module + caller]["refs"])

    def test_encoded_frames_and_window_bounds(self):
        from build import load

        module = "DistributedAlgorithms.EncodedTraffic."
        route = next(q for q in load("questions.json") if q["id"] == "encoded-traffic")
        rows = [["0", "0", "0"], ["1", "148", "0"], ["2", "198", "79"],
                ["3", "346", "79"], ["4", "396", "158"]]
        self.assertEqual(route["table"]["rows"], rows)
        nodes = declarations()
        for caller, target in (
            ("decode_goodPort", module + "goodPort_fits"),
            ("decode_goodPort", module + "decode_encode"),
            ("bits_complete_windows_le", module + "bits_eq"),
            ("bits_complete_windows_le", "DistributedAlgorithms.WindowTraffic.entries_complete_windows_le"),
            ("compiledEIG_bits_le", module + "bits_complete_windows_le"),
        ):
            self.assertIn(module + caller, route["steps"])
            self.assertIn(target, nodes[module + caller]["refs"])

    def test_window_traffic_counts_reach_the_compiled_eig_deadline(self):
        from build import load

        module = "DistributedAlgorithms.WindowTraffic"
        nodes = declarations()
        route = next(q for q in load("questions.json") if q["id"] == "window-traffic")
        rows = [["0","0","0"],["1","6","4"],["2","8","6"],["3","14","10"],
                ["4","16","12"],["5","22","16"],["6","24","18"]]
        self.assertEqual(route["table"]["rows"], rows)
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 6)
        for caller, target in (
            ("entries_window_prefix", module + ".roundEntries_eq_window"),
            ("entries_complete_windows_le", module + ".entries_window_prefix"),
            ("entries_complete_windows_le", "DistributedAlgorithms.MultiplexedTransmission.messages_bound"),
            ("compiledEIG_entries_le", module + ".entries_complete_windows_le"),
            ("compiledEIG_traffic_and_decision", "DistributedAlgorithms.NetworkConsensus.compiledEIG_at_deadline"),
        ):
            name = module + "." + caller
            self.assertIn(name, route["steps"])
            self.assertIn(target, nodes[name]["refs"])

    def test_chapter_six_exercise_index_and_crash_trace(self):
        from build import load
        sections = load('sections.json')['6']
        expected = [f'6.{n}' for n in range(1, 47)]
        index, trace = sections[EXERCISES], sections[TRACE]
        rows = index['table']['rows']
        self.assertEqual([row[0] for row in rows if "†" not in row[0]], expected)
        self.assertEqual([row[0] for row in rows if "†" in row[0]], ["6.5 †", "6.13 †"])
        self.assertTrue(all(len(row) == len(index['table']['headers']) for row in rows))
        for n in (4, 10):
            self.assertIn('../checks/StoppingExerciseTrace.lean', next(row[-1] for row in rows if row[0] == f'6.{n}'))
        self.assertEqual([row[0] for row in trace['table']['rows']], ['0', '1', '2', '3'])
        self.assertEqual(trace['table']['rows'][2][-2:], ['[0,1]', '[0]'])
        self.assertEqual(trace['table']['rows'][3][-2:], ['[0,1]', '[0,1]'])

    def test_chapter_six_exercise_scope_and_evidence(self):
        from build import load

        numbers = [f"6.{n}" for n in range(1, 47)]
        for predecessor in ("6.5", "6.13"):
            numbers.insert(numbers.index(predecessor) + 1, predecessor + " †")
        def labels(groups):
            return {f"6.{n}": label for label, group in groups for n in group}

        scopes = labels([
            ("Main-text result", (3, 8, 11, 12, 15, 16)),
            ("Covered here", (1, 2, 4, 10, 25, 30, 35, 36, 39, 40, 41)),
            ("Research question", (17, 32, 46)),
        ])
        statuses = labels([
            ("Theorem", (1, 2, 3, 8, 12, 15, 25, 30, 35, 39, 40, 41)),
            ("Checked trace", (4, 10)),
            ("Partial", (11, 14, 16, 33, 36, 37, 43)),
            ("Research · open", (17, 32, 46)),
        ])
        rows = load("sections.json")["6"][EXERCISES]["table"]["rows"]
        self.assertEqual([row[0] for row in rows], numbers)
        for number, status, claim, evidence in rows:
            with self.subTest(exercise=number):
                self.assertEqual(status, statuses.get(number, "Open"))
                label, separator, description = claim.partition(" · ")
                self.assertEqual(label, scopes.get(number, "Further exercise"))
                self.assertTrue(separator)
                self.assertTrue(description.strip())
                if number not in statuses:
                    self.assertEqual(evidence, "—")
        claims = {row[0]: row[2] for row in rows}
        for number, algorithm, page in (("6.5 †", "FloodSet", "154"), ("6.13 †", "EIGStop", "155")):
            for term in (algorithm, page, "maximum", "f rounds"):
                self.assertIn(term, claims[number])
        # These qualifications matter even if the evidence label stays the same.
        for number, terms in [
            ("6.11", ("raw empty slot", "processed")),
            ("6.14", ("alternate send-label", "deferred")),
            ("6.15", ("OptFloodSet", "ordinary tree", "deferred")),
            ("6.16", ("three additional path", "deferred")),
            ("6.36", ("length cap", "relays", "deferred")),
        ]:
            for term in terms:
                self.assertIn(term, claims[number])

    def test_chapter_six_section_map(self):
        from build import load

        # Each reading stop has its own evidence, even where two algorithms
        # share a textbook subsection. A valid link to the wrong result fails.
        stops = [
            ("6.1", 1, "GraphStopping.exercise_6_1 SimultaneousStopping.exercise_6_2"),
            ("6.2.1", 2, "StoppingConsensus.exercise_6_3 StoppingConsensus.stopping_consensus"),
            ("6.2.2", 3, "OptFloodSet.lemma_6_5_full_delivery OptFloodSet.lemma_6_6_sparse_propagation OptFloodSet.lemma_6_7_learned_subset_full"),
            ("6.2.3", 4, "StoppingTree.lemma_6_11_child_none_iff StoppingTree.lemma_6_12_prefix StoppingTree.lemma_6_13_learned_values_agree"),
            ("6.2.3", "stopping-eig", "OptEIGStop.decision_matches_sparse OptEIGStop.offerRounds_bound"),
            ("6.2.4", 5, "SourceSignedEIG.agreement SourceSignedEIG.singleton_validity SourceSignedEIG.observe_from"),
            ("6.3.1", 6, "TwoRoundViews.no_decision_rules"),
            ("6.3.2", 7, "ByzantineTree.agreement_via_honest_cover ByzantineTree.parsePacket ByzantineTree.whole_agreement"),
            ("6.3.3", 9, "QuorumReduction.eig_agreement QuorumReduction.timed_eig"),
            ("6.3.3", 8, "TurpinCoan.eig_agreement TurpinCoan.timed_eig"),
            ("6.3.4", 10, "ConsistentBroadcast.consistent_broadcast ConsistentBroadcast.arbitrarily_late"),
            ("6.3.4", 11, "PolyByz.agreement PolyByz.decisionAt PolyByzBundles.envelope_cubic PolyByz.no_uniform_cubic"),
            ("6.4", 12, "ByzantinePopulation.no_two_process_protocol_one ByzantinePopulation.population_necessity"),
            ("6.5", 13, "ByzantineConnectivity.necessary_conditions VertexConnectivity.exists_config"),
            ("6.5", 18, "MultiplexedTransmission.reliable_transmission NetworkConsensus.exists_protocol_iff"),
            ("6.5", "compact-framing", "WindowTraffic.compiledEIG_traffic_and_decision EncodedTraffic.compiledEIG_bits_le CompactTraffic.baseline_bits_eq"),
            ("6.6", 22, "WeakByzantine.two_solves WeakPopulation.weak_population_iff WeakGraph.weak_graph_iff"),
            ("6.7", 23, "StoppingRounds.stopping_round_lower_bound StoppingReplay.byzantine_round_lower_bound"),
            ("6.8", 24, ""),
            ("6.9", 25, ""),
            ("6.9", "byzantine-early-decision", "EarlyStopping.early_stopping_consensus ByzantineEarly.early_decision"),
        ]
        nodes = declarations()
        routes = {q["id"] for q in load("questions.json") if q["chapter"] == 6}
        sections = load("sections.json")["6"]
        self.assertIn(("#section-6-27", "#chapter/6/section/27"),
                      [(md, html) for _, md, html in LINK.findall(sections[0]["text"])])
        rows = sections[SECTION_MAP]["table"]["rows"]
        self.assertEqual(len(rows), len(stops))
        for (section, destination, required), row in zip(stops, rows):
            with self.subTest(stop=row[0]):
                [(title, md, route)] = LINK.findall(row[0])
                self.assertTrue(title.startswith("§" + section + " "))
                if isinstance(destination, int):
                    self.assertEqual((md, route), (f"#section-6-{destination}", f"#chapter/6/section/{destination}"))
                    self.assertTrue(sections[destination - 1]["title"].startswith(section + " "))
                else:
                    self.assertIn(destination, routes)
                    self.assertEqual((md, route), ("#" + destination, "#read/" + destination))
                links = LINK.findall(" ".join(row[1:]))
                self.assertTrue(any(md.startswith("https://") and html == md for _, md, html in links))
                if destination == 25:
                    self.assertIn(("#section-6-26", "#chapter/6/section/26"),
                                  [(md, html) for _, md, html in links])
                    self.assertTrue(any(md.endswith("/errata-second-printing.ps.gz") for _, md, _ in links))
                targets = set()
                for label, md, html in links:
                    if html.startswith("#source/"):
                        name = html.removeprefix("#source/")
                        node = nodes[name]
                        self.assertEqual(label, name.rsplit(".", 1)[-1])
                        self.assertEqual(md, f"../{node['path']}#L{node['line']}")
                        targets.add(name.removeprefix("DistributedAlgorithms."))
                self.assertLessEqual(set(required.split()), targets)

    def test_stopping_round_bound_connects_crashes_to_endpoint_decisions(self):
        from build import load
        nodes = declarations()
        module = "DistributedAlgorithms.StoppingRounds"
        route = next(q for q in load("questions.json") if q["id"] == "stopping-round-lower-bound")
        steps = set(route["steps"])
        self.assertEqual(load("atlas-modules.json")[module]["chapter"], 6)
        edges = {
            "full_empty_chain": ["mask_link"],
            "clean_silence_chain": ["clean_full_link", "full_empty_chain"],
            "lift_link": ["clean_silence_chain", "silence_link"],
            "lift_chain": ["lift_link"],
            "round_chain": ["initial_chain", "lift_chain"],
            "shared_observer": ["survivor_away"],
            "common_of_deadline": ["survivor_away", "latch_witness"],
            "transfer_chain": ["shared_observer"],
            "endpoint_bit": ["latch_witness"],
            "stopping_round_lower_bound": ["round_chain", "common_of_deadline", "transfer_chain", "endpoint_bit"],
            "two_solves": ["two_agreement", "two_unanimity"],
        }
        for caller, callees in edges.items():
            name = f"{module}.{caller}"
            self.assertIn(name, steps)
            for callee in callees:
                target = f"{module}.{callee}"
                self.assertIn(target, steps)
                self.assertIn(target, nodes[name]["refs"])
        for control in ("latch_none_iff", "one_solves"):
            self.assertIn(f"{module}.{control}", steps)

    def test_weak_graph_cut_connects_projected_events_to_solvability(self):
        from build import load
        nodes = declarations()
        prefix = "DistributedAlgorithms."
        graph = prefix + "WeakGraph."
        route = next(q for q in load("questions.json") if q["id"] == "weak-graph-connectivity")
        edges = {
            "projected_state": [graph+"projected_sources"],
            "weak_partition_obstruction": [graph+"propagate_event", graph+"uniform_state_of_ball", graph+"projected_agreement"],
            "weak_cut_obstruction": [graph+"weak_partition_obstruction", prefix+"ByzantineConnectivity.cut_partition"],
            "weak_connectivity_necessity": [graph+"weak_cut_obstruction", prefix+"WeakPopulation.weak_population_necessity"],
            "weak_graph_iff": [graph+"weak_connectivity_necessity", prefix+"WeakByzantine.graphEIG_weak_solves"],
        }
        for caller, refs in edges.items():
            self.assertIn(graph+caller, route["steps"])
            self.assertEqual(load("atlas-modules.json")[nodes[graph+caller]["module"]]["chapter"], 6)
            for ref in refs:
                self.assertIn(ref, nodes[graph+caller]["refs"])

    def test_weak_population_reduction_connects_actual_block_observations(self):
        from build import load
        nodes = declarations()
        prefix = "DistributedAlgorithms."
        weak = prefix + "WeakPopulation."
        block = prefix + "ByzantinePopulation."
        three = prefix + "WeakThree."
        eig = prefix + "WeakByzantine."
        route = next(q for q in load("questions.json") if q["id"] == "weak-population-bound")
        edges = {
            "compile_weak_correct": [block + "block_observe"],
            "compile_weak_solves": [weak + "compile_weak_correct", block + "lift_faultCount"],
            "no_weak_population_protocol": [weak + "compile_weak_solves", three + "no_three_process_weak_protocol"],
            "weak_population_necessity": [weak + "no_weak_population_protocol"],
            "weak_population_iff": [weak + "weak_population_necessity", eig + "eig_weak_solves"],
        }
        for caller, dependencies in edges.items():
            self.assertIn(weak + caller, route["steps"])
            self.assertEqual(load("atlas-modules.json")[nodes[weak + caller]["module"]]["chapter"], 6)
            for dependency in dependencies:
                self.assertIn(dependency, nodes[weak + caller]["refs"])

    def test_weak_three_proof_connects_locality_and_adjacent_runs(self):
        from build import load
        nodes = declarations()
        prefix = "DistributedAlgorithms.WeakThree."
        route = next(q for q in load("questions.json") if q["id"] == "weak-three-process-bound")
        steps = set(route["steps"])
        edges = {
            "no_three_process_weak_protocol": ["uniform_decision", "uniform_state_of_ball",
                                             "sized_geometry", "propagate_event", "pair_observations"],
            "propagate_event": ["adjacent_agreement", "pair_observations", "pair_faultCount"],
            "adjacent_agreement": ["pair_observations"],
            "pair_observations": ["pair_states"],
            "uniform_state_of_ball": ["state_locality"],
        }
        modules = load("atlas-modules.json")
        for caller, callees in edges.items():
            node = nodes[prefix + caller]
            self.assertIn(prefix + caller, steps)
            self.assertEqual(modules[node["module"]]["chapter"], 6)
            for callee in callees:
                self.assertIn(prefix + callee, node["refs"])
                self.assertIn(prefix + callee, steps)
        self.assertIn(prefix + "ring_state_periodic", steps)

    def test_weak_validity_route_traces_decisions_and_traffic(self):
        from build import load
        nodes = declarations()
        prefix = "DistributedAlgorithms.WeakByzantine."
        question = next(q for q in load("questions.json") if q["id"] == "weak-validity-boundary")
        edges = {
            "two_state_succ": ["two_state_one", "two_state_persist"],
            "two_observe_succ": ["two_state_succ"],
            "two_solves": ["two_correct"],
            "not_strong": ["oneBad_decisions"],
            "two_cumulative_honest_sends": ["two_honest_sends_first", "two_honest_sends_later"],
        }
        for caller, callees in edges.items():
            self.assertIn(prefix + caller, question["steps"])
            for callee in callees:
                self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        for theorem, strong in [("eig_weak_solves", "eig_solves"),
                                ("graphEIG_weak_solves", "graphEIG_solvesOn")]:
            self.assertIn("DistributedAlgorithms.NetworkConsensus." + strong,
                          nodes[prefix + theorem]["refs"])
        self.assertEqual(load("atlas-modules.json")[nodes[prefix + "two_solves"]["module"]]["chapter"], 6)

    def test_concrete_consensus_connects_execution_and_graph_characterization(self):
        from build import load
        nodes = declarations()
        prefix = "DistributedAlgorithms.NetworkConsensus."
        edges = {
            "state_eq_wholeHistory": ["eigNext", "wholeWire"],
            "state_prefix_stable": ["eigNext_prefix"],
            "resolve_eq_deadline": ["state_prefix_stable", "resolve_prefix_congr"],
            "observe_eq_wholeObserve": ["resolve_eq_deadline", "state_eq_wholeHistory"],
            "eig_solves": ["observed_value", "faultCount_eq_wholeBudget"],
            "compiledEIG_solvesOn": ["eig_solves"],
            "graphEIG_solvesOn": ["compiledEIG_solvesOn"],
            "exists_protocol_iff": ["graphEIG_solvesOn"],
        }
        for caller, callees in edges.items():
            for callee in callees:
                self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        for caller, external in [
            ("compiledEIG_solvesOn", "NetworkSimulation.solvesOn"),
            ("compiledEIG_deadline", "NetworkSimulation.deadline_dilation"),
            ("graphConfig", "VertexConnectivity.certificate"),
            ("eig_solves", "ByzantineTree.whole_agreement"),
            ("eig_solves", "ByzantineTree.whole_unanimity"),
            ("exists_protocol_iff", "ByzantineConnectivity.necessary_conditions"),
        ]:
            self.assertIn("DistributedAlgorithms." + external, nodes[prefix + caller]["refs"])
        self.assertEqual(load("atlas-modules.json")[nodes[prefix + "exists_protocol_iff"]["module"]]["chapter"], 6)
        question = next(q for q in load("questions.json") if q["id"] == "network-consensus")
        for name in ["state_eq_wholeHistory", "eig_solves", "compiledEIG_deadline", "exists_protocol_iff"]:
            self.assertIn(prefix + name, question["steps"])

    def test_network_compiler_uses_actual_ports_and_decoded_windows(self):
        from build import load
        nodes = declarations()
        prefix = "DistributedAlgorithms.NetworkSimulation."
        edges = {
            "window_correspondence": ["boundary_cache", "physicalState_succ", "physicalPorts_eq_window"],
            "postHop_eq_window": ["cache_within_window", "physicalPorts_eq_window"],
            "preReset_eq_window": ["postHop_eq_window"],
            "remote_delivery": ["preReset_eq_window"],
            "boundary_inbox": ["remote_delivery"],
            "base_simulation": ["boundary_base_step", "boundary_inbox"],
            "cache_within_window": ["window_correspondence"],
            "observation_boundary": ["base_simulation"],
            "observation_correspondence": ["observation_boundary", "observation_between"],
            "correct_transfer": ["observation_boundary", "observation_correspondence"],
            "solvesOn": ["correct_transfer"],
            "deadline_dilation": ["observation_boundary"],
            "deadline_dilation_all": ["deadline_dilation"],
        }
        for caller, callees in edges.items():
            for callee in callees:
                self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        self.assertIn("DistributedAlgorithms.MultiplexedTransmission.run_project", nodes[prefix + "cache_channel"]["refs"])
        self.assertIn("DistributedAlgorithms.MultiplexedTransmission.reliable_transmission", nodes[prefix + "remote_delivery"]["refs"])
        self.assertEqual(load("atlas-modules.json")[nodes[prefix + "solvesOn"]["module"]]["chapter"], 6)
        question = next(q for q in load("questions.json") if q["id"] == "network-simulation")
        for name in ["base_simulation", "solvesOn", "deadline_dilation_all"]:
            self.assertIn(prefix + name, question["steps"])

    def test_menger_bridge_uses_proved_graph_correspondence(self):
        from build import load
        nodes = declarations()
        prefix = "DistributedAlgorithms.VertexConnectivity."
        edges = {
            "exists_config": ["robustConnectivity_iff_isVertexConnected", "configOfWalks_valid", "configOfWalks_disjoint", "configOfWalks_injective"],
            "certificate": ["exists_config"],
            "transmission_guarantees": ["Certificate.transmission_guarantees"],
            "robustConnectivity_iff_isVertexConnected": ["reachable_iff_induce", "cutSize_eq_card"],
        }
        for caller, callees in edges.items():
            for callee in callees:
                self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        self.assertIn("Cslib.Algorithms.Lean.MaxFlow.isVertexConnected_iff_forall_exists_injective_internallyDisjoint", nodes[prefix + "exists_config"]["source"])
        self.assertIn("DistributedAlgorithms.PathTransmission.transmission_guarantees", nodes[prefix + "Certificate.transmission_guarantees"]["refs"])
        self.assertEqual(load("atlas-modules.json")[nodes[prefix + "exists_config"]["module"]]["chapter"], 6)

    def test_multiplexing_projects_actual_local_ports(self):
        nodes = declarations()
        prefix = "DistributedAlgorithms.MultiplexedTransmission."
        edges = {"run_project": ["step_project"], "step_project": ["port_project"],
                 "port_project": ["honestPort_project"],
                 "honestPort_project": ["localSend_project", "channelReports_eq_honestPort"],
                 "reliable_transmission": ["run_project"],
                 "messages_eq_channels": ["roundMessages_eq_channels", "run_project"],
                 "messages_bound": ["messages_eq_channels"]}
        for caller, callees in edges.items():
            for callee in callees:
                self.assertIn(prefix + callee, nodes[prefix + caller]["refs"])
        self.assertIn("DistributedAlgorithms.PathTransmission.reliable_transmission", nodes[prefix + "reliable_transmission"]["refs"])
        self.assertIn("DistributedAlgorithms.PathTransmission.messages_bound", nodes[prefix + "messages_bound"]["refs"])

    def test_intro_proofs_extract_actual_cross_chapter_dependencies(self):
        from build import load
        nodes = declarations()
        modules = load("atlas-modules.json")
        intro = "DistributedAlgorithms.Intro.identified_safety_and_progress"
        anonymous = "DistributedAlgorithms.Intro.anonymous_no_unique"
        lcr = "DistributedAlgorithms.LCR.elects_maximum"
        symmetry = "DistributedAlgorithms.Anonymous.no_unique_leader"
        self.assertIn(lcr, nodes[intro]["refs"])
        self.assertIn(symmetry, nodes[anonymous]["refs"])
        self.assertIn("LCR.elects_maximum", nodes[intro]["source"])
        self.assertIn("Anonymous.no_unique_leader", nodes[anonymous]["source"])
        self.assertEqual(modules[nodes[intro]["module"]]["chapter"], 1)
        self.assertEqual(modules[nodes[lcr]["module"]]["chapter"], 3)
        self.assertEqual(modules[nodes[symmetry]["module"]]["chapter"], 3)

    def test_bfs_uses_shared_synchronous_execution(self):
        from build import load
        nodes = declarations()
        modules = load("atlas-modules.json")
        bfs = "DistributedAlgorithms.BFS.marked_iff_walk"
        edge = "DistributedAlgorithms.BFS.marked_edge_next"
        run = "DistributedAlgorithms.Synchronous.run"
        self.assertEqual(modules[nodes[bfs]["module"]]["chapter"], 4)
        self.assertIn(edge, nodes[bfs]["refs"])
        self.assertEqual(modules[nodes[run]["module"]]["chapter"], 2)
        self.assertIn(run, nodes[edge]["refs"])

    def test_registration_uses_bfs_parent_edge(self):
        from build import load
        nodes = declarations()
        modules = load("atlas-modules.json")
        reg = "DistributedAlgorithms.TreeBroadcast.registration_iff_parent"
        parent = "DistributedAlgorithms.BFS.parent_edge"
        self.assertIn(parent, nodes[reg]["refs"])
        self.assertEqual(modules[nodes[reg]["module"]]["chapter"], 4)

    def test_coordination_uses_chapter_two_omission_run(self):
        from build import load
        nodes = declarations()
        modules = load("atlas-modules.json")
        theorem = "DistributedAlgorithms.Coordination.adjacent_cut_sender"
        run = "DistributedAlgorithms.Omission.run"
        self.assertIn(run, nodes[theorem]["refs"])
        self.assertEqual(modules[nodes[theorem]["module"]]["chapter"], 5)
        self.assertEqual(modules[nodes[run]["module"]]["chapter"], 2)

    def test_network_coordination_shares_omission_and_coordination(self):
        from build import load
        nodes = declarations()
        modules = load("atlas-modules.json")
        theorem = "DistributedAlgorithms.NetworkCoordination.no_agreement_of_distinct"
        local = "DistributedAlgorithms.NetworkCoordination.local_history"
        first = "DistributedAlgorithms.NetworkCoordination.first_edit"
        prefix = "DistributedAlgorithms.Coordination.mask_prefix"
        blocked = "DistributedAlgorithms.Coordination.blocked_locality"
        run = "DistributedAlgorithms.Omission.run"
        self.assertIn(first, nodes[theorem]["refs"])
        self.assertIn(blocked, nodes[theorem]["refs"])
        self.assertIn(local, nodes[first]["refs"])
        self.assertIn(prefix, nodes[local]["refs"])
        self.assertIn(run, nodes[local]["refs"])
        self.assertEqual(modules[nodes[theorem]["module"]]["chapter"], 5)
        self.assertEqual(modules[nodes[run]["module"]]["chapter"], 2)

    def test_concordance_cover_and_view_dependencies(self):
        nodes = declarations()
        prefix = "DistributedAlgorithms.ByzantineTree."
        self.assertIn(prefix + "covered_iff_paths", nodes[prefix + "honest_ended_cover"]["refs"])
        self.assertIn(prefix + "honest_prefix_cover", nodes[prefix + "honest_ended_cover"]["refs"])
        self.assertIn(prefix + "subtree_cover_common", nodes[prefix + "agreement_via_honest_cover"]["refs"])
        self.assertIn(prefix + "honest_ended_cover", nodes[prefix + "agreement_via_honest_cover"]["refs"])
        self.assertIn(prefix + "whole_decision_alignment", nodes[prefix + "whole_agreement"]["refs"])
        self.assertIn(prefix + "agreement_via_honest_cover", nodes[prefix + "whole_agreement"]["refs"])
        self.assertIn(prefix + "whole_history_eq", nodes[prefix + "whole_decision_alignment"]["refs"])
        self.assertIn(prefix + "wholeHistory", nodes[prefix + "wholeDecision"]["refs"])
        view = "DistributedAlgorithms.TwoRoundViews."
        self.assertIn(view + "indistinguishable_a", nodes[view + "no_decision_rules"]["refs"])
        self.assertIn(view + "indistinguishable_c", nodes[view + "no_decision_rules"]["refs"])

    def test_polybyz_metrics_and_projections_are_in_the_shared_atlas(self):
        from build import load
        nodes = declarations()
        modules = load("atlas-modules.json")
        poly = "DistributedAlgorithms.PolyByz."
        bundles = "DistributedAlgorithms.PolyByzBundles."
        expected_modules = {
            poly + "traffic_cubic_if_bearing": "PolyByzAccounting",
            poly + "no_uniform_cubic": "PolyByzRepetition",
            bundles + "envelope_cubic": "PolyByzBundles",
            poly + "fastTraffic_eq_traffic": "PolyByzEvaluation",
        }
        for name, module in expected_modules.items():
            self.assertEqual(nodes[name]["module"], "DistributedAlgorithms." + module)
            self.assertEqual(modules[nodes[name]["module"]]["chapter"], 6)
        self.assertIn(bundles + "envelope_bound", nodes[bundles + "envelope_cubic"]["refs"])
        self.assertIn(poly + "repeated_traffic", nodes[poly + "no_uniform_cubic"]["refs"])
        self.assertIn("trafficBearing w f t ≤ n", nodes[poly + "traffic_cubic_if_bearing"]["source"])
        self.assertNotIn("trafficBearing", nodes[bundles + "envelope_cubic"]["source"])
        self.assertIn("gotInit", nodes[bundles + "init_projection"]["source"])
        self.assertIn("echoPort", nodes[bundles + "echo_projection"]["source"])
        route = next(q for q in load("questions.json") if q["id"] == "polybyz")
        for name in expected_modules:
            self.assertIn(name, route["steps"])

    def test_population_lower_bound_uses_compilation_and_actual_runs(self):
        from build import load
        nodes = declarations()
        lower = "DistributedAlgorithms.ByzantineLower."
        pop = "DistributedAlgorithms.ByzantinePopulation."
        for target, required in [
            (lower + "pair_state", lower + "local_neighbor_simulation"),
            (lower + "no_three_process_protocol", lower + "pair_observe"),
            (pop + "block_state", pop + "block_inbox"),
            (pop + "compile_solves", pop + "lift_faultCount"),
            (pop + "compile_solves", pop + "compile_correct"),
            (pop + "no_population_protocol_of_three_le", pop + "compile_solves"),
            (pop + "no_population_protocol_of_three_le", lower + "no_three_process_protocol"),
            (pop + "population_necessity", pop + "no_population_protocol"),
        ]:
            self.assertIn(required, nodes[target]["refs"])
        self.assertIn("2 ≤ n", nodes[pop + "population_necessity"]["source"])
        route = next(q for q in load("questions.json") if q["id"] == "byzantine-population")
        self.assertIn(pop + "block_state", route["steps"])
        self.assertIn(pop + "no_two_process_protocol", route["steps"])
        self.assertEqual(len(route["table"]["rows"]), 3)

    def test_connectivity_uses_actual_projections_and_chapter_two_walks(self):
        from build import load
        nodes = declarations()
        key = "DistributedAlgorithms.ByzantineConnectivity."
        for target, required in [
            ("projection_state", key + "local_simulation"),
            ("partition_obstruction", key + "projection_observe"),
            ("cut_obstruction", key + "partition_obstruction"),
            ("cut_obstruction", key + "cut_partition"),
            ("connectivity_necessity", key + "cut_obstruction"),
            ("necessary_conditions", key + "connectivity_necessity"),
            ("population_necessity_on", "DistributedAlgorithms.ByzantinePopulation.population_necessity"),
            ("Reachable", "DistributedAlgorithms.Synchronous.Walk"),
        ]:
            self.assertIn(required, nodes[key + target]["refs"])
        self.assertIn("2 ≤ n", nodes[key + "connectivity_necessity"]["source"])
        question = next(q for q in load("questions.json") if q["id"] == "byzantine-connectivity")
        self.assertEqual(len(question["table"]["rows"]), 8)

    def test_path_relay_uses_actual_hops_and_derived_fault_budget(self):
        from build import load
        nodes = declarations()
        key = "DistributedAlgorithms.PathTransmission."
        for target, required in [
            ("honest_path_position", "step_honest_hop"),
            ("step_honest_hop", "parse_honest_hop"),
            ("parse_honest_hop", "parse_honestPort"),
            ("honest_path_delivery", "honest_path_persistent"),
            ("delivery_threshold", "faulty_paths_le"),
            ("delivery_threshold", "honest_path_delivery"),
            ("reliable_transmission", "delivery_threshold"),
            ("reliable_transmission", "decode_of_threshold"),
            ("messages_bound", "events_per_round"),
            ("messages_bound", "no_events_after"),
        ]:
            self.assertIn(key + required, nodes[key + target]["refs"])
        self.assertNotIn("InjectivePaths", nodes[key + "reliable_transmission"]["source"])
        question = next(q for q in load("questions.json") if q["id"] == "disjoint-path-transmission")
        self.assertEqual(question["table"]["rows"][-1][2:4], ["some 7", "some 9"])

    def test_cross_chapter_reference_recomputes_global_layers(self):
        old = "DistributedAlgorithms.One.result"
        new = "DistributedAlgorithms.Two.result"
        # File basenames can coincide; module ownership uses the complete name.
        first_module = "DistributedAlgorithms.One.Basics"
        second_module = "DistributedAlgorithms.Two.Basics"
        nodes = {old: dict(module=first_module, kind="theorem", refs=[])}
        modules = {first_module: dict(chapter=3, label="First")}
        _, original = build_atlas(nodes, modules)
        self.assertEqual(original["paths"][old], [old])

        nodes[new] = dict(module=second_module, kind="theorem", refs=[old])
        modules[second_module] = dict(chapter=4, label="Second")
        svg, extended = build_atlas(nodes, modules)
        self.assertEqual(extended["paths"], {new: [new], old: [new, old]})
        self.assertEqual(extended["edges"], 1)
        plate = ElementTree.fromstring(svg)
        sectors = {e.get("data-star"): e.get("data-sector")
                   for e in plate.findall(".//*[@data-star]")}
        self.assertEqual(sectors, {old: first_module, new: second_module})
        self.assertEqual([(c["number"], c["count"]) for c in extended["chapters"]], [(3, 1), (4, 1)])
        self.assertEqual(
            {band.get("data-chapter-arc"): band.get("href") for band in plate.findall(".//*[@data-chapter-arc]")},
            {"3": "index.en.html#stars/chapter/3", "4": "index.en.html#stars/chapter/4"},
        )
        self.assertEqual(
            {arc.get("data-module-rim"): arc.get("visibility") for arc in plate.findall(".//*[@data-module-rim]")},
            {first_module: "hidden", second_module: "hidden"},
        )

    def test_markdown_thumbnails_share_the_atlas(self):
        from build import DOCS, ROOT, load

        pages = [(ROOT / "README.md", "stars"), (DOCS / "README.en.md", "stars")]
        pages += [(DOCS / f"chapter-{c['number']:02}.en.md", f"stars/chapter/{c['number']}")
                  for part in load("contents.json") for c in part["chapters"]]
        for page, route in pages:
            with self.subTest(page=page.name):
                thumbnail = re.search(r'<a href="([^"]+)"><img src="([^"]+)"', page.read_text())
                self.assertIsNotNone(thumbnail)
                href, image = thumbnail.groups()
                self.assertEqual(href, PUBLISHED_READER + "#" + route)
                self.assertEqual((page.parent / image).resolve(), DOCS / "stars.svg")


class TheoremMapTest(unittest.TestCase):
    def test_reduction_retains_helpers_and_reachability(self):
        from theorem_map import reduce_paths

        selection = [dict(name=name) for name in ("base", "middle", "end", "independent")]
        refs = {"middle": ["helper"], "helper": ["base"], "end": ["base", "middle"]}
        edges, reach = reduce_paths(selection, refs)
        self.assertEqual(reach, 3)
        self.assertEqual(edges, [
            dict(a=1, b=2, path=["base", "helper", "middle"]),
            dict(a=2, b=3, path=["middle", "end"]),
        ])

    def test_theorem_map_matches_reader(self):
        from build import DOCS

        html = (DOCS / "theorems.en.html").read_text()
        data = json.loads(html.split('id="theorems">', 1)[1].split("</script>", 1)[0])
        nodes = data["nodes"]
        self.assertEqual(len(nodes), 50)
        self.assertEqual({node["ch"] for node in nodes}, set(range(1, 26)))
        self.assertEqual((data["reach"], len(data["edges"])), (53, 30))
        for edge in data["edges"]:
            self.assertEqual(edge["path"][0], nodes[edge["a"] - 1]["name"])
            self.assertEqual(edge["path"][-1], nodes[edge["b"] - 1]["name"])
            for name in edge["path"]:
                self.assertTrue(data["refs"][name]["code"].strip())
        self.assertIn('href="theorems.en.html"', (DOCS / "index.en.html").read_text())


class ReleaseReaderTest(unittest.TestCase):
    def test_reading_notes_link_to_reader_declarations(self):
        from build import DOCS

        html = (DOCS / "index.en.html").read_text()
        notes = html.split('<template id="reading-notes">', 1)[1].split('</template>', 1)[0]
        book = json.loads(html.split('id="book">', 1)[1].split('</script>', 1)[0])
        targets = re.findall(r'href="#source/([^"]+)"', notes)
        self.assertTrue(targets)
        self.assertEqual({book["nodes"][name]["chapter"] for name in targets}, {6, 7, 10})
        self.assertIn("AsyncGHSStaleBestExample.lean", notes)
        self.assertIn('href="#notes"', html.split('<footer>', 1)[1].split('</footer>', 1)[0])


    def test_publisher_order_preserves_existing_bookmarks(self):
        from build import DOCS, load

        expected = {
            17: [(2, "§17.1.2"), (4, "§17.1.3"), (5, "§17.1.3"),
                 (3, "§17.1.4"), (1, "§17.2.1"), (8, "§17.2.2"), (6, "§17.2.3")],
            18: [(1, "§18.1.1"), (2, "§18.2"), (3, "§18.3.1"), (7, "§18.3.2"),
                 (8, "§18.3.3"), (5, "§18.4")],
            19: [(4, "§19.1"), (1, "§19.2.1"), (2, "§19.2.2"), (3, "§19.2.3")],
            20: [(7, "§20.1.1–20.1.2"), (1, "§20.1.3"), (8, "§20.1.4"),
                 (2, "§20.1.5"), (3, "§20.2.1–20.2.2"), (9, "§20.2.3"), (4, "§20.2.4"),
                 (5, "§20.2.5")],
        }
        sections = load("sections.json")
        for number, bookmarks in expected.items():
            chapter = (DOCS / f"chapter-{number}.en.md").read_text()
            with self.subTest(chapter=number):
                sequence = [(row["bookmark"], row["title"].split(" · ", 1)[0])
                            for row in sections[str(number)]]
                self.assertEqual(sequence[:len(bookmarks)], bookmarks)
                positions = [chapter.index(f'<a id="section-{number}-{i}"></a>\n\n## {title} ·')
                             for i, title in bookmarks]
                self.assertEqual(positions, sorted(positions))

    def test_source_normalization_rejects_malformed_links(self):
        from build import align_source_links, markdown_links

        declaration = "DistributedAlgorithms.LCR.elects_maximum"
        route = "#source/" + declaration
        nodes = {declaration: extracted_declarations()[declaration]}
        sections = {"1": [{"text": f"[[proof|missing-file|{route}]] [[proof||{route}]]"}]}
        align_source_links(sections, nodes)
        expected = f"[[proof|../{nodes[declaration]['path']}#L{nodes[declaration]['line']}|{route}]]"
        self.assertEqual(sections["1"][0]["text"], f"{expected} {expected}")
        for text, error in (("[[citation|https://example.com]]", "Malformed reader link"),
                            ("[[proof||#source/Missing]]", "undocumented declaration")):
            with self.assertRaisesRegex(ValueError, error):
                align_source_links({"1": [{"text": text}]}, nodes)
        with self.assertRaisesRegex(ValueError, "Missing Markdown link"):
            markdown_links("[[citation||https://example.com]]")

    def test_sources_resolve_in_both_reader_formats(self):
        from build import DOCS, align_source_links, load, markdown_links

        sections = load("sections.json")
        align_source_links(sections, declarations())
        paper = "https://groups.csail.mit.edu/tds/papers/Lynch/jacm94-bounds.pdf"
        source = next(row for row in sections["25"] if row["id"] == "section-25-5")
        self.assertIn(f"|{paper}|{paper}]]", source["text"])
        self.assertIn(f"]({paper})", markdown_links(source["text"]))
        for number in (22, 23):
            for row in sections[str(number)]:
                for _, markdown_link, route in LINK.findall(row["text"]):
                    if route.startswith("#source/") and markdown_link.startswith("../DistributedAlgorithms/"):
                        node = extracted_declarations()[route.removeprefix("#source/")]
                        self.assertEqual(markdown_link, f"../{node['path']}#L{node['line']}")
        paper = "https://groups.csail.mit.edu/tds/papers/Lynch/jcss81.pdf#page=13"
        coloring = next(row for row in sections["20"] if row["id"] == "section-20-network-coloring")
        self.assertIn(f"|{paper}|{paper}]]", coloring["text"])
        mutex = next(row for row in sections["20"] if row["bookmark"] == 8)
        self.assertIn("|chapter-18.en.md#section-18-2|#chapter/18/section/2]]", mutex["text"])
        coverage = (DOCS / "coverage.en.md").read_text()
        self.assertEqual(re.findall(r"^\| \[(\d+)\]", coverage, re.M), list(map(str, range(1, 26))))


if __name__ == "__main__":
    unittest.main()
