"""Build the offline reader and its GitHub-readable companion from the same Lean environment."""
from star_chart import build_atlas
import theorem_map

import argparse
import json
import re
from html import escape
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DOCS = HERE.parent
ROOT = DOCS.parent
READER_URL = "https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html"


def load(filename):
    return json.loads((HERE / filename).read_text(encoding="utf-8"))


def declaration_source(row, path):
    lines = (ROOT / path).read_text(encoding="utf-8").splitlines(keepends=True)
    start, left = row["start"]
    end, right = row["end"]
    # Lean columns count Unicode code points. The end position is exclusive.
    selected = lines[start - 1:end]
    selected[-1] = selected[-1][:right]
    selected[0] = selected[0][left:]
    return "".join(selected)


def declarations(rows=None):
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    output = subprocess.check_output(
        ["lake", "env", "lean", "docs/reader/Extract.lean"], cwd=ROOT, text=True
    )
    notes = load("notes.json")
    nodes = {}
    for line in output.splitlines():
        row = json.loads(line)
        name = row["name"]
        if rows is not None:
            rows[name] = row
        if name not in notes:
            continue
        path = row["module"].replace(".", "/") + ".lean"
        start = row["start"][0]
        nodes[name] = dict(kind=row["kind"], source=declaration_source(row, path), module=row["module"], path=path, line=start,
                           title=notes[name]["title"], note=notes[name]["note"],
                           refs=sorted((set(row["refs"]) & notes.keys()) - {name}))
    missing = notes.keys() - nodes.keys()
    if missing:
        raise ValueError(f"Documented declarations missing from Lean: {sorted(missing)}")
    return dict(sorted(nodes.items()))


def chapter_file(number):
    return f"chapter-{number:02}.en.md"


def thumbnail(chapter=None):
    route = "#stars" if chapter is None else f"#stars/chapter/{chapter}"
    return (f'<a href="{READER_URL}{route}"><img src="stars.svg" '
            'alt="Open the interactive proof atlas" width="180"></a>')


INLINE_LINK = re.compile(r"\[\[([^|\[\]]+)\|([^|\[\]]*)\|([^|\[\]]+)\]\]")


def replace_links(text, replace):
    if "[[" in INLINE_LINK.sub("", text):
        raise ValueError(f"Malformed reader link in {text[:100]}")
    return INLINE_LINK.sub(replace, text)


def markdown_links(text):
    def render(match):
        label, target, _ = match.groups()
        if not target:
            raise ValueError(f"Missing Markdown link destination for {label}")
        if target.startswith("index.en.html#stars"):
            target = READER_URL + target.removeprefix("index.en.html")
        return f"[{label}]({target})"
    return replace_links(text, render)


def align_source_links(sections, nodes):
    def refresh(text):
        def replace(match):
            label, target, route = match.groups()
            if not route.startswith("#source/"):
                return match[0]
            name = route.removeprefix("#source/")
            if name not in nodes:
                raise ValueError(f"Section links to an undocumented declaration: {name}")
            node = nodes[name]
            path = f"../{node['path']}"
            file, _, fragment = target.partition("#")
            # Markdown can link to a chapter guide or a checked witness while
            # the interactive reader opens the underlying declaration.
            if re.fullmatch(r"chapter-\d{2}\.en\.md|\.\./checks/[A-Za-z0-9_]+\.lean", file):
                if not (DOCS / file).is_file():
                    raise ValueError(f"Missing alternate source link destination: {target}")
                return match[0]
            # A curated range can show the relevant portion of a declaration.
            span = re.fullmatch(r"L([1-9]\d*)-L([1-9]\d*)", fragment)
            if file == path and span:
                start, end = map(int, span.groups())
                first = node["line"]
                last = first + len(node["source"].splitlines()) - 1
                if end < max(start, first) or start > last or end > len((DOCS / path).read_text().splitlines()):
                    raise ValueError(f"Source range {target} does not select {name}")
                return match[0]
            return f"[[{label}|{path}#L{node['line']}|{route}]]"
        return replace_links(text, replace)

    for chapter in sections.values():
        for section in chapter:
            section["text"] = refresh(section["text"])
            if "table" in section:
                table = section["table"]
                table["rows"] = [[refresh(cell) for cell in row] for row in table["rows"]]


def markdown_table(table):
    rows = [table["headers"], ["---"] * len(table["headers"]), *table["rows"]]
    rendered = ["| " + " | ".join(markdown_links(cell) for cell in row) + " |" for row in rows]
    return ["\n".join(rendered), table["caption"]]


def chapter_markdown(data, chapter):
    number = chapter["number"]
    nodes = {n: d for n, d in data["nodes"].items() if d["chapter"] == number}
    questions = [q for q in data["questions"] if q["chapter"] == number]
    navigation = ("[Book outline](README.en.md) · [Coverage map](coverage.en.md) · "
                  "[Copyright and sources](RIGHTS.md)")
    if nodes or questions:
        navigation += " · [Lean code license (Apache-2.0)](../LICENSE)"
    parts = [f"# Chapter {number} · {chapter['title']}",
             navigation, chapter["summary"], thumbnail(number),
             f"This chapter contributes {len(nodes)} declarations to the shared atlas. "
             "[Interactive reader](README.en.md#interactive)"]
    sections = data["sections"].get(str(number), [])
    anchors = [f"section-{number}-{section.get('bookmark', i)}"
               for i, section in enumerate(sections, 1)]
    if len(set(anchors)) != len(anchors):
        raise ValueError(f"Duplicate section bookmark in Chapter {number}")
    if sections:
        parts.append(" · ".join(f"[{section['title']}](#{anchor})"
                                for section, anchor in zip(sections, anchors)))
    for section, anchor in zip(sections, anchors):
        text = markdown_links(section["text"])
        parts.extend([f'<a id="{anchor}"></a>', "## " + section["title"], text])
        if "table" in section:
            parts.extend(markdown_table(section["table"]))
    if not nodes and not questions:
        return "\n\n".join(parts) + "\n"
    seen = set()

    def declaration(name):
        node = data["nodes"][name]
        return (f"#### {name.rsplit('.', 1)[1]}\n\n{node['note']}\n\n"
                f"[Lean source](../{node['path']}#L{node['line']})\n\n"
                f"```lean\n{node['source']}\n```")

    for question in questions:
        parts += [f'<a id="{question["id"]}"></a>', f"## {question['section']} · {question['title']}", question["intro"]]
        if "table" in question:
            parts.extend(markdown_table(question["table"]))
        for name in question["steps"]:
            parts.append(declaration(name))
            seen.add(name)
    parts += ["## Supporting definitions and lemmas"]
    parts.extend(declaration(name) for name in nodes if name not in seen)
    return "\n\n".join(parts) + "\n"


def homepage(data):
    parts = ["# Distributed Algorithms in Lean", "[Copyright and sources](RIGHTS.md)",
             "An independent companion to Nancy A. Lynch’s textbook. Each chapter links to the shared atlas of documented proofs.",
             thumbnail(),
             f"[Theorem Map]({READER_URL.rsplit('/', 1)[0]}/theorems.en.html) · [Coverage map](coverage.en.md) · [Read by question]({READER_URL}#questions) · [Follow a proof]({READER_URL}#graph) · [Offline reader](#interactive)",
             "## Book outline"]
    for group in data["contents"]:
        parts.append("### " + group["part"])
        parts.append("\n".join(f"- {c['number']}. " + f"[{c['title']}]({chapter_file(c['number'])})" +
                               " — " + c["summary"] for c in group["chapters"]))
    root = "DistributedAlgorithms.LCR.messages_le_triangular"
    nodes = data["nodes"]
    # A compact projection of the same direct proof-body edges as the interactive view.
    mermaid = ["flowchart LR"]
    for name in (root, "DistributedAlgorithms.LCR.sends_le_remaining",
                 "DistributedAlgorithms.LCR.silent_after_maximum"):
        for dep in nodes[name]["refs"]:
            if nodes[dep]["kind"] == "theorem":
                mermaid.append(f"  {name.split('.')[-1]} --> {dep.split('.')[-1]}")
    parts += ['<a id="graph"></a>', "## Example proof dependencies from Chapter 3",
              "Each arrow points to a directly used theorem. Explore further or include definitions in the interactive reader.",
              "```mermaid\n" + "\n".join(mermaid) + "\n```", '<a id="interactive"></a>',
              "## Open the interactive reader",
              f"Open the [interactive proof atlas]({READER_URL}#stars) to browse chapters and Lean modules. For offline reading, download the source ZIP and open `docs/index.en.html` in a browser.",
              "[Build instructions](reader/README.en.md)"]
    return "\n\n".join(parts) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if tracked pages differ")
    args = parser.parse_args()
    rows = {}
    data = dict(contents=load("contents.json"), questions=load("questions.json"), nodes=declarations(rows),
                sections=load("sections.json"))
    align_source_links(data["sections"], data["nodes"])
    modules = load("atlas-modules.json")
    chapter_numbers = {c["number"] for part in data["contents"] for c in part["chapters"]}
    for node in data["nodes"].values():
        module = node["module"]
        if module not in modules or modules[module]["chapter"] not in chapter_numbers:
            raise ValueError(f"Register {module} with a valid atlas chapter")
        node["chapter"] = modules[module]["chapter"]
    plate, data["stars"] = build_atlas(data["nodes"], modules)
    for q in data["questions"]:
        if q["chapter"] not in chapter_numbers:
            raise ValueError(f"Unknown chapter for {q['id']}")
        for name in q["steps"]:
            if name not in data["nodes"]:
                raise ValueError(f"Missing reading step: {name}")
    notice = load("rights.json")
    ui = load("ui.json")
    title = ui["rights"]
    paragraphs = [notice["citation"], notice["notice"], *notice["paragraphs"]]
    links = notice["links"]
    rights_html = f"<h1>{escape(title)}</h1>" + "".join(f"<p>{escape(p)}</p>" for p in paragraphs)
    rights_html += "<p>" + " · ".join(f'<a href="{escape(url)}">{escape(label)}</a>' for label, url in links) + "</p>"

    # UI tokens are plain text. Escape quotes for both HTML and the JS strings that emit it.
    def translate(match):
        return escape(ui[match[1]], quote=True)

    header = re.sub(r"@@(\w+)@@", translate, (HERE / "header.html").read_text()).strip()
    base = (HERE / "base.css").read_text()
    doc = re.sub(r"@@(\w+)@@", translate, (HERE / "template.html").read_text())
    script = re.sub(r"@@(\w+)@@", translate, (HERE / "stars.js").read_text() + "\n" + (HERE / "reader.js").read_text())
    for marker, value in {"PLATE": plate, "HEADER": header, "STYLE": base + (HERE / "reader.css").read_text(),
                          "SCRIPT": script, "NOTICE": rights_html,
                          "DATA": json.dumps(data, ensure_ascii=False, sort_keys=True).replace("<", "\\u003c")}.items():
        doc = doc.replace("{{" + marker + "}}", value)
    pages = {
        "stars.svg": plate + "\n",
        "index.en.html": doc,
        "theorems.en.html": theorem_map.render(data["nodes"], rows, declaration_source, base,
                                                header.replace('href="#', 'href="index.en.html#')),
        "README.en.md": homepage(data),
        "RIGHTS.md": "# Distributed Algorithms in Lean\n\n## " + title + "\n\n" +
                     "\n\n".join(paragraphs) + "\n\n" +
                     " · ".join(f"[{label}]({url})" for label, url in links) + "\n",
    }
    for part in data["contents"]:
        for chapter in part["chapters"]:
            pages[chapter_file(chapter["number"])] = chapter_markdown(data, chapter)
    for filename, content in pages.items():
        path = DOCS / filename
        if args.check:
            if not path.exists() or path.read_text() != content:
                sys.exit(f"Out of date: docs/{filename}. Run python3 docs/reader/build.py")
        else:
            path.write_text(content, encoding="utf-8")


if __name__ == "__main__":
    main()
