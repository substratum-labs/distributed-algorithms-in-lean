"""Reduce proof-body reachability on a curated set of reader theorems."""
from collections import deque
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent / "theorem-map"


def reduce_paths(selection, references):
    """Keep one shortest path per cover relation, oriented prerequisite first."""
    ids = {node["name"]: i for i, node in enumerate(selection, 1)}
    if len(ids) != len(selection):
        raise ValueError("Duplicate theorem in the map")
    paths = {}
    for target, target_id in ids.items():
        parent = {target: None}
        queue = deque([target])
        while queue:
            name = queue.popleft()
            for dep in sorted(references.get(name, ())):
                if dep in parent:
                    continue
                parent[dep] = name
                queue.append(dep)
                if dep in ids:
                    path = [dep]
                    while path[-1] != target:
                        path.append(parent[path[-1]])
                    paths[ids[dep], target_id] = path

    edges = []
    for (a, b), path in sorted(paths.items()):
        if (b, a) in paths:
            raise ValueError(f"Cyclic theorem selection at {a} and {b}")
        if not any((a, c) in paths and (c, b) in paths for c in ids.values()):
            edges.append(dict(a=a, b=b, path=path))
    return edges, len(paths)


def render(nodes, rows, source, base, header):
    selection = json.loads((HERE / "selection.json").read_text())
    for i, node in enumerate(selection, 1):
        entry = nodes[node["name"]]
        if entry["kind"] != "theorem":
            raise ValueError(f"Expected a theorem at position {i}")
        node.update(id=i, ch=entry["chapter"])
    if len(selection) != 50 or {n["ch"] for n in selection} != set(range(1, 26)):
        raise ValueError("The map requires 50 theorems covering all 25 chapters")

    edges, reach = reduce_paths(selection, {key: row["refs"] for key, row in rows.items()})
    names = {n["name"] for n in selection}
    names.update(name for edge in edges for name in edge["path"])
    refs = {}
    for name in sorted(names):
        row = rows[name]
        path = row["module"].replace(".", "/") + ".lean"
        refs[name] = dict(file=path, line=row["start"][0], code=source(row, path),
                          note=nodes.get(name, {}).get("note", ""))
    data = dict(nodes=selection, edges=edges, reach=reach, refs=refs)
    page = (HERE / "template.html").read_text()
    script = "\n".join((HERE / file).read_text() for file in ("concepts.js", "map.js"))
    return (page.replace("{{HEADER}}", header).replace("{{STYLE}}", base + (HERE / "map.css").read_text())
            .replace("{{SCRIPT}}", script)
            .replace("{{DATA}}", json.dumps(data, ensure_ascii=False, sort_keys=True).replace("<", "\\u003c")))
