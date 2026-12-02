"""Draw the book-wide declaration graph in polar coordinates, using only the standard library."""
from collections import deque
from html import escape
from math import cos, radians, sin

# Angular sectors grow with their population; radii reflect global reference distance.
MODULE_COLORS = ("#8ecfc4", "#c4ca94", "#d49d80", "#99bdde", "#c3a5c6", "#d4bf83")


CHAPTER_COLORS = ("#a9d7ad", "#83c9c1", "#86b1df", "#bea5dd", "#d58f97", "#ebba70",
                  "#e49a79", "#8accc9", "#aab6e2", "#c9ce90", "#e5a392", "#b2d2a2")


def chapter_color(number):
    return CHAPTER_COLORS[(number-1) % len(CHAPTER_COLORS)]


def polar(radius, degrees):
    angle = radians(degrees - 90)
    return (320 + radius * cos(angle), 320 + radius * sin(angle))


def point(radius, angle):
    return ",".join(f"{v:.2f}" for v in polar(radius, angle))


def arc(radius, a, b):
    return f"M {point(radius, a)} A {radius} {radius} 0 {int(b-a > 180)} 1 {point(radius, b)}"


def shortest_paths(nodes):
    used = {target for node in nodes.values() for target in node["refs"]}
    paths = {n: [n] for n in sorted(nodes.keys() - used)}
    queue = deque(paths)
    while queue:
        source = queue.popleft()
        for target in sorted(nodes[source]["refs"]):
            if target not in paths:
                paths[target] = paths[source] + [target]
                queue.append(target)
    if paths.keys() != nodes.keys():
        raise ValueError("Some documented declarations are unreachable from graph roots")
    return paths


def build_atlas(nodes, modules):
    paths = shortest_paths(nodes)
    depth = {n: len(path)-1 for n, path in paths.items()}
    max_depth = max(depth.values())
    positions, colors, groups = {}, {}, []
    decoration = []
    chapter_spans, module_chapters = {}, {}
    # Full module names keep identically named files in different chapters distinct.
    start = 0
    for index, (module, meta) in enumerate(sorted(modules.items(), key=lambda item: item[1]["chapter"])):
        names = sorted(n for n, d in nodes.items() if d["module"] == module)
        if not names:
            raise ValueError(f"Registered atlas module has no documented declarations: {module}")
        color = MODULE_COLORS[index % len(MODULE_COLORS)]
        end = start + 360 * len(names) / len(nodes)
        groups.append(dict(id=module, color=color, count=len(names), **meta))
        chapter = module_chapters[module] = meta["chapter"]
        chapter_start, _, count = chapter_spans.get(chapter, (start, start, 0))
        chapter_spans[chapter] = (chapter_start, end, count + len(names))
        for level in sorted({depth[n] for n in names}):
            layer = [n for n in names if depth[n] == level]
            for i, n in enumerate(layer):
                angle = start + (end-start)*((i+0.5)/len(layer))
                positions[n] = polar(84 + 161*level/max(1, max_depth), angle)
                colors[n] = color
        gap = min(1, (end-start)/8)
        decoration.append(
            f'<path class="module-rim" data-module-rim="{escape(module, quote=True)}" data-chapter="{chapter}" '
            f'd="{arc(265, start+gap, end-gap)}" fill="none" stroke="{color}" stroke-width="3.2" visibility="hidden">'
            f'<title>{escape(module)}</title></path>')
        start = end
    chapter_rim, chapters = [], []
    for chapter, (start, end, count) in chapter_spans.items():
        color = chapter_color(chapter)
        chapters.append(dict(number=chapter, count=count, color=color))
        gap = min(1.2, (end-start)/5)
        band = arc(282, start+gap, end-gap)
        label = ""
        if end-start >= 5:
            x, y = polar(302, (start+end)/2)
            label = (f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-family="monospace" font-weight="bold" '
                     f'font-size="11" text-anchor="middle" dominant-baseline="central" pointer-events="none">{chapter:02}</text>')
        chapter_rim.append(
            f'<a href="index.en.html#stars/chapter/{chapter}" data-chapter-arc="{chapter}" aria-label="Chapter {chapter}">'
            f'<title>Chapter {chapter}</title><path d="{band}" stroke="transparent" stroke-width="16" fill="none"/>'
            f'<path class="chapter-band" d="{band}" stroke="{color}" stroke-width="5" fill="none" pointer-events="none"/>'
            f'{label}</a>')
    if positions.keys() != nodes.keys():
        raise ValueError("Add a sector for each source module in the atlas")
    default = max(sorted(nodes), key=lambda n: depth[n])
    route = paths[default]
    lit_edges = set(zip(route,route[1:]))
    wires, bright, stars = [], [], []
    for name,d in sorted(nodes.items()):
        x,y=positions[name]
        color = chapter_color(module_chapters[d["module"]])
        module_color = colors[name]
        for target in d["refs"]:
            tx,ty=positions[target]
            # Bow each edge toward the centre without introducing fictitious intermediate stars.
            cx,cy=(x+tx)*.43+320*.14,(y+ty)*.43+320*.14
            line=f'M{x:.2f},{y:.2f} Q{cx:.2f},{cy:.2f} {tx:.2f},{ty:.2f}'
            wires.append(f'<path data-from="{name}" data-to="{target}" d="{line}" stroke="{color}" style="--module-color:{module_color}" stroke-opacity=".28" fill="none"/>')
            if (name,target) in lit_edges:
                bright.append(f'<path d="{line}" stroke="#ffcf8a" stroke-width="3" fill="none"/>')
        shape=('<path d="M0,-5 L5,0 0,5 -5,0Z"/>' if d["kind"]=="theorem" else '<circle r="3.6"/>')
        href="index.en.html#stars/"+name
        stars.append(f'<a href="{href}" data-star="{name}" data-sector="{d["module"]}" '
                     f'aria-label="{escape(name,quote=True)}" style="--module-color:{module_color}" transform="translate({x:.2f} {y:.2f})"><title>{escape(name)}</title>'
                     f'<circle r="12" fill="transparent"/><circle r="9" fill="{color}" opacity=".12"/>'
                     f'<g fill="{color}" stroke="#e5efe5" stroke-width=".7">{shape}</g></a>')
    rings = []
    for level in range(max_depth+1):
        r=84+161*level/max(1,max_depth)
        rings.append(f'<circle cx="320" cy="320" r="{r:.2f}" fill="none" stroke="#799493" stroke-opacity=".56" stroke-dasharray="2 3"/>'
                     f'<text x="320" y="{320-r-4:.2f}" fill="#a5b5a8" text-anchor="middle" font-size="10">{level:02}</text>')
    ticks=''.join(f'<path d="M{point(251,deg)} L{point(260 if deg%10==0 else 255,deg)}" stroke="#9eaf93" stroke-opacity=".55"/>' for deg in range(0,360,2))
    dx,dy=positions[default]
    doc_title="Distributed Algorithms · Proof atlas"
    svg=f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 640" class="sky" aria-label="{doc_title}">
<title>{doc_title}</title>
<defs><radialGradient id="sky-bg"><stop stop-color="#183c38"/><stop offset=".76" stop-color="#0c2629"/><stop offset="1" stop-color="#091d20"/></radialGradient></defs>
<rect width="640" height="640" fill="url(#sky-bg)"/>
<g fill="none" stroke="#52716d" stroke-width=".65"><circle cx="320" cy="320" r="276"/><circle cx="320" cy="320" r="261"/><path d="M320 44V596 M44 320H596" stroke-dasharray="2 7"/></g>
{ticks}{''.join(decoration)}{''.join(rings)}
<g class="sky-wires">{''.join(wires)}</g><g class="sky-route">{''.join(bright)}</g>
<g class="sky-stars">{''.join(stars)}</g>
<g class="chapter-rim">{''.join(chapter_rim)}</g>
<circle class="sky-selection" cx="{dx:.2f}" cy="{dy:.2f}" r="11" stroke="#ffcc87" fill="none" stroke-width="2" pointer-events="none"/>
<g stroke="#cdaa71" fill="none" pointer-events="none"><circle cx="320" cy="320" r="9"/><path d="m320 303 4 17 -4 17 -4 -17Z M303 320H337"/></g></svg>'''
    return svg, dict(paths=paths, groups=groups, chapters=chapters, default=default, steps=max_depth,
                     edges=sum(len(d["refs"]) for d in nodes.values()))
