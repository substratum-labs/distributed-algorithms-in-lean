// The embedded SVG and shortest paths come from the compiled Lean graph.
function starsView(name, sector, origin) {
  const atlas = book.stars;
  const modules = origin ? atlas.groups.filter(g => g.chapter === origin.number) : [];
  const chapterSectors = atlas.chapters.map(c => ({...c, title: chapters.find(chapter => chapter.number === c.number).title}));
  const scope = origin && chapterSectors.find(c => c.number === origin.number);
  const node = nodes[name], group = atlas.groups.find(g => node.module === g.id);
  const path = atlas.paths[name];
  const prefix = origin ? '#stars/chapter/'+origin.number : '#stars';
  const starLink = n => prefix+'/'+encodeURIComponent(n);
  const chapterLabel = c => String(c.number).padStart(2,'0');
  const back = origin ? '<a href="#stars" class="atlas-back">← All chapters</a>' : homeLink;
  const heading = origin ? 'Chapter '+chapterLabel(origin)+' <em>·</em> '+esc(origin.title)
    : '@@skyTitle@@ <em>@@skyAccent@@</em>';
  const intro = origin
    ? 'Choose a Lean module to focus its declarations. The highlighted proof path can cross chapter boundaries.'
    : 'Choose a chapter on the rim or in the index to explore its Lean modules. Each star is a Lean declaration.';
  const numbers = origin
    ? [[scope?.count || 0,'Declarations'],[modules.length,'Lean modules']]
    : [[chapterSectors.length,'Mapped chapters'],[Object.keys(nodes).length,'Declarations'],[atlas.edges,'References']];
  const chapterRows = chapterSectors.map(c =>
    '<a class="sky-group chapter-row" data-chapter="'+c.number+'" href="#stars/chapter/'+c.number+'" style="--star:'+c.color+'">'+
    '<span class="chapter-index-number">'+chapterLabel(c)+'</span><strong>'+esc(c.title)+'</strong>'+
    '<small>'+c.count.toLocaleString('en-US')+'</small></a>').join('');
  const moduleRows = modules.map(g => {
    const target = node.module === g.id ? name : Object.keys(nodes).find(n => nodes[n].module === g.id);
    const href = g.id === sector ? starLink(name) : starLink(target)+'/'+encodeURIComponent(g.id);
    return '<a class="sky-group module-row" data-zone="'+esc(g.id)+'" href="'+href+'" aria-pressed="'+(g.id===sector)+'" style="--star:'+g.color+'">'+
      '<span class="module-marker">◆</span><div><strong>'+esc(g.label)+'</strong><code>'+esc(g.id)+'</code></div><small>'+g.count+'</small></a>';
  }).join('') || '<p class="atlas-empty">No Lean declarations from this chapter are in the atlas yet.</p>';
  const selection = !origin || modules.length ? '<div class="sky-section"><h2>@@skySelection@@</h2><small>'+esc(group.label)+'</small></div>'+
    '<div class="sky-note"><h3>'+esc(node.title)+'</h3><code>'+esc(name)+'</code><p>'+esc(node.note)+'</p></div>'+
    '<div class="sky-actions"><a href="'+sourceLink(name)+'">@@readLean@@ ↗</a><a href="'+graphLink(name)+'">@@depsLink@@ ↗</a></div>'+
    '<details class="sky-chain" open><summary>@@skyPath@@ · '+(path.length-1)+'</summary><ol>'+
    path.map(n=>'<li><a href="'+starLink(n)+'">'+esc(nodes[n].title)+'</a></li>').join('')+'</ol></details>' : '';
  return '<div class="astral '+(origin?'chapter-view':'atlas-overview')+'"><div class="sky-mast"><span>✧ DISTRIBUTED ALGORITHMS / ATLAS</span>'+back+'</div>'+
    '<div class="sky-heading"><div><h1>'+heading+'</h1><p>'+intro+'</p></div>'+
    '<dl>'+numbers.map(([v,k])=>'<div><dt>'+v.toLocaleString('en-US')+'</dt><dd>'+k+'</dd></div>').join('')+'</dl></div>'+
    '<div class="sky-grid"><div class="sky-plate">'+document.getElementById('star-plate').innerHTML+
    '<div class="sky-key"><span>◆ @@theorem@@ · ● @@nonTheorem@@</span><span>━ @@skyPath@@</span></div></div>'+
    '<section class="sky-side"><div class="sky-section"><h2 id="sky-sectors-heading">'+(origin?'Lean modules':'Chapters')+'</h2>'+
    (origin?'<a href="#stars/chapter/'+origin.number+'">Reset chapter ↻</a>':'<small>Declarations</small>')+'</div>'+
    '<div class="sky-groups" role="region" aria-labelledby="sky-sectors-heading" tabindex="0">'+(origin?moduleRows:chapterRows)+'</div>'+
    selection+'</section></div></div>';
}

// One cached, noninteractive rendering of the canonical SVG serves every chapter.
let atlasImage;
function atlasThumbnail(number, selected) {
  if(!atlasImage){
    const plate=document.getElementById("star-plate").content.querySelector("svg");
    atlasImage=URL.createObjectURL(new Blob([new XMLSerializer().serializeToString(plate)],{type:"image/svg+xml"}));
  }
  const count=Object.values(nodes).filter(d=>d.chapter===number).length;
  const link="#stars/chapter/"+number+(selected?"/"+encodeURIComponent(selected):"");
  return '<a class="atlas-thumb" href="'+link+'"><img alt="" width="120" height="120" src="'+atlasImage+'">'+
    '<span><strong>@@bookAtlas@@ ↗</strong><small>@@chapterCount@@ · '+count+'</small></span></a>';
}

function focusStars(name, sector, chapter) {
  const linkBase = chapter ? "#stars/chapter/"+chapter+"/" : "#stars/";
  const inFocus = n => sector ? nodes[n].module === sector : !chapter || nodes[n].chapter === chapter;
  const svg=main.querySelector(".sky"), path=book.stars.paths[name];
  const routeEdges=svg.querySelector(".sky-route");
  const selection=svg.querySelector(".sky-selection");
  routeEdges.replaceChildren();
  const emptyChapter=chapter && !book.stars.chapters.some(g=>g.number===chapter);
  if(emptyChapter) selection.setAttribute("visibility","hidden");
  for(const link of svg.querySelectorAll("[data-chapter-arc]")) {
    const number=Number(link.dataset.chapterArc);
    link.setAttribute("href","#stars/chapter/"+number);
    const title=chapters.find(c=>c.number===number).title;
    link.setAttribute("aria-label","Chapter "+number+" · "+title);
    link.querySelector("title").textContent=title;
    link.classList.toggle("rim-other",Boolean(chapter)&&number!==chapter);
    if(number===chapter) link.setAttribute("aria-current","location");
  }
  for(const rim of svg.querySelectorAll("[data-module-rim]")) {
    if(Number(rim.dataset.chapter)===chapter) rim.setAttribute("visibility","visible");
    if(rim.dataset.moduleRim===sector) rim.classList.add("active-module-rim");
  }
  for (const edge of svg.querySelectorAll(".sky-wires path")) {
    const i=path.indexOf(edge.dataset.from);
    edge.classList.toggle("muted",!inFocus(edge.dataset.from)&&!inFocus(edge.dataset.to));
    if(!emptyChapter && i>=0 && path[i+1]===edge.dataset.to) {
      const highlight=document.createElementNS(svg.namespaceURI,"path");
      highlight.setAttribute("d",edge.getAttribute("d"));
      routeEdges.append(highlight);
    }
  }
  for(const star of svg.querySelectorAll("[data-star]")) {
    const n=star.dataset.star;
    const filter=sector && inFocus(n) ? "/"+encodeURIComponent(sector) : "";
    star.setAttribute("href",linkBase+encodeURIComponent(n)+filter);
    star.setAttribute("aria-label",nodes[n].title);
    star.querySelector("title").textContent=nodes[n].title+" · "+n;
    star.classList.toggle("muted",!inFocus(n));
    star.classList.toggle("lit",!emptyChapter && path.includes(n));
    if(n===name){
      selection.setAttribute("cx",0);selection.setAttribute("cy",0);
      selection.setAttribute("transform",star.getAttribute("transform"));
    }
  }
}

// Scroll only the index: hash navigation must not move the document viewport.
function restoreAtlasScroll(previous) {
  const index=main.querySelector(".sky-groups");
  if(!index)return;
  index.scrollTop=previous;
  const selected=index.querySelector('[aria-pressed="true"]');
  if(!selected)return;
  const box=index.getBoundingClientRect(), row=selected.getBoundingClientRect(), margin=6;
  if(row.top<box.top+margin)index.scrollTop-=box.top+margin-row.top;
  else if(row.bottom>box.bottom-margin)index.scrollTop+=row.bottom-(box.bottom-margin);
}
