"use strict";
const book = JSON.parse(document.getElementById("book").textContent);
const {nodes, questions, contents} = book;
const main = document.getElementById("reader");
const chapters = contents.flatMap(part => part.chapters);
const esc = value => String(value).replace(/[&<>"']/g, c => ({"&":"&amp;", "<":"&lt;", ">":"&gt;", '"':"&quot;", "'":"&#39;"}[c]));
const leaf = name => name.split(".").at(-1);
const proofsByChapter = new Map(chapters.map(c => [c.number, []]));
for (const [name, node] of Object.entries(nodes)) {
  if (node.kind === "theorem") proofsByChapter.get(node.chapter).push(name);
}
const chapterGraphLink = number => "#graph/chapter/" + number;
const graphLink = name => "#graph/" + encodeURIComponent(name);
const sourceLink = name => "#source/" + encodeURIComponent(name);
const homeLink = '<a class="up" href="#home">← @@book@@</a>';
const questionLinks = (items=questions) => items.map(q =>
  '<a class="row" href="#read/'+q.id+'"><small>'+q.section+'</small><div><strong>'+esc(q.title)+'</strong><p>'+esc(q.intro)+'</p></div><i>→</i></a>').join("");
function home() {
  return '<p class="folio">@@byline@@</p><h1>@@homeTitle@@</h1>'+
    '<p class="lead">@@lead@@</p>'+
    '<div class="paths"><a href="#contents">@@browse@@ ↓</a><a href="#questions">@@start@@ →</a><a href="theorems.en.html">Theorem Map →</a><a href="#stars">@@sky@@ →</a><a href="#graph">@@explore@@ →</a></div>'+
    '<div class="section-head"><h2>@@structure@@</h2><small>@@coverage@@</small></div>'+
    '<div class="atlas">'+contents.map(p=>'<section><h3>'+esc(p.part)+'</h3>'+p.chapters.map(c=>
      '<a class="chapter '+(Object.values(nodes).some(n=>n.chapter===c.number)?'active':'')+'" href="#chapter/'+c.number+'"><span>'+String(c.number).padStart(2,"0")+'</span>'+esc(c.title)+(Object.values(nodes).some(n=>n.chapter===c.number)?'<em>@@enter@@ →</em>':'')+'</a>').join("")+'</section>').join("")+'</div>';
}
function questionPage() {
  return homeLink+'<h1>@@questions@@</h1><p class="lead">@@questionsLead@@</p>'+questionLinks()+
    '<a class="more" href="#example">@@startExample@@ →</a>';
}
function inlineLinks(value) {
  let text = "", end = 0;
  const pattern = /\[\[([^|]+)\|([^|]+)\|([^\]]+)\]\]/g;
  for (const m of value.matchAll(pattern)) {
    text += esc(value.slice(end, m.index)) + '<a href="'+esc(m[3])+'">'+esc(m[1])+'</a>';
    end = m.index + m[0].length;
  }
  return text+esc(value.slice(end));
}
function chapterSections(c) {
  const sections = book.sections[String(c.number)] || [];
  const bookmark = (section, index) => section.bookmark ?? (index + 1);
  const navigation = sections.map((s,i) => '<a href="#chapter/'+c.number+'/section/'+bookmark(s,i)+'">'+esc(s.title)+'</a>').join(" · ");
  return (navigation ? '<nav>'+navigation+'</nav>' : "") + sections.map((s,i) => {
    return '<section id="section-'+c.number+'-'+bookmark(s,i)+'"><h2>'+esc(s.title)+'</h2><p>'+inlineLinks(s.text)+'</p>'+readingTable(s.table)+'</section>';
  }).join("");
}
function chapter(c) {
  const qs=questions.filter(q=>q.chapter===c.number);
  const owned=Object.keys(nodes).filter(n=>nodes[n].chapter===c.number);
  const declarations=owned.length?'<details><summary>@@decls@@ ('+owned.length+')</summary><ul>'+
    owned.map(n=>'<li><a href="'+sourceLink(n)+'">'+esc(nodes[n].title)+'</a></li>').join('')+'</ul></details>':'';
  return homeLink+'<p class="folio">@@chapterPrefix@@'+c.number+'@@chapterSuffix@@'+esc(contents.find(p=>p.chapters.includes(c)).part)+'</p><h1>'+esc(c.title)+'</h1><p class="lead">'+esc(c.summary)+'</p>'+
    atlasThumbnail(c.number)+
    '<a class="more chapter-proofs" href="'+chapterGraphLink(c.number)+'">@@seeGraph@@ →</a>'+chapterSections(c)+(c.number===3?'<p>@@sectionIntro@@</p>':'')+questionLinks(qs)+declarations+
    (c.number===3?'<div class="paths"><a href="#example">@@example@@ →</a></div>':'');
}
function sourceCode(d) {
  return '<pre tabindex="0"><code>'+esc(d.source).replace(/\b(theorem|def|by|private|have|exact|intro|apply|induction|fun|omega)\b/g,"<b>$1</b>")+'</code></pre>';
}
function codeBlock(name, mapBase) {
  const d = nodes[name];
  const locate=mapBase?'<a class="locate-star" href="'+mapBase+encodeURIComponent(name)+'">@@locateStar@@ ↗</a>':'';
  return '<section class="decl"><h3>'+esc(leaf(name))+'</h3><p>'+esc(d.note)+'</p><div class="codehead"><span>'+esc(d.path)+
    ' · L'+d.line+'</span><a class="code-license" href="../LICENSE">Apache-2.0</a>'+locate+
    '<a href="'+graphLink(name)+'">@@depsLink@@ ↗</a></div>'+sourceCode(d)+'</section>';
}
function readingTable(table) {
  if (!table) return "";
  const cells = (tag, row) => "<tr>" + row.map(x => "<"+tag+">"+inlineLinks(x)+"</"+tag+">").join("") + "</tr>";
  return "<table><thead>"+cells("th",table.headers)+"</thead><tbody>"+table.rows.map(row => cells("td",row)).join("")+"</tbody></table><p>"+esc(table.caption)+"</p>";
}
function reading(q) {
  const result = q.steps.findLast(name => nodes[name].kind === "theorem") || q.steps.at(-1);
  const base='#stars/chapter/'+q.chapter+'/';
  return '<a class="up" href="#chapter/'+q.chapter+'">← '+esc(chapters.find(c=>c.number===q.chapter).title)+'</a><p class="folio">'+esc(q.section)+'</p><h1>'+esc(q.title)+'</h1><p class="lead">'+esc(q.intro)+'</p>'+
    readingTable(q.table)+atlasThumbnail(q.chapter,q.steps.at(-1))+q.steps.map(n=>codeBlock(n,base)).join('')+
    '<div class="paths"><a href="#questions">@@other@@ →</a><a href="'+graphLink(result)+'">@@exploreGraph@@ →</a></div>';
}
function example() {
  const rows=[[1,9,6,4,1,4],[2,"—",9,6,4,3],[3,"—","—",9,6,2],[4,"—","—","—",9,1],[5,"—","—","—","—",0]];
  return '<a class="up" href="#chapter/3">← @@ch3@@</a><h1>@@trace@@</h1><p>@@traceLead@@</p>'+
    '<table><thead><tr>'+['@@round@@','@@node@@9','@@node@@6','@@node@@4','@@node@@1','@@count@@'].map(x=>'<th>'+x+'</th>').join('')+'</tr></thead><tbody>'+
    rows.map(r=>'<tr>'+r.map(x=>'<td>'+x+'</td>').join('')+'</tr>').join('')+'</tbody></table><p>@@traceEnd@@</p>'+
    '<div class="paths"><a href="#read/election">@@why9@@ →</a><a href="#read/cost">@@why10@@ →</a></div>';
}
const viewOptions=new URLSearchParams(location.search);
let direction=viewOptions.get("direction")==="users"?"users":"refs", showDefs=viewOptions.get("definitions")==="1";
function kindLabel(kind) {
  return kind==="theorem"?"@@theorem@@":kind==="inductive"?"@@declType@@":"@@definition@@";
}
function proofDirectory(chapter) {
  const back = chapter ? '<a class="up" href="#graph">← @@allProofs@@</a>' : homeLink;
  const heading = chapter ? '@@chapterPrefix@@'+chapter.number+' · '+esc(chapter.title) : '@@explore@@';
  return back+'<h1>'+heading+'</h1>'+
    '<input id="proof-search" type="search" aria-label="@@proofSearch@@" placeholder="@@proofSearch@@">'+
    '<div id="proof-results"></div>';
}

function proofResults(chapter, query) {
  const terms = query.trim().toLowerCase().split(/\s+/);
  if (!chapter && !query.trim()) {
    return '<div class="atlas">'+contents.map(part =>
      '<section><h3>'+esc(part.part)+'</h3>'+part.chapters.map(c =>
        '<a class="chapter active" href="'+chapterGraphLink(c.number)+'"><span>'+
        String(c.number).padStart(2,"0")+'</span>'+esc(c.title)+
        '<em>'+proofsByChapter.get(c.number).length+' @@proofs@@</em></a>'
      ).join("")+'</section>'
    ).join("")+'</div>';
  }
  const results = (chapter ? [chapter] : chapters).map(c => {
    const matches = proofsByChapter.get(c.number).filter(name => {
      const text = (nodes[name].title+" "+name+" "+nodes[name].note).toLowerCase();
      return terms.every(term => text.includes(term));
    });
    if (!matches.length) return "";
    const heading = chapter ? "" : '<h2><a href="'+chapterGraphLink(c.number)+'">'+
      '@@chapterPrefix@@'+c.number+' · '+esc(c.title)+'</a></h2>';
    return heading+matches.map(name =>
      '<a class="proof-result" href="'+graphLink(name)+'"><strong>'+esc(nodes[name].title)+
      '</strong><code>'+esc(name)+'</code></a>'
    ).join("");
  }).join("");
  return results || '<p role="status">@@noProofs@@</p>';
}

function graph(trail) {
  const name=trail.at(-1), d=nodes[name];
  const neighbors=direction==="refs" ? d.refs : Object.keys(nodes).filter(n=>nodes[n].refs.includes(name));
  const displayed=neighbors.filter(n=>showDefs || nodes[n].kind==="theorem");
  const trailHref=path=>"#graph/"+path.map(encodeURIComponent).join("/");
  const nextPath=n=>trail.includes(n)?trail.slice(0,trail.indexOf(n)+1):[...trail,n];
  const nodeTitle=n=>esc(nodes[n].title);
  return '<p class="folio">@@chapterPrefix@@'+d.chapter+'@@chapterSuffix@@@@proofNav@@</p><h1>@@graph@@</h1>'+
    '<p>@@descGraph@@</p>'+
    '<nav class="paths"><a href="#graph">@@allProofs@@</a><a href="'+chapterGraphLink(d.chapter)+'">'+
    '@@chapterPrefix@@'+d.chapter+' · @@proofs@@</a><a href="#stars/chapter/'+d.chapter+'/'+encodeURIComponent(name)+'">@@sky@@ ↗</a></nav>'+
    '<section class="explorer"><nav class="crumb" aria-label="@@trail@@">'+trail.map((n,i)=>'<a href="'+trailHref(trail.slice(0,i+1))+'">'+esc(leaf(n))+'</a>').join('<span>›</span>')+'</nav>'+
    '<div class="switches"><button id="deps" aria-pressed="'+(direction==="refs")+'">@@deps@@</button><button id="uses" aria-pressed="'+(direction==="users")+'">@@uses@@</button>'+
    '<label><input type="checkbox" id="defs" '+(showDefs?'checked':'')+'> @@showDefs@@</label></div>'+
    '<div class="canvas"><svg aria-hidden="true" class="wires"></svg><div class="focus graphnode"><small>@@current@@'+kindLabel(d.kind)+'</small><strong>'+nodeTitle(name)+'</strong><code>'+esc(leaf(name))+'</code></div>'+
    '<div class="neighbors">'+displayed.map(n=>'<a class="graphnode target" href="'+trailHref(nextPath(n))+'"><small>'+kindLabel(nodes[n].kind)+'</small><strong>'+nodeTitle(n)+'</strong><code>'+esc(leaf(n))+'</code></a>').join('')+
    (displayed.length?'':'<p class="empty">'+(neighbors.length?'@@defsOnly@@':'@@noEdges@@')+'</p>')+'</div></div></section>'+
    '<div class="caption"><div><small>@@selected@@</small><p>'+esc(d.note)+'</p></div><a class="more" href="'+sourceLink(name)+'">@@readLean@@ →</a></div>';
}
// Lay out curves from the rendered cards so wrapping, zoom and mobile changes stay aligned.
function drawWires() {
  const canvas=main.querySelector(".canvas");
  if(!canvas)return;
  const svg=canvas.querySelector("svg"), box=canvas.getBoundingClientRect();
  const parent=canvas.querySelector(".focus").getBoundingClientRect(), mobile=innerWidth<=650;
  const paths=[...canvas.querySelectorAll(".target")].map(node=>{
    const r=node.getBoundingClientRect();
    const x=(mobile?parent.left+16:parent.right)-box.left, y=(mobile?parent.bottom:parent.top+parent.height/2)-box.top;
    const ex=r.left-box.left-2, ey=r.top+r.height/2-box.top;
    const mid=x+(ex-x)/2;
    const path=mobile?'M '+x+' '+y+' V '+ey+' H '+ex:'M '+x+' '+y+' C '+mid+' '+y+' '+mid+' '+ey+' '+ex+' '+ey;
    return '<path d="'+path+'" '+(direction==="refs"?'marker-end="url(#arrow)"':'marker-start="url(#arrow)"')+'/>';
  });
  svg.innerHTML='<defs><marker id="arrow" markerWidth="7" markerHeight="7" refX="5" refY="3" orient="auto-start-reverse"><path class="arrow" d="M0,0 L6,3 L0,6 Z"/></marker></defs>'+paths.join('');
}
let observer;
function route() {
  const atlasScroll = main.querySelector(".sky-groups")?.scrollTop || 0;
  let [page,...args]=location.hash.slice(1).split("/").map(decodeURIComponent);
  let html;
  const question=page==="read" && questions.find(q=>q.id===args[0]);
  // Old inline-map bookmarks now open the corresponding declaration on the full map.
  if(args[1]==="map" && Object.hasOwn(nodes,args[2]) && (question || page==="chapter")){
    location.replace("#stars/chapter/"+(question?question.chapter:args[0])+"/"+encodeURIComponent(args[2]));
    return;
  }
  const origin=page==="stars" && args[0]==="chapter" && chapters.find(c=>String(c.number)===args[1]);
  const [requested,zone]=origin?args.slice(2):args;
  const entry=origin && Object.keys(nodes).find(n=>nodes[n].chapter===origin.number && book.stars.paths[n].length===1);
  const firstOwned=origin && Object.keys(nodes).find(n=>nodes[n].chapter===origin.number);
  const sector=origin && book.stars.groups.find(g=>g.chapter===origin.number && (g.id===zone || leaf(g.id)===zone))?.id;
  const moduleEntry=sector && Object.keys(nodes).find(n=>nodes[n].module===sector);
  const star=Object.hasOwn(nodes,requested)?requested:(moduleEntry||entry||firstOwned||book.stars.default);
  const graphChapter = page==="graph" && args[0]==="chapter" && chapters.find(c=>String(c.number)===args[1]);
  if(page==="stars")html=starsView(star,sector,origin);
  else if(page==="graph") {
    const trail=args.filter(n=>Object.hasOwn(nodes,n));
    html=trail.length ? graph(trail) : proofDirectory(graphChapter);
  } else if(page==="rights")html=homeLink+document.getElementById("notice").innerHTML;
  else if(page==="notes")html=homeLink+document.getElementById("reading-notes").innerHTML;
  else if(page==="questions")html=questionPage();
  else if(page==="example")html=example();
  else if(page==="chapter" && chapters.some(c=>c.number===Number(args[0])))html=chapter(chapters.find(c=>c.number===Number(args[0])));
  else if(question)html=reading(question);
  else if(page==="source" && Object.hasOwn(nodes,args[0]))html='<a class="up" href="#index">← @@index@@</a><h1>@@source@@</h1>'+codeBlock(args[0]);
  else if(page==="index")html=homeLink+'<h1>@@decls@@</h1><ul>'+Object.keys(nodes).map(n=>'<li><a href="'+sourceLink(n)+'">'+esc(n)+'</a></li>').join('')+'</ul>';
  else html=home();
  main.innerHTML=html;
  document.title=main.querySelector("h1").textContent+" · Distributed Algorithms in Lean";
  if(observer)observer.disconnect();
  if(page==="stars"){
    focusStars(star,sector,origin?origin.number:null);
    restoreAtlasScroll(atlasScroll);
  }
  const search = document.getElementById("proof-search");
  if(search) {
    const results = document.getElementById("proof-results");
    const update = () => { results.innerHTML = proofResults(graphChapter, search.value); };
    search.addEventListener("input", update);
    update();
  } else if(page==="graph"){
    function configure(id,fn){document.getElementById(id).onclick=()=>{fn();route();document.getElementById(id).focus({preventScroll:true});};}
    configure("deps",()=>direction="refs");configure("uses",()=>direction="users");configure("defs",()=>showDefs=!showDefs);
    observer=new ResizeObserver(drawWires);observer.observe(main.querySelector(".canvas"));drawWires();
  }
  if(page==="contents")main.querySelector(".section-head").scrollIntoView();
  if(page==="chapter" && args[1]==="section" && /^\d+$/.test(args[2] || ""))
    document.getElementById("section-"+args[0]+"-"+args[2])?.scrollIntoView();
}
addEventListener("hashchange",event=>{
  const withinAtlas=[event.oldURL,event.newURL].every(u=>new URL(u).hash.split("/")[0]==="#stars");
  if(!withinAtlas)window.scrollTo(0,0);
  route();
  const selected=withinAtlas && main.querySelector('.sky-group[aria-pressed=true]');
  (selected||main).focus({preventScroll:true});
});
route();
