"use strict";
const $ = id => document.getElementById(id);
const {nodes, ids, names, notes} = JSON.parse($("data").textContent);
const romans = ["", "I", "II", "III", "IV", "V"];
const books = ["", "God", "Mind", "Affects", "Bondage", "Freedom"];
const label = k => romans[k[0]] + k.slice(1);
const primary = new Set(ids);
const shortcuts = [
  ["Sharing one attribute forces agreement on all attributes", "One shared attribute fixes the whole list", "1.5"],
  ["Equal attributes leave no difference in modifications", "The attributes fix the modifications", "1.5"],
  ["Something exists with its substantial bearer", "Something exists with its bearer", "1.11"],
  ["Any two attributes have a common substantial bearer", "Every pair has a common bearer", "1.14"],
  ["The substance occurs in at least one state", "This substance occurs in some state", "1.11"],
  ["Attributes and modifications jointly determine identity within the class being compared", "Together they determine identity"],
  ["Each substance has an attribute", "Every substance has an attribute"],
  ["There are infinitely many distinct attributes", "Infinitely many attributes exist"],
  ["Each existing substance owes its existence to its essence or to a distinct cause", "Each existing substance has a reason"],
  ["I.A7 · Conceivable absence excludes existence from essence", "Conceivable absence rules out essential existence"],
  ["I.A4 · Understanding an effect involves its cause", "Understanding an effect involves its cause"]
].map(([name, short, target]) => {
  const id = names.indexOf(name);
  if (id < 0) throw Error("Unknown assumption " + name);
  return {id, short, target};
});
const keyGroups = [["I.5 · Identity", [0,1,5]], ["I.14 · One substance", [2,3,6,7]],
                   ["Existence and cause", [4,8,9,10]]];
const shortcut = new Map(shortcuts.map(a => [a.id,a.short]));
// Compute the free premises of each branch before its users. For a diagram
// edge, skip intermediate readings and stop at the first primary input.
for (const k of Object.keys(nodes)) {
  const n = nodes[k];
  n.free = new Set(n.own);
  n.parents = new Set();
  for (const p of n.inputs) {
    for (const a of nodes[p].free) n.free.add(a);
    for (const i of primary.has(p) ? [p] : nodes[p].parents) n.parents.add(i);
  }
  for (const a of Object.keys(n.supply || {})) n.free.delete(Number(a));
}
const off = new Set();
const counting = {"1.5":"1.5n","1.14":"1.14n"};
let scope = 1, selected = "1.14", shown, counts, premises, edges, coords, radius;
const missing = k => [...off].filter(a => nodes[k].free.has(a));
const blocked = k => missing(k).length > 0;
const status = k => blocked(k) ? "Blocked" : "Available";
function el(tag, text, cls) {
  const e = document.createElement(tag);
  if (text !== undefined) e.textContent = text;
  if (cls) e.className = cls;
  return e;
}
function tag(text, ok) {
  return el("span", text, "badge " + (ok ? "ok":"bad"));
}
function choose(k) {
  selected = k;
  if ($("filter").value === "selected") $("list").scrollTop = 0;
  render(true);
}
function chip(k) {
  const b = el("button", label(k), blocked(k) ? "bad":"ok");
  b.title = nodes[k].title;
  b.setAttribute("aria-label", label(k)+" · "+nodes[k].title);
  b.onclick = () => choose(k);
  return b;
}
function setScope(next) {
  scope = next;
  shown = ids.filter(k => +k[0] <= scope);
  if (!shown.includes(selected)) selected = "1.14";
  counts = names.map(() => 0);
  edges = [];
  for (const k of shown) {
    for (const a of nodes[k].free) counts[a]++;
    for (const p of nodes[k].parents) edges.push([p,k]);
  }
  premises = names.map((_,i)=>i).filter(i=>counts[i]).sort((a,b)=>counts[b]-counts[a] || a-b);
  $("jump").replaceChildren(...shown.map(k => new Option(label(k)+" · "+nodes[k].title,k)));
  for (const b of document.querySelectorAll("[data-scope]"))
    b.setAttribute("aria-pressed", +b.dataset.scope === scope);
  $("list").scrollTop = 0;
  render(true);
}
function toggle(a) {
  if (off.has(a)) off.delete(a); else off.add(a);
  render(false);
}
function switchFor(a, short=false) {
  const row = el("label",undefined,"choice");
  const box = el("input");
  box.type = "checkbox";
  box.setAttribute("role","switch");
  box.setAttribute("aria-label", names[a]);
  box.dataset.premise = a;
  box.checked = !off.has(a);
  box.onchange = () => toggle(a);
  row.title = names[a]+" · "+counts[a]+" primary routes in this scope";
  row.append(box,el("span",short ? shortcut.get(a) : names[a]));
  if (short || $("filter").value === "all") row.append(el("small",String(counts[a])));
  return row;
}
function list() {
  const pane = $("list"), query = $("search").value.toLowerCase().trim();
  const mode = $("filter").value, prev = pane.scrollTop;
  const items = document.createDocumentFragment();
  if (!query && mode === "key") {
    for (const [title,keys] of keyGroups) {
      items.append(el("div",title,"section"));
      for (const key of keys) items.append(switchFor(shortcuts[key].id,true));
    }
  } else {
    const array = query ? premises.filter(i => (names[i]+" "+(shortcut.get(i)||"")).toLowerCase().includes(query))
      : mode === "selected" ? [...nodes[selected].free].sort((a,b)=>Number(off.has(b))-Number(off.has(a)))
      : mode === "off" ? [...off] : premises;
    const heading = query ? "Matches" : mode==="selected" ? label(selected)+" · Required" :
      mode==="off" ? "Off across all scopes" : "By number of routes";
    items.append(el("div",heading+" · "+array.length,"section"));
    if (!array.length) items.append(el("p",query ? "No match in this scope." : "No premises switched off."));
    for (const i of array) items.append(switchFor(i));
  }
  pane.replaceChildren(items);
  pane.scrollTop=prev;
}
function filter(mode) {
  $("filter").value = mode;
  $("search").value = "";
  $("list").scrollTop = 0;
  list();
}
function summary() {
  const lost = shown.filter(blocked).length;
  const bar = el("span",undefined,"bar");
  const fill = el("i");
  fill.style.width = (lost*100/shown.length)+"%";
  bar.append(fill);
  const stat = (num,text,cls) => {
    const e = el("span",undefined,cls);
    e.append(el("b",String(num)),document.createTextNode(text));
    return e;
  };
  $("summary").replaceChildren(stat(shown.length-lost,"available","ok"),stat(lost,"blocked","bad"),bar,stat(shown.length,"total"));
  $("parts").replaceChildren();
  if (scope>1) for (let i=1;i<=scope;i++) {
    const part=shown.filter(k=>+k[0]===i);
    const affected=part.filter(blocked).length;
    const b=el("button",romans[i]+" · "+affected+"/"+part.length,affected?"bad":"ok");
    b.title=books[i]+" · "+affected+" of "+part.length+" blocked. Jump to part "+romans[i];
    b.setAttribute("aria-label",b.title);
    b.style.setProperty("--amount",(affected*100/part.length)+"%");
    b.onclick=()=>{
      choose(part.find(blocked) || part[0]);
      $("map").scrollTop=coords.get(part[0])[1]-72;
    };
    $("parts").append(b);
  }
  $("clear").textContent = "Off · "+off.size;
  $("filter").options[3].text = "All "+premises.length+" premises";
  $("search").placeholder = "Search "+premises.length+" premises…";
  for (const b of document.querySelectorAll("[data-case]"))
    b.setAttribute("aria-pressed",off.size===1 && off.has(shortcuts[b.dataset.case].id));
}
function pathTo(k,a) {
  if (nodes[k].own.includes(a)) return [k];
  const parent = nodes[k].inputs.find(i=>nodes[i].free.has(a));
  return [...pathTo(parent,a),k];
}
function trail(keys) {
  const line=el("div",undefined,"trail");
  keys.forEach((k,i)=>{
    if (i) line.append("→");
    if (primary.has(k)) line.append(chip(k));
    else line.append(el("span",label(k)+" · "+nodes[k].title));
  });
  return line;
}
function detail(heading) {
  const box=el("details");
  box.append(el("summary",heading));
  return box;
}
function inspect() {
  const pane=$("inspect"), k=selected, n=nodes[k], absent=missing(k);
  const head=el("div",undefined,"row");
  head.append(el("h2",label(k)+" · "+n.title),tag(status(k),!absent.length));
  const meta=el("div",undefined,"tags");
  meta.append(el("span",n.layer),el("span",n.free.size+" required"),el("span",n.own.length+" direct"));
  if (n.verdict) meta.append(el("span",n.verdict));
  pane.replaceChildren(head,meta,el("p",n.text,"quote"));
  const needs=el("button","See premises for "+label(k),"link");
  needs.onclick=()=>{filter("selected"); $("filter").focus();};
  pane.append(needs);
  for (const a of [...absent,...[...off].filter(i=>!n.free.has(i))]) {
    const box=el("div",undefined,"note");
    const prefix=absent.includes(a) ? "Missing" : counts[a] ? "Not required here"
      : nodes["1.14n"].free.has(a) ? "Counting premise" : "Outside this scope";
    box.append(el("strong",prefix+" · "+names[a],absent.includes(a)?"bad":"ok"));
    if (absent.includes(a)) {
      const path=pathTo(k,a);
      box.append(el("p",path.length===1?"This reading takes the premise directly.":"One route carrying this premise"),trail(path));
    }
    if ([0,1,5].some(i=>shortcuts[i].id===a))
      box.append(el("p","I.5 · With the other two identity premises retained, distinct substances can still share an attribute. See TwoOfThree.lean."));
    if (n.supply?.[a]) {
      const p=el("p","Supplied here by ");
      p.append(el("code",n.supply[a]));
      box.append(p);
    }
    if (notes[a]) {
      const [grade,proof,note]=notes[a];
      if (note) box.append(el("p",grade+" · "+note));
      if (proof) box.append(el("code",proof));
    }
    const restore=el("button","Restore","link");
    restore.onclick=()=>toggle(a);
    box.append(restore);
    pane.append(box);
  }
  if (counting[k]) {
    const other=counting[k], extra=[...nodes[other].free].filter(a=>!n.free.has(a));
    const alt=detail("Counting argument · "+status(other).toLowerCase()+" with its own premises");
    alt.append(el("p","This route assumes every substance occurs and restricts what a definition can require. Its "+extra.length+" additional premises are listed first. It does not replace the primary route in the totals."));
    const rest=[...nodes[other].free].filter(a=>n.free.has(a));
    for (const a of extra) alt.append(switchFor(a));
    alt.append(el("div","Shared premises","section"));
    for (const a of rest) alt.append(switchFor(a));
    if (absent.length && !blocked(other))
      alt.className="ok-alt";
    pane.append(alt);
  }
  for (const [title,keys] of [["Inputs",[...n.parents]],["Used by",edges.filter(([from])=>from===k).map(e=>e[1])]]) {
    const row=el("div",undefined,"trail");
    row.append(el("strong",title+" · "+keys.length));
    for (const key of keys) row.append(chip(key));
    pane.append(row);
  }
  pane.append(el("p","Blocked means this route lacks support. It does not mean the proposition is false.","legend"));
}
function links() {
  const svg=$("links"), ns="http://www.w3.org/2000/svg";
  svg.replaceChildren();
  const near=new Set();
  const trace=new Set();
  for (const a of missing(selected)) {
    const route=pathTo(selected,a).filter(k=>primary.has(k));
    for (let i=1; i<route.length; i++) trace.add(route[i-1]+"/"+route[i]);
  }
  const paths=["","","",""];
  for (const [a,b] of edges) {
    const tier=trace.has(a+"/"+b) ? 3 : b===selected ? 1 : a===selected ? 2 : 0;
    if (!tier && !$("all").checked) continue;
    if (tier) {near.add(a);near.add(b);}
    const [x,y]=coords.get(a), [u,v]=coords.get(b);
    const r=radius+1, d=u-x;
    // Arcs enter at the top of the target. Cross-row links leave vertically
    // and travel along a gutter so they never cut through another node.
    if (v===y) {
      const lift=r+12+Math.abs(d)/svg.clientWidth*22;
      paths[tier]+=`M${x} ${y-r} C${x} ${y-lift} ${u} ${v-lift} ${u} ${v-r-3} `;
    } else if (Math.abs(v-y) <= 2*radius+42) {
      const sign=Math.sign(v-y), mid=(y+v)/2;
      paths[tier]+=`M${x} ${y+sign*r} C${x} ${mid+sign*11} ${u} ${mid-sign*11} ${u} ${v-sign*(r+3)} `;
    } else {
      const s=Math.sign(v-y);
      const side=(x+u<svg.clientWidth ? 4 : svg.clientWidth-4);
      const top=y+s*(r+9), bottom=v-s*(r+12);
      paths[tier]+=`M${x} ${y+s*r} Q${x} ${top} ${x+(side-x)*.15} ${top} H${side} V${bottom} H${u+(side-u)*.15} Q${u} ${bottom} ${u} ${v-s*(r+3)} `;
    }
  }
  for (const b of document.querySelectorAll(".node")) b.classList.toggle("near",near.has(b.dataset.id));
  for (const [tier,d] of paths.entries()) {
    if (!d) continue;
    const path=document.createElementNS(ns,"path");
    path.setAttribute("d",d);
    path.setAttribute("fill","none");
    path.setAttribute("stroke",tier===3?"var(--bad)":tier?"var(--focus)":"var(--sub)");
    path.setAttribute("stroke-width",tier?"1.6":"0.8");
    path.setAttribute("opacity",tier?"0.95":"0.17");
    if (tier===2) path.setAttribute("stroke-dasharray","4 3");
    svg.append(path);
  }
  for (const [a,b] of edges) {
    const highlighted=trace.has(a+"/"+b);
    if (!highlighted && a!==selected && b!==selected) continue;
    const y=coords.get(a)[1], [u,v]=coords.get(b);
    const sign = v<y ? -1:1;
    const arrow=document.createElementNS(ns,"path");
    arrow.setAttribute("fill",highlighted?"var(--bad)":"var(--focus)");
    arrow.setAttribute("d",`M${u} ${v-sign*(radius+1)} l-3 ${-5*sign} h6 Z`);
    svg.append(arrow);
  }
}
function graph(jump) {
  const map=$("map"), old=map.scrollTop;
  const plane=el("div");
  plane.id="plane";
  const svg=document.createElementNS("http://www.w3.org/2000/svg","svg");
  svg.id="links";
  svg.setAttribute("aria-hidden","true");
  plane.append(svg);
  map.replaceChildren(plane);
  const width=map.clientWidth;
  if (!width) return;
  const cols=width>=640 ? 18 : width>=435 ? 12 : width>=310 ? 9 : width>=252 ? 7 : 6;
  const step=(width-20)/cols;
  radius=Math.min(17,Math.floor((step-7)/2));
  plane.style.setProperty("--diam",radius*2+"px");
  coords=new Map();
  let y=0;
  for (let p=1;p<=scope;p++) {
    const data=shown.filter(k=>+k[0]===p), lost=data.filter(blocked).length;
    const caption=el("div",romans[p]+" · "+books[p],"part");
    caption.append(el("span",lost+" of "+data.length+" blocked",lost?"bad":""));
    caption.style.top=y+"px";
    plane.append(caption);
    y+=72;
    data.forEach((k,i)=>{
      if (i && !(i%cols)) y+=radius*2+40;
      const x=10+step*(.5+i%cols);
      coords.set(k,[x,y]);
      const b=chip(k);
      b.className="node "+(blocked(k)?"bad":"ok");
      b.textContent=k.split(".")[1];
      b.dataset.id=k;
      b.title=label(k)+" · "+nodes[k].title+" · "+status(k);
      b.setAttribute("aria-label",b.title);
      b.setAttribute("aria-pressed",k===selected);
      b.style.left=x+"px";
      b.style.top=y+"px";
      plane.append(b);
    });
    y+=radius+18;
  }
  plane.style.height=y+"px";
  svg.setAttribute("width",width);
  svg.setAttribute("height",y);
  links();
  const cy=coords.get(selected)[1];
  map.scrollTop=jump && (cy<old+radius || cy>old+map.clientHeight-radius) ? cy-map.clientHeight/2 : old;
}
function render(jump=false) {
  const focus=document.activeElement;
  const inList=$("list").contains(focus), inDetail=$("inspect").contains(focus);
  const alt=$("inspect").querySelector("details");
  const keepAlt=alt?.open && !jump;
  $("jump").value=selected;
  summary();
  list();
  inspect();
  if (keepAlt) $("inspect").querySelector("details").open=true;
  graph(jump);
  if (focus?.dataset.id) document.querySelector('.node[aria-pressed="true"]').focus({preventScroll:true});
  if ((inList || inDetail) && focus.dataset.premise)
    (inList ? $("list"):$("inspect")).querySelector('[data-premise="'+focus.dataset.premise+'"]')?.focus({preventScroll:true});
  try { history.replaceState(null,"","#"+[scope,selected,...off].join("/")); } catch {}
}
for (const b of document.querySelectorAll("[data-scope]")) b.onclick=()=>setScope(+b.dataset.scope);
for (const b of document.querySelectorAll("[data-case]")) b.onclick=()=>{
  const {id,target}=shortcuts[b.dataset.case];
  off.clear();off.add(id);
  filter("key");choose(target);
};
$("reset").onclick=()=>{off.clear();filter("key");render();};
$("clear").onclick=()=>filter("off");
$("jump").onchange=e=>choose(e.target.value);
$("filter").onchange=e=>filter(e.target.value);
$("search").oninput=()=>{$("list").scrollTop=0;list();};
$("all").onchange=links;
function loadMap() {
  const [s,id,...args]=location.hash.slice(1).split("/");
  if (primary.has(id)) selected=id;
  off.clear();
  for (const v of args) if (/^\d+$/.test(v) && names[+v]) off.add(+v);
  setScope([1,2,5].includes(+s)?+s:1);
}
window.addEventListener("hashchange",loadMap);
loadMap();
let lastWidth=$("map").clientWidth;
new ResizeObserver(()=>{
  const width=$("map").clientWidth;
  if (width!==lastWidth) {lastWidth=width;graph(true);}
}).observe($("map"));
