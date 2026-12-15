const byId = id => document.getElementById(id)
const el = (name, text, cls) => {
  const node = document.createElement(name)
  if (text !== undefined) node.textContent = text
  if (cls) node.className = cls
  return node
}
const fmt = n => n.toLocaleString("zh-CN")
const compressed = Uint8Array.from(atob(byId("payload").textContent), c => c.charCodeAt(0))
const bytes = new Blob([compressed]).stream().pipeThrough(new DecompressionStream("gzip"))
const {sections, files, rows, pin, license, toolchain} = await new Response(bytes).json()
byId("payload").remove()
const names = new Map(rows.map((r, i) => [r[0], i]))
const entries = new Map()
for (const section of sections) for (const entry of section.entries) {
  entries.set(entry.id, {...entry, section:section.section})
}
const home = sections[0].entries[0].id
const parents = rows.map(() => [])
for (const [i,row] of rows.entries()) for (const j of row[7]) parents[j].push(i)
const heading = i => rows[i][0].split(".").at(-1)
const kinds = {theorem:"定理", definition:"定义", inductive:"归纳类型", constructor:"构造函数",
  recursor:"递归器", opaque:"不透明声明", quotient:"商类型"}
const titles = i => entries.get(i)?.title || heading(i)
const short = s => s.replace(/^JacobsthalResearch\./,"").replace(/^OAI\.Erdos970\.(NumberTheoryLean\.)?/,"")
const searchText = rows.map(([n,m,k],i) => {
  const entry = entries.get(i)
  const extra = entry ? [entry.title,entry.ref,entry.summary,entry.section].join(" ") : ""
  return [n, files[m][0], files[m][2], kinds[k], extra].join(" ").toLowerCase()
})
const order = [...entries.keys(), ...rows.keys()].filter((id,i) => i < entries.size || !entries.has(id))
const main = new Set([...entries.keys()])
const jump = i => "#" + encodeURIComponent(rows[i][0])
const readId = () => names.get(decodeURIComponent(location.hash.slice(1))) ?? home
const label = (i, cls) => {
  const a = el("a", undefined, cls)
  a.href = jump(i)
  a.title = rows[i][0]
  a.dataset.id = i
  return a
}
let current = readId()
let focusOnly = entries.has(current)
let limit = 60
let full = false
function showList() {
  byId("focus").setAttribute("aria-pressed", focusOnly)
  byId("all").setAttribute("aria-pressed", !focusOnly)
  const query = byId("query").value.toLowerCase().trim().split(/\s+/)
  const matches = (focusOnly ? [...main] : order).filter(i => query.every(q => searchText[i].includes(q)))
  byId("count").textContent = fmt(matches.length) + " 项"
  const root = byId("results")
  const content = document.createDocumentFragment()
  let group = ""
  for (const i of matches.slice(0,limit)) {
    const entry = entries.get(i)
    const title = entry?.section || "其他声明"
    if (title !== group) {
      group = title
      content.append(el("h3", title))
    }
    const a = label(i,"result")
    if (entry) {
      a.append(el("span",entry.ref,"ref"), el("span",entry.title))
    } else {
      a.classList.add("normal")
      a.append(el("span",heading(i)), el("small",short(rows[i][0])))
    }
    if (i === current) {
      a.classList.add("selected")
      a.setAttribute("aria-current","page")
    }
    content.append(a)
  }
  if (matches.length > limit) {
    const b = el("button","再显示 " + Math.min(60,matches.length-limit) + " 项")
    b.id = "more"
    b.addEventListener("click",()=>{ limit += 60; showList() })
    content.append(b)
  }
  if (matches.length === 0) content.append(el("p","没有匹配的条目。可以搜索公式编号或 Lean 名称。","empty"))
  root.replaceChildren(content)
}
function showRelations(key, ids) {
  const area = byId(key)
  byId(key+"Count").textContent = fmt(ids.length)
  area.replaceChildren()
  if (!ids.length) {
    area.append(el("p","在索引范围内没有其他声明。","empty"))
    return
  }
  const rank = i => main.has(i) ? 0 : rows[i][8] ? 4 : rows[i][0].startsWith("JacobsthalResearch.") ? 1 : rows[i][2] === "theorem" ? 2 : 3
  const list = ids.slice().sort((a,b)=>rank(a)-rank(b) || a-b)
  let showed = 0
  function more() {
    const part = list.slice(showed,showed+12)
    const block = document.createDocumentFragment()
    for (const i of part) {
      const entry = entries.get(i)
      const a = label(i,"rel")
      if (entry) a.append(el("span",entry.title))
      a.append(el("code",short(rows[i][0]),entry ? "" : "plain"))
      block.append(a)
    }
    showed += part.length
    area.append(block)
    if (showed < list.length) {
      const btn = el("button","再显示 " + Math.min(12,list.length-showed) + " 项","morelink")
      btn.onclick = () => { btn.remove(); more() }
      area.append(btn)
    }
  }
  more()
}
function routeTo(end) {
  const path = new Map()
  const queue = [...new Set([home,
    names.get("JacobsthalResearch.Paper.sieve_and_jacobsthal"),
    names.get("JacobsthalResearch.Paper.h_littleO_refined"),
    names.get("JacobsthalResearch.Distance.theorem201"),
    names.get("JacobsthalResearch.Interval.primes_in_progression"),
    names.get("JacobsthalResearch.Interval.diameter_admissible"),
    names.get("JacobsthalResearch.Paper.arbitrary_prime_cover")])]
  for (const n of queue) path.set(n,null)
  for(let j=0; j<queue.length && !path.has(end); j++) {
    const n = queue[j]
    for(const d of rows[n][7]) if(!path.has(d)) {path.set(d,n); queue.push(d)}
  }
  const output = []
  if(path.has(end)) for(let n=end; n!==null; n=path.get(n)) output.unshift(n)
  return output
}
function showRoute(id) {
  const wrap = byId("route")
  wrap.replaceChildren()
  const steps = routeTo(id)
  if (steps.length <= 1) return
  const box = el("details")
  box.append(el("summary","从「" + titles(steps[0]) + "」到这里的依赖路径，共 " + (steps.length-1) + " 步"))
  const list = el("ol")
  for (const n of steps) {
    const a = label(n,"")
    a.textContent = titles(n)
    const item = el("li")
    item.append(a)
    list.append(item)
  }
  box.append(list)
  wrap.append(box)
}
const snippet = (row) => files[row[1]][3].split("\n").slice(row[3]-1,row[4]).join("\n")
function showCode() {
  const row = rows[current]
  const all = files[row[1]][3].split("\n")
  const start = full || !row[3] ? 1 : row[3]
  const end = full || !row[3] ? all.length : row[4]
  const fragment = document.createDocumentFragment()
  let selected
  for (let n=start; n<=end && n<=all.length; n++) {
    const line = el("span",all[n-1] || " ")
    line.dataset.n = n
    if (full && n>=row[3] && n<=row[4]) {
      line.className = "picked"
      selected ??= line
    }
    fragment.append(line)
  }
  const code = byId("snippet")
  code.replaceChildren(fragment)
  code.scrollTop = selected ? selected.offsetTop-code.offsetTop-28 : 0
  byId("context").hidden = !row[3]
  byId("context").textContent = full ? "只显示当前声明" : "显示完整模块"
}
function showCurrent() {
  const r = rows[current]
  const entry = entries.get(current)
  const file = files[r[1]]
  const auto = !r[3]
  byId("kind").textContent = kinds[r[2]] || r[2]
  byId("origin").textContent = file[2]
  byId("part").hidden = !entry
  if(entry) byId("part").textContent = entry.section + " · " + entry.ref
  byId("title").textContent = titles(current)
  byId("title").className = entry ? "" : "mono"
  byId("intro").hidden = !entry && !auto
  byId("intro").textContent = entry?.summary || (auto ? "Lean 没有记录这条声明的独立行号。下方可以查看所属模块的完整源码。" : "")
  byId("name").textContent = r[0]
  byId("copy").textContent = "复制名称"
  const declaration = entry?.statement !== undefined ? rows[entry.statement] : r
  const excerpt = (declaration[2] === "definition" || !declaration[5]) && declaration[3]>0
  byId("statelabel").textContent = excerpt ? (declaration !== r ? "命题的独立定义" : "源码中的声明") : "Lean 核验的类型"
  byId("statement").textContent = excerpt ? snippet(declaration) :
    declaration[5] || "内部声明的类型未单独展示，可在模块源码中查阅相关定义。"
  const loc = row => files[row[1]][1].split("/").at(-1) + (row[3] ? " · 第 " + row[3] + " 行" : "")
  byId("where").textContent = loc(declaration)
  byId("axioms").textContent = r[6].length ? r[6].join("  ·  ") : "不依赖公理"
  byId("filename").textContent = file[1] + (r[3] ? "  " + r[3] + "–" + r[4] : "")
  byId("source").open = false
  full = false
  showCode()
  showRoute(current)
  showRelations("in",r[7])
  showRelations("out",parents[current])
  document.title = titles(current) + " · Jacobsthal 证明索引"
  showList()
}
function resetList(which) {
  focusOnly = which
  byId("query").value = ""
  limit = 60
  showList()
  byId("results").scrollTop = 0
}
byId("focus").onclick = () => resetList(true)
byId("all").onclick = () => resetList(false)
byId("context").onclick = () => {full = !full;showCode()}
byId("query").oninput = () => {
  focusOnly = !byId("query").value.trim()
  limit = 60
  showList()
  byId("results").scrollTop = 0
}
byId("query").onkeydown = e => {
  if (e.key === "Enter") byId("results").querySelector("a")?.click()
}
byId("copy").onclick = async () => {
  await navigator.clipboard.writeText(rows[current][0])
  byId("copy").textContent = "已复制"
}
byId("back").onclick = () => {
  byId("query").focus({preventScroll:true})
  byId("workspace").scrollIntoView()
}
function position() {
  const result = byId("results")
  const chosen = result.querySelector(".selected")
  if(chosen) {
    const delta = chosen.getBoundingClientRect().top - result.getBoundingClientRect().top
    if(delta<0 || delta+chosen.offsetHeight>result.clientHeight) result.scrollTop += delta-result.clientHeight/3
  }
  const article = byId("reader")
  article.focus({preventScroll:true})
  if (matchMedia("(max-width:52rem)").matches || article.getBoundingClientRect().top<0)
    article.scrollIntoView({block:"start"})
}
document.addEventListener("click",e=>{
  const a = e.target.closest("a[data-id]")
  if (a && Number(a.dataset.id) === current && !e.ctrlKey && !e.metaKey) {
    e.preventDefault()
    position()
  }
})
window.addEventListener("hashchange",()=>{
  current = readId()
  showCurrent()
  position()
})
const publicCount = rows.filter(r=>!r[8]).length
byId("summary").textContent = fmt(rows.length) + " 项声明 · " + fmt(publicCount) + " 项公开类型 · " + files.length + " 份源码"
byId("about").textContent = "左侧可查询 " + fmt(rows.length) + " 项声明，包括自动生成的辅助项。公开类型与源码行号由 Lean 提供。全文共 " + files.length + " 份含声明的工程源码，已嵌入本文件。"
byId("versions").textContent = "研究快照 " + pin.manuscript.commit + "  ·  OpenAI " + pin.openai.commit + "  ·  " + toolchain
byId("license").textContent = license
byId("workspace").hidden = false
byId("loadmsg").hidden = true
showCurrent()
if(location.hash) position()
