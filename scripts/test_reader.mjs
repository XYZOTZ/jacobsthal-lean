import assert from "node:assert/strict"
import { mkdir } from "node:fs/promises"
import { resolve } from "node:path"
import { pathToFileURL } from "node:url"
import { chromium } from "playwright"

const out = resolve(".local/reader-tests")
await mkdir(out, {recursive:true})
const target = pathToFileURL(resolve(process.argv[2] ?? "docs/定理索引.html")).href
const browser = await chromium.launch({ channel:"chrome", headless:true })
try {
  for (const [width,height] of [[1440,960],[1024,768],[768,1024],[390,844],[320,640]]) {
    const page = await browser.newPage({offline:true,viewport:{width,height},locale:"zh-CN"})
    const errors = []
    const remote = []
    page.on("pageerror", e => {errors.push(e.message); console.error(e.message)})
    page.on("request", r => {if (/^https?:/.test(r.url())) remote.push(r.url())})
    page.setDefaultTimeout(10000)
    const fit = async () => {
      const dims = await page.evaluate(()=>[document.documentElement.scrollWidth, innerWidth])
      const fitFormula = await page.locator(".formula").evaluate(el => el.scrollWidth <= el.clientWidth)
      assert(fitFormula, "公式超过栏宽 " + width)
      assert(dims[0] <= dims[1], "页面宽度超过视口 " + dims.join("/"))
    }
    await page.goto(target)
    await page.locator("#workspace").waitFor()
    assert.equal(await page.locator("#name").textContent(),"JacobsthalResearch.Paper.all_integer_intervals")
    assert.match(await page.locator("#statement").textContent(),/3507.*20000/)
    assert.match(await page.locator("#statement").textContent(),/ℤ/)
    assert.match(await page.locator("#axioms").textContent(),/Quot.sound/)
    await fit()
    await page.screenshot({path:resolve(out,"index-"+width+".png")})
    await page.locator("#query").fill("200")
    await page.locator("a.result").filter({hasText:"参考多项式与真实计数"}).click()
    await page.getByText("JacobsthalResearch.Paper.lemma200",{exact:true}).first().waitFor()
    assert.match(await page.locator("#statement").textContent(),/liminf/)
    await page.locator("#source summary").click()
    assert.match(await page.locator("#snippet").textContent(),/theorem lemma200/)
    await page.locator("#context").click()
    assert.match(await page.locator("#snippet").textContent(),/theorem count_eq/)
    await fit()
    await page.locator("#context").click()
    await page.locator("#source summary").click()
    await page.locator("#in a").first().click()
    await page.waitForFunction(()=>document.querySelector("#name").textContent!=="JacobsthalResearch.Paper.lemma200")
    await page.goBack()
    await page.waitForFunction(()=>document.querySelector("#name").textContent==="JacobsthalResearch.Paper.lemma200")
    await page.locator("#query").fill("oriented_stopped_bound")
    await page.locator("#query").press("Enter")
    await page.waitForFunction(()=>document.querySelector("#name").textContent.endsWith("oriented_stopped_bound"))
    await page.locator("#route summary").click()
    assert(await page.locator("#route ol li").count() >= 2)
    await fit()
    await page.locator("#focus").click()
    await page.locator("a.result").filter({hasText:"唯一最优的固定分界"}).click()
    await page.waitForFunction(()=>document.querySelector("#name").textContent.endsWith("Precision.maximizer"))
    assert.match(await page.locator("#statement").textContent(),/2\.1753503255662/)
    await fit()
    await page.screenshot({path:resolve(out,"peak-"+width+".png")})
    await page.locator("#query").fill("Moving.lemma200_interval")
    await page.locator("#query").press("Enter")
    await page.waitForFunction(()=>document.querySelector("#name").textContent.endsWith("Moving.lemma200_interval"))
    assert.match(await page.locator("#statement").textContent(), /1 ?\/ ?100/)
    await fit()
    await page.locator("#all").click()
    assert.equal(await page.locator("#results a").count(),60)
    await page.locator("#more").click()
    assert.equal(await page.locator("#results a").count(),120)
    await fit()
    assert.deepEqual(errors,[])
    assert.deepEqual(remote,[])
    console.log(width, "页面、搜索、命题、公理、源码、前后依赖与历史记录检查通过，无网络请求。")
    await page.close()
  }
} finally {
  await browser.close()
}
