const assert = require("node:assert/strict");
const {pathToFileURL} = require("node:url");
const {resolve} = require("node:path");
const {chromium} = require("playwright");

async function test(page) {
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  page.setDefaultTimeout(6000);
  await page.goto(pathToFileURL(resolve(__dirname,"../Assumptions.html")).href);
  const node = id => page.locator('.node[data-id="'+id+'"]');
  const lost = async () => page.locator(".node.bad").count();
  const select = id => page.selectOption("#jump",id);
  const preset = i => page.click('[data-case="'+i+'"]');
  const scope = i => page.click('[data-scope="'+i+'"]');
  const text = () => page.innerText("#inspect");
  assert.equal(await lost(),0);
  await preset(0);
  for (const [s,n,claims,missing] of [[1,36,90,27],[2,85,326,73],[5,259,945,200]]) {
    await scope(s);
    assert.equal(await page.locator(".node").count(), n);
    assert.equal(await page.evaluate(()=>premises.length),claims);
    assert.equal(await lost(),missing);
    assert.match(await text(),/GroundAudit.shared/);
    assert.match(await text(),/Counting argument · blocked/);
  }
  await select("5.23");
  assert.match(await text(),/One route carrying this premise/);
  assert.match(await text(),/V.23 · Eternity/);
  assert.ok(await page.locator('#links path[stroke="var(--bad)"]').count());
  await page.check("#all");
  await page.reload();
  assert.equal(await lost(),200);
  assert.equal(await page.inputValue("#jump"),"5.23");
  await scope(1);
  assert.equal(await page.inputValue("#jump"),"1.14");
  await preset(1);
  assert.match(await text(), /GroundAudit.twins/);
  assert.match(await text(), /Counting argument · available/);
  await page.click("#inspect summary");
  await page.locator("#inspect details input").first().uncheck();
  assert.match(await text(), /Counting argument · blocked/);
  assert.equal(await lost(),27);
  await preset(4);
  assert.equal(await lost(),3);
  assert.match(await text(),/Supplied here by Ethica.Proofs.I.hasBearer/);
  assert.ok(await node("1.7").evaluate(e=>e.classList.contains("bad")));
  assert.ok(!await node("1.11").evaluate(e=>e.classList.contains("bad")));
  await preset(2);
  assert.equal(await lost(),23);
  await preset(3);
  assert.match(await text(), /GroundAudit.separate/);
  await page.click("#reset");
  await page.fill("#search","adding an attribute to a finite description");
  await page.locator("#list input").first().uncheck();
  assert.equal(await lost(),1); // I.29 and the other audited uses require only coverage.
  await page.click("#clear");
  await page.locator("#list input").first().click();
  assert.equal(await lost(),0);
  await page.selectOption("#filter","key");
  const switches=page.locator("#list input");
  await switches.nth(0).uncheck();
  await switches.nth(1).uncheck();
  await switches.nth(0).check();
  assert.equal(await lost(),27);
  await page.click("#reset");
  for (const width of [360,728,1250]) {
    await page.setViewportSize({width,height:800});
    await scope(5);
    assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false);
    await page.locator("#parts button").last().click();
    await node("5.23").click();
    await page.click("#inspect .link");
    assert.equal(await page.locator("#list input").count(),71);
    await page.locator("#list input").first().uncheck();
    assert.match(await text(),/Missing ·/);
    await page.click("#reset");
    assert.equal(await lost(),0);
  }
  assert.deepEqual(errors,[]);
  console.log("Assumption map passed 36, 85 and 259 targets, switches, alternate routes, discharges and narrow screens.");
}

(async()=>{
  const channel=process.env.CHROME_CHANNEL;
  const args=process.platform==="darwin" && channel==="chrome" ? ["--disable-crashpad-for-testing"] : [];
  const browser=await chromium.launch({channel,args});
  try { await test(await browser.newPage()); }
  finally { await browser.close(); }
})().catch(err=>{console.error(err);process.exitCode=1;});
