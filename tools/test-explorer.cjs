const assert = require("node:assert/strict");
const {pathToFileURL} = require("node:url");
const {resolve} = require("node:path");
const {chromium} = require("playwright");

async function check(page) {
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  const url = pathToFileURL(resolve(__dirname, "../Ethica.html")).href;
  const search = async query => {
    await page.fill("#search", query);
    await page.press("#search", "Enter");
  };
  await page.goto(url);
  assert.match(await page.textContent("#modelLayer"), /Unified Core.*explicit hypotheses/);
  const layers = await page.evaluate(() => Object.fromEntries(readings.map(r => [label(r.id),r.layer])));
  assert.ok(Object.values(layers).every(layer =>
    ["Unified Core","Epistemic/Signal Model","Local Analogy"].includes(layer)));
  for (const name of ["II.1","II.1 (names)","II.1 (common)","II.1 (rules)","II.1 (growth)","II.1 (regress)","II.2","II.2 (names)","I.36","I.36 (routes)","I.36 (deletion)","I.36 (reductions)","I.35","I.35 (ability)","I.35 (histories)","I.35 (concept)","I.35 (exercise)","I.35 (closure)","I.35 (range)","I.34","I.34 (effects)","I.34 (source)","I.34 (loop)","I.34 (profiles)","I.34 (action)","I.33","I.33 (total)","I.33 (complete)","I.33 (source)","I.33 (dates)","I.33 (suppliers)","I.33 (gap)","I.32 (event)","I.32 (exercise)","I.32 (suppliers)","I.32 (eternal)","I.32 (histories)","I.31 (requirement)","I.31 (bearer)","I.30 (direct)","I.30 (natures)","I.30 (names)","I.29","I.29 (total)","I.29 (lives)","I.29 (dates)","I.29 (boundary)","I.29 (comparisons)","I.28","I.28 (origins)","I.27 (silence)","I.27","I.27 (complete cause)","I.27 (sharpness)","I.26","I.26 (event)","I.26 (suppliers)","I.27 (alternatives)","I.25","I.25 (generation)","I.25 (demonstration)","V.21","V.22","V.22 (prescription)","V.23 (constituents)","V.23 (source)","V.23 (absence)","V.23 (lives)","V.34","I.14","I.29 (selection)","IV.4 (supplier)","II.31 (two dates)","III.6","III.6 (challenge)","III.7","III.7 (constitution)","III.7 (parts)","V.23","II.10 (reciprocal)","II.49 (answer)","II.49 (unique)","II.30 (past)"]) assert.equal(layers[name], "Unified Core", name);
  for (const name of ["I.32","I.31","I.31 (contrast)","I.32 (operation)","II.1 (acts)","I.30","I.30 (growth)","I.30 (finite)","V.21 (report)","V.34 (report)","I.25 (response)","II.34","II.34 (judgment)","II.34 (scale)","II.34 (tests)","II.35","II.35 (judgment)","II.35 (correction)","II.36","II.36 (total)","II.36 (self)","II.36 (two perceptions)","II.30 (one date)","II.30 (calendars)","II.31 (comparison)","II.31 (same rule)","II.30 (access)","II.31 (explanation)","II.30 (sources)","II.30 (joint inputs)","II.31 (contributors)","IV.4 (joint report)","III.59 (mental replay)","III.59 (trace)","III.59 (failures)","III.59 (interventions)","IV.34","V.24","V.24 (exercise)","V.42"]) assert.equal(layers[name], "Epistemic/Signal Model", name);
  const auditRows = await page.evaluate(() => texts.map(t => t.audit));
  assert.equal(auditRows.length, 259);
  assert.ok(auditRows.slice(0, 85).every(a => !a.verdict));
  const later = auditRows.slice(85);
  for (const [verdict, count] of Object.entries({
    "Faithful": 2, "Faithful given named assumptions": 83,
    "Weaker than the text": 65, "Different claim": 4, "Stand-in": 20
  })) assert.equal(later.filter(a => a.verdict === verdict).length, count, verdict);
  assert.equal(later.filter(a => a.layer === "Local Analogy").length, 41);
  assert.equal(later.filter(a => a.equivalence === "Equivalent").length, 31);
  assert.equal(later[58].equivalence, "Qualified");
  assert.equal(later[59 + 67].equivalence, "Second clause");
  for (const name of ["III.21","III.22","III.23","III.24","III.31","III.38","III.44","III.54",
    "IV.7","IV.30","IV.31","IV.43","IV.51","IV.52","IV.54","IV.61","IV.62","IV.66","IV.67","IV.73",
    "V.6","V.28","V.38","V.41","V.22 (comparison)","V.23 (comparison)","III.6 (exchange)","III.48","IV.44","IV.45 (mixed)","IV.46 (choice)","IV.46 (balance)","V.2"])
    assert.equal(layers[name], "Local Analogy", name);
  await page.click("#audit summary");
  assert.match(await page.textContent("#audit"), /Ethica.Proofs.I.p14/);
  await page.click("#audit summary");
  await page.click("#review > summary");
  await page.waitForSelector("#reviewList option", {state:"attached"});
  assert.equal(await page.locator("#reviewList option").count(), 23);
  await page.selectOption("#reviewList", "243");
  assert.match(await page.textContent("#evidence"), /ExtraContact.boundary/);
  await page.selectOption("#reviewGroup", "Commitment");
  assert.equal(await page.locator("#reviewList option").count(), 257);
  await page.check("#reviewLocal");
  assert.equal(await page.locator("#reviewList option[value='129']").count(), 0);
  assert.equal(await page.locator("#reviewList option[value='7']").count(), 1);
  await page.uncheck("#reviewLocal");
  await page.selectOption("#reviewGroup", "");
  assert.equal(await page.locator("#reviewList option").count(), 326);
  await page.click("#review > summary");
  await page.click("#commitments summary");
  await page.waitForSelector("#experimentMap button");
  assert.equal(await page.locator("#experimentMap button").count(), 85);
  assert.equal(await page.locator("#experimentMap button.off").count(), 66);
  assert.equal(await page.locator("#experimentMap button.off[aria-pressed=true]").count(), 0);
  const checked = await page.evaluate(() => trials.every(trial => {
    if (["ground", "ideas", "naming", "growth"].includes(trial.key)) return true;
    return texts.filter(row => part(row.id) <= 2).every(row =>
      JSON.stringify(trial.affected[row.id] || []) ===
      JSON.stringify(trial.claims.filter(claim => requirements.get(row.id).has(claim))));
  }));
  assert.ok(checked);
  await page.selectOption("#experiment", "ideas");
  await page.getByRole("button", {name:"II.49 ×", exact:true}).click();
  assert.match(await page.textContent("#experimentWhy"), /Ideas parameter/);
  await page.selectOption("#experiment", "naming");
  assert.deepEqual(await page.evaluate(() => texts.filter(t => t.audit.extendedName).map(t => t.id)),
    ["2.13","2.14","2.15","2.19","2.28","2.29","2.38"]);
  await page.selectOption("#experiment", "growth");
  assert.deepEqual(await page.locator("#experimentMap button.off").allTextContents(),
    ["I.16 ×","II.3 ×","II.4 ×","II.5 ×","II.8 ×"]);
  await page.selectOption("#experiment", "order");
  assert.equal(await page.locator("#experimentMap button.off").count(), 1);
  assert.match(await page.textContent("#experimentMap button.off"), /I\.33/);
  await page.selectOption("#experiment", "reason");
  assert.equal(await page.locator("#experimentMap button.off").count(), 73);
  assert.equal(await page.evaluate(() => disabled.size), 0);
  await page.click("#commitments summary");
  await page.click("#audit summary");
  await search("I.14");
  await page.getByText("Sharing one attribute forces agreement on all attributes", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#overview summary");
  await page.waitForSelector(".grid button");
  assert.equal(await page.locator(".grid button").count(), 1199);
  assert.equal(await page.locator(".grid button.off").count(), 822);
  await page.click("#overview summary");
  await search("IV.45 (mixed)");
  assert.match(await page.textContent("#modelLayer"), /Local Analogy.*Alternative reading/);
  assert.match(await page.textContent("#audit"), /Epistemic\/Signal Model/);
  await search("I.7");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.reload();
  assert.equal(await page.textContent("#place"), "Part I · Proposition 7");
  await search("I.14");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.14 (independence) · Can any premise be dropped?", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  const [independenceTerm,rows] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.I.GroundAudit.";
    return [signatures[ns+"independent"],calls[ns+"independent"].map(name=>name.slice(ns.length))];
  });
  for (const key of ["Field","Row","Sole","Necessary"]) assert.ok(independenceTerm.includes(key),key);
  for (const key of ["vacant","changingOnly","same","shared","twins","finite","separate","extra","fails"])
    assert.ok(rows.includes(key),key);
  await search("I.14");
  await page.click("#reset");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("I.2");
  assert.match(await page.textContent("#audit summary"), /Derived from stated foundations/);
  await page.getByRole("button", {name:"I.2 (primitive) · Unrestricted commonality", exact:true}).click();
  assert.match(await page.textContent("#audit summary"), /Primary reading of I\.2/);
  await page.getByText("Any common content appears in a shared attribute", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("I.6");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  // I.7 requires an actual bearer. I.11 and II.10 supply that argument.
  await search("I.7");
  const occurrence = "The substance occurs in at least one state";
  await page.getByText(occurrence, {exact:true}).click();
  for (const key of ["I.7","I.8","I.12"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 1, key);
  }
  for (const key of ["I.11","I.14","I.19","II.10","II.48"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 0, key);
    assert.equal(await page.getByText(occurrence, {exact:true}).count(), 0);
  }
  await search("I.11");
  await page.getByText("Something exists with its substantial bearer", {exact:true}).click();
  await search("I.14");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("I.11");
  await page.getByText("A1 classifies each thing as a substance or a mode", {exact:true}).click();
  for (const key of ["I.11","I.14","I.19"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 1, key);
  }
  await page.click("#reset");
  await search("I.5");
  await page.getByText("Sharing one attribute forces agreement on all attributes", {exact:true}).click();
  await search("I.15");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.15 (absence) · Inherence from absence", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("I.18");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.18 (production) · Uniqueness from production", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Any two attributes have a common substantial bearer", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("I.5");
  await page.getByRole("button", {name:"I.5 (number) · Counting individuals", exact:true}).click();
  await page.getByText("A definition cannot require even two individuals of one substantial nature", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("I.14");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByRole("button", {name:"I.14 (number) · One bearer by counting", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("I.7");
  const reasonTypes = await page.evaluate(() => ["1.7","1.8","1.11","1.12","1.13","1.14","1.15","2.10"]
    .map(id => signatures[statements.get(id).audit.primary]).concat(signatures["Ethica.Proofs.II.byPriority"]));
  const scopeTypes = await page.evaluate(() => ["1.5","1.8","1.11","1.12","1.13","1.14","1.15"]
    .map(id => signatures[statements.get(id).audit.primary]));
  for (const type of scopeTypes) {
    assert.match(type, /DiscernibleOn f .*Substance f/);
    assert.doesNotMatch(type, /\bDiscernible f/);
  }
  for (const type of reasonTypes) {
    assert.match(type, /SubstanceReasons/);
    assert.doesNotMatch(type, /CausalAccount|\bReasons f/);
  }
  await page.getByText("Each existing substance owes its existence to its essence or to a distinct cause", {exact:true}).click();
  await page.getByRole("button", {name:"I.7 (rules) · Sufficient rules", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("I.11");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.11 (absence) · Explaining absence", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await page.getByText("Profile agreement extends to the divine description before a bearer is found", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("I.11");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  const [second, direct, foundation] = await page.evaluate(() =>
    ["secondProof","viaAbsence","fromAbsence"].map(n => signatures["Ethica.Proofs.I.Absence."+n]));
  for (const type of [second,direct,foundation]) {
    assert.match(type, /ExtendsUnity/);
    assert.doesNotMatch(type, /AttributeUnity|Production|SubstanceReasons|ExistingThing|Pairwise/);
  }
  assert.doesNotMatch(direct, /\bA4\b|\bGround\b|\bDiscernible f/);
  assert.match(direct, /Root f/);
  assert.match(foundation, /Ground f/);
  assert.match(foundation, /DiscernibleOn f .*Substance f/);
  assert.doesNotMatch(foundation, /\bDiscernible f/);
  const [cost, identity, recovery, support] = await page.evaluate(() =>
    ["I.groundCost","II.uniquenessOfCandidates","III.ImaginedAffection.coverageIff","III.p12"]
      .map(name => signatures["Ethica.Proofs."+name]));
  assert.doesNotMatch(cost, /\bDiscernible f/);
  assert.match(cost, /Sole f g .*Necessary f g/);
  assert.match(identity, /ContentSuffices i .*DiscernibleOn f .*CompleteIdea/s);
  assert.match(recovery, /DetectsOmissions/);
  assert.doesNotMatch(recovery, /\bGround\b|\bbounded\b/);
  assert.match(support, /DetectsEarlier/);
  await search("II.4 (candidates)");
  await page.getByText("Distinct complete ideas can be distinguished by attribute or modification tests", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("II.3");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  // Pursuit and imitation both survive loss of the stronger causal attribution.
  for (const premise of [
    "Every missing requirement passes a test that no current requirement passes",
    "The ideas of current bodily events admit finite analysis"
  ]) {
    await search("III.12 (carrier)");
    await page.getByText(premise, {exact:true}).click();
    for (const key of ["III.12 (carrier)","III.12 (replay)","IV.9","IV.13"]) {
      await search(key);
      assert.equal(await page.locator(".focus.off").count(), 1, key);
    }
    for (const key of ["II.17","III.12 (support)","III.12","III.19","III.21","III.22","III.25","III.27","III.29","III.30","III.45",
                       "III.14 (images)","III.14","III.15","III.27 (emulation)","IV.19","IV.37"]) {
      await search(key);
      assert.equal(await page.locator(".focus.off").count(), 0, key);
    }
    await page.click("#reset");
  }
  await search("I.15");
  await page.getByRole("button", {name:"I.15 (absence) · Inherence from absence", exact:true}).click();
  await page.getByText("Profile agreement extends to the divine description before a bearer is found", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("I.9");
  await page.getByRole("button", {name:"I.9 (count) · Counting attributes", exact:true}).click();
  await page.getByText("The starting profile admits no injective map into a proper part of itself", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("V.40");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Each constituent has an attribute expressing it alone", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("I.10");
  await page.getByRole("button", {name:"I.10 (alone) · One conception without all rivals", exact:true}).click();
  await page.getByText("Some finite stock of aids suffices", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("II.1 (common)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("An aid indispensable to a mode is required by each attribute it expresses", {exact:true}).click();
  for (const key of ["II.1","II.2","II.5","II.6","II.9","III.2 (edges)"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 1, key);
  }
  await search("II.6");
  await page.getByRole("button", {name:"II.6 (closure) · Closure assumed", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await search("I.16");
  await page.getByText("Adding an attribute to a finite description adds a consequence", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  for (const key of ["II.1","II.2","II.1 (common)","I.25 (generation)","I.25","I.18"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 0, key);
  }
  await page.getByText("Every thing in a substance has an expression under some attribute", {exact:true}).click();
  for (const target of ["I.17", "I.18", "II.1", "II.2"]) {
    await search(target);
    assert.equal(await page.locator(".focus.off").count(), 1);
  }
  await page.click("#reset");
  await search("I.18");
  await page.getByText("A substance causes each expression of its attributes", {exact:true}).click();
  for (const [key, count] of [["II.1",1],["II.2",1],["II.1 (names)",0],["II.2 (names)",0],["II.5",1],["II.6",1],["III.2 (edges)",0],
      ["I.25 (response)",0],["I.25 (source)",1],["II.10 (modes)",1],["V.22",1],["V.24",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), count, key);
  }
  await page.click("#reset");
  await search("II.6 (roles)");
  await page.getByText("Every produced mode has at least one explanatory role", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"II.6 (exclusion) · Excluding rival roles",exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("III.2 (edges)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Dependence between modes carries each indispensable concept", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"III.2 (roles) · Through an attribute",exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await search("II.7 (analysis)");
  await page.getByText("Each requirement in the selected conceptual ancestry is detected at finite depth", {exact:true}).click();
  for (const key of ["II.7 (analysis)","II.9 (paths)","II.17 (causal chain)","II.32","II.33","III.28","V.1","V.10"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 1, key);
  }
  await page.getByRole("button", {name:"V.10 (body) · Bodily execution",exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  for (const key of ["II.7","II.7 (contents)","II.8","II.9","II.9 (selection)","II.17 (history)","II.17 (every visitor)","V.39"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 0, key);
  }
  await search("II.7");
  await page.getByRole("button", {name:"II.7 (local) · Passing a requirement along",exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("No single requirement can be deferred forever", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"II.7 (forward) · From causes to ideas",exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await search("II.8");
  await page.getByRole("button", {name:"II.8 (dates) · Dated occurrence",exact:true}).click();
  await page.getByText("A date on a designated idea requires its object at that date",{exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("II.8");
  assert.equal(await page.locator(".focus.off").count(), 0);
  for (const [key, off] of [["II.9",1],["II.9 (comparison)",1],["II.9 (paths)",1],["II.11 (mode)",1],["II.11",1],["II.11 (priority)",0],["III.2",1],["III.2 (gap)",0],["II.8 (calendar)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), off, key);
  }
  await page.click("#reset");
  await search("II.16");
  await page.getByRole("button", {name:"II.16 (perception) · Perception of an affection",exact:true}).click();
  await page.getByText("Every rival has an unperceived event",{exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("II.16");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("The physical axiom after Lemma III names both bodies as contributors",{exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("I.23");
  await page.getByText("Each mediating inference needs just one earlier mode", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("I.28");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("I.22");
  await page.getByText("A present source suffices for its effect at the same point", {exact:true}).click();
  for (const target of ["I.28", "II.9", "II.48"]) {
    await search(target);
    assert.equal(await page.locator(".focus.off").count(), 1);
  }
  await page.click("#reset");
  await search("I.33");
  await page.getByText("The order of production consists of paths through actual events", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.33 (local) · One subject", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  assert.match(await page.textContent("#analysis"), /pointwiseAction/);
  await search("II.44 (grounded)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("No test of the subject depends on an infinite chain of earlier tests", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("II.36 (total)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("The tests distinguish actions", {exact:true}).click();
  for (const target of ["I.29", "I.29 (total)", "I.32", "II.36 (total)"]) {
    await search(target);
    assert.equal(await page.locator(".focus.off").count(), 1);
  }
  await search("I.27");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await search("I.34 (profiles)");
  await page.getByText("Power includes every attribute whose effects it covers", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.34 (effects) · Range of effects", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("I.35 (histories)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Each required answer is possible separately", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.35 (ability) · A particular capacity", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("II.3 (candidates)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Thought can form the idea of each consequence", {exact:true}).click();
  await search("II.4 (candidates)");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  assert.equal(layers["I.14 (independence)"],"Unified Core");
  assert.equal(layers["I.36 (observations)"], "Epistemic/Signal Model");
  await search("I.36 (observations)");
  await page.getByText("The observations reveal which attributes the contributors express", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.36 (events) · Recorded events", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Each actor causes the event of its act", {exact:true}).click();
  await search("III.6 (moves)");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("IV.3");
  assert.match(await page.textContent("#audit summary"), /Derived from stated foundations/);
  await page.getByRole("button", {name:"IV.3 (scale) · Numerical margins", exact:true}).click();
  await page.getByText("Power has a discrete scale", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("IV.4");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByRole("button", {name:"IV.4 (shield) · Finite protection", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("IV.4 (risk)");
  await page.getByText("A stronger successor can be chosen that can destroy its predecessor", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("IV.3");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await search("IV.5 (contrast)");
  await page.getByText("Two external powers give different responses at zero resistance", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"IV.5 (gap) · Relative response", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("IV.6 (monotone)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Contacts reach arbitrarily powerful sources", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"IV.6 (strength) · Available strengths", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await search("IV.15 (sources)");
  await page.getByText("Opposing contacts reach arbitrarily powerful sources", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"IV.15 (repetition) · One repeated contact", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("Each exposure adds the positive excess over resistance", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("II.30 (report)");
  await page.getByText("Every live chain has a predecessor whose schedule can vary independently of the report", {exact:true}).click();
  await page.getByRole("button", {name:"II.30 (ideas) · Ideas of the causes", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("On each chain of ideas an earlier object’s schedule can vary independently of the report", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("II.31 (report)");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"II.31 (contact) · Contact signal", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("III.4 (loss)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByText("The same nature permits continuation through the later date", {exact:true}).click();
  await page.getByRole("button", {name:"III.4 (path) · Following the cause", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await search("III.5 (essential)");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"III.5 (transfer) · Parts and wholes", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("III.6 (moves)");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByRole("button", {name:"III.6 (structural) · Structural opposition", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"III.6 (move) · An available move", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.click("#reset");
  await search("II.34 (record)");
  await page.getByText("Some available set of grounds fixes the whole record in each case", {exact:true}).click();
  for (const [key,off] of [["II.34 (record)",1],["II.34",0],["II.34 (report)",0],["II.35",0],["II.35 (finite)",0],["IV.1 (entries)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("II.49 (identity)");
  await page.getByText("Any act outside the idea map requires an earlier conception of its idea in a well-founded order", {exact:true}).click();
  for (const [key,off] of [["II.49 (identity)",1],["II.49",0],["II.49 (horse)",0],["II.49 (triangle)",0],["II.48",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("II.48");
  await page.getByText("A particular volition can exist only in its mind", {exact:true}).click();
  for (const [key,off] of [["II.48",1],["II.48 (dated)",0],["II.48 (absence)",0],["II.49",0],["II.49 (replay)",0],["II.49 (verdict)",0],["II.49 (pairs)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("II.48 (absence)");
  await page.getByText("A volition requires the presence of its subject", {exact:true}).click();
  for (const [key,off] of [["II.48",1],["II.48 (dated)",0],["II.49",1],["II.49 (replay)",1],["I.32",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("II.41 (global)");
  await page.getByText("The observed responses distinguish the natures under study", {exact:true}).click();
  for (const [key,off] of [["II.41",1],["II.41 (report)",0],["II.42",1],["II.42 (verdict)",0],
                            ["II.42 (explanation)",0],["II.42 (tests)",0],["II.42 (merchant)",0],["II.44",1],["II.44 (grounded)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await search("II.42 (merchant)");
  assert.match(await page.textContent("#analysis"), /Merchants\.withoutProof/);
  await page.click("#reset");
  await search("II.35 (judgment)");
  await page.getByText("An image prompts assent unless the available grounds exclude its claim", {exact:true}).click();
  for (const [key,off] of [["II.35 (judgment)",1],["II.35",0],["II.35 (stocks)",1],["II.35 (report)",0],["IV.1 (entries)",1],["IV.1 (sun)",1],["IV.1 (self)",0],["III.1 (report)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("IV.1 (entries)");
  await page.getByText("A cause acting as true must suffice under substitution of any equally true entry", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(),1);
  await search("IV.1 (sun)");
  assert.equal(await page.locator(".focus.off").count(),0);
  await page.click("#reset");
  await search("II.11 (joint)");
  await page.getByText("Every infinite chain of inputs to the idea reaches a recorded test", {exact:true}).click();
  for (const [key,off] of [["II.11",0],["II.11 (intellect)",0],["III.1 (others)",1],["III.1 (alone)",0],
      ["IV.2 (isolated)",1],["IV.2 (cause)",0],["IV.2 (report)",0],["IV.4 (risk)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("II.11 (intellect)");
  await page.getByText("The constitutive idea can exist only while its object exists", {exact:true}).click();
  for (const [key,off] of [["IV.2 (isolated)",1],["III.1 (others)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.1 (isolated)");
  await page.getByText("The outputs together distinguish all contents of the source idea", {exact:true}).click();
  for (const [key,off] of [["III.1 (isolated)",1],["III.1 (others)",1],["IV.2 (isolated)",0],["III.1 (action)",0],["III.3 (passion)",0],["V.3",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.3 (isolated)");
  await page.getByText("Each effect separately distinguishes all contents of the source idea", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(),1);
  await search("III.1 (isolated)");
  assert.equal(await page.locator(".focus.off").count(),0);
  await page.click("#reset");
  await page.getByText("Isolate the contribution of the given idea", {exact:true}).click();
  for (const [key,off] of [["III.3 (isolated)",1],["III.3 (report)",0],["IV.23 (exercise)",1],["V.3",1],["V.3 (report)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("II.21 (presence)");
  await page.getByText("Every present thing has a present canonical idea and conversely", {exact:true}).click();
  for (const [id, off] of [["II.21",0],["II.22",0],["II.23",0],["II.23 (report)",1],["V.3",0]]) {
    await search(id);
    assert.equal(await page.locator(".focus.off").count(), off, id);
  }
  await page.click("#reset");
  await page.getByText("The questions distinguish all forms of the affect", {exact:true}).click();
  for (const [id, off] of [["V.3",1],["V.3 (degree)",0],["V.3 (loss)",1],["V.3 (adequacy)",0]]) {
    await search(id);
    assert.equal(await page.locator(".focus.off").count(), off, id);
  }
  await page.click("#reset");
  for (const [reading, premise, affected, intact] of [
    ["II.40","Read II.11C adequacy as determination by the constitutive tests under every compatible local law",["II.40","II.40 (act)","II.43 (path)"],["II.40 (answer)","II.40 (inference)","II.41"]],
    ["II.40 (act)","The tests distinguish complete acts and the constitutive entries are readable",["II.40 (act)","II.43 (path)"],["II.40","II.40 (answer)"]],
    ["II.43 (occurrence)","A test of this personal thought’s occurrence is explained through the mind",["II.43 (occurrence)"],["II.43","II.43 (path)"]],
    ["II.43 (path)","The perceived idea differs from the constitutive idea and occurs only while its subject exists",["II.43 (path)"],["II.43","II.43 (occurrence)"]],
    ["V.3 (responses)","Clarity includes the responses to separate changes of the inputs",["V.3 (responses)"],["V.3"]],
    ["IV.67 (meditation)","An active explanation leaves a continuation open beyond each fixed horizon",["IV.67 (meditation)"],["IV.67"]],
    ["IV.68 (birth)","Each comparison admits a return path",["IV.68 (birth)"],["IV.68"]],
    ["IV.69 (courage)","The competing responses have matching margins in both directions",["IV.69 (courage)"],["IV.69"]],
    ["IV.70 (gifts)","The giver requires a return above the disclosed estimate and within the higher forecast",["IV.70 (gifts)"],["IV.70"]],
    ["IV.71 (thanks)","Both recipients recognize the other’s contribution and begin a rational reply",["IV.71 (thanks)"],["IV.71"]],
    ["IV.72 (pact)","Each rescuer shares the decision maker’s relevant facts",["IV.72 (pact)"],["IV.72"]],
    ["IV.73 (decree)","Compare active judgments in solitude with lawful expressions of those judgments in public",["IV.73 (decree)"],["IV.73"]],
    ["I.25 (demonstration)","Absence of essential causation would allow independent conception",
      ["I.25 (demonstration)"],["I.25","I.25 (generation)","I.25 (response)","I.25 (source)","I.25 (mediation)","I.25 (composition)","II.10 (modes)","II.41 (global)","V.22","V.24","V.35"]],
    ["I.25 (response)","The response of each actual nature implements the law of its divine source",
      ["I.25 (response)","I.25 (source)","II.41 (global)","V.22","V.24","V.35"],["I.25","I.18","II.10 (modes)","V.22 (prescription)","V.22 (comparison)"]],
    ["V.22 (prescription)","A designated idea recovers its object",
      ["V.22 (prescription)","V.22","V.23 (source)","V.23","V.42"],
      ["V.22 (comparison)","V.23 (constituents)","V.23 (absence)","V.29"]],
    ["V.24","Within each question equal responses identify equal essences",
      ["V.24","V.24 (exercise)","V.25","V.26","V.27","V.31","V.32","V.33","V.36","V.37"],
      ["V.24 (count)","I.25 (response)","II.41 (global)","V.35","V.36 (acts)","V.39","V.42"]],
    ["V.42","Two modes expressing a common attribute have different responses",
      ["V.39","V.42"],["V.24","V.36","V.36 (acts)"]],
    ["V.24 (exercise)","The functional order enables each expression in every history",
      ["V.24 (exercise)"],["V.24","V.24 (all topics)","I.29"]],
    ["I.25 (generation)","Every solution of the rules gives each inhering thing an expression",
      ["I.25 (generation)","I.25","I.26","I.27 (alternatives)","I.28","I.29","I.36","I.36 (deletion)"],["I.26 (event)","I.28 (origins)","I.29 (total)","I.16","I.25 (mediation)","I.25 (composition)","I.25 (demonstration)","I.36 (observations)","I.36 (routes)","V.22"]],
    ["I.25 (generation)","At least one input of each applicable modal rule causes the essence of its product",
      ["I.25 (generation)","I.25"],["I.25 (mediation)","I.25 (source)","V.22"]],
    ["I.29 (total)","The answers to all tests can be realized together",
      ["I.29 (total)","I.29 (selection)","I.32 (histories)","I.33 (total)","II.36 (total)","II.48"],["II.36","I.29","I.29 (lives)","I.29 (dates)","I.32","I.33","I.33 (dates)"]],
    ["I.29 (lives)","A whole life is present if it contains at least one exercise",
      ["I.29 (lives)","I.29 (dates)"],["I.29","I.29 (total)","I.29 (selection)"]],
    ["I.29 (comparisons)","The comparison allows arbitrary copies of whole dated situations",
      ["I.29 (comparisons)"],["I.29","I.29 (boundary)","I.29 (total)"]],
    ["I.28","Dated presence is equivalent to exercising some action there",
      ["I.28","I.29","II.9 (paired chains)","II.9"],["I.28 (origins)","I.29 (total)","II.9 (choice)","III.4"]],
    ["I.28 (origins)","Each mode in scope follows directly or has a distinct causal predecessor in scope",
      ["I.28 (origins)","II.9 (choice)","III.4"],["I.28","I.27 (silence)","II.9"]],
    ["I.27 (silence)","One action can meet all demands after erasing the actor’s own reports",
      ["I.27 (silence)","I.27","I.28","I.33"],["I.27 (complete cause)","I.27 (sharpness)","I.27 (alternatives)","I.28 (origins)","I.33 (total)","II.36"]],
    ["I.27","No infinite chain of required answers stays within the actor",
      ["I.27","I.29","I.33","I.33 (dates)"],["I.28","I.29 (total)","I.27 (silence)","I.27 (complete cause)","I.27 (sharpness)","I.27 (alternatives)","I.33 (total)","III.7 (recovery)"]],
    ["I.26","Each input consulted in an actual action has an acting supplier",
      ["I.26","I.27 (alternatives)","I.28","I.29","II.36","II.36 (two perceptions)"],["II.36 (total)","I.25","I.26 (event)","I.26 (suppliers)","I.27","I.28 (origins)","I.29 (total)"]],
    ["I.26 (suppliers)","At the recorded inputs the answers can be realized together",
      ["I.26 (suppliers)","I.29 (total)"],["I.26","I.27 (alternatives)","I.28","I.29"]],
    ["I.25 (composition)","Efficient causes of essence compose along two successive links",
      ["I.25 (composition)","I.25"],["I.25 (mediation)","I.25 (generation)","I.25 (demonstration)"]],
    ["I.24","Read D1 as requiring conceptual independence and necessary presence",
      ["I.24","I.24 (production)","I.24 (converse)","I.24 (accounts)","I.28","I.32","II.45","IV.4"],
      ["I.24 (exclusion)","I.7","I.18","V.35","V.36 (acts)"]],
    ["I.24 (production)","There is a state at which to test the concept",
      ["I.24 (production)","I.24 (converse)","I.32 (histories)","II.45","IV.4"],
      ["I.24","I.24 (accounts)","I.32","V.35"]],
    ["I.24 (exclusion)","Essential existence excludes every outside cause",
      ["I.24 (exclusion)"],["I.24","I.24 (production)","I.24 (accounts)","I.24 (converse)"]],
    ["I.18","A substance causes each expression of its attributes",
      ["I.18","I.24 (converse)","I.24 (accounts)"],["I.24","I.24 (production)"]],
    ["II.40 (inference)","Read adequacy as settling the question at the present signal",["II.40 (inference)"],["II.40"]],
    ["III.51 (joint)","Read the two possibilities as joint existence in a registered history",["III.51 (joint)","IV.33 (joint)"],["III.51"]],
    ["IV.33 (joint)","Assess passivity by the contribution of external bodies",["IV.33 (joint)"],["IV.33"]],
    ["IV.50 (aid)","Both forecasts provide the same access to the lesson",["IV.50 (aid)"],["IV.50"]],
    ["IV.51 (favor)","A decisive input controls delivery of the lesson",["IV.51 (favor)","IV.58 (glory)"],["IV.51"]],
    ["IV.52 (contentment)","Use a finite list of prepared exercises without a bypass",["IV.52 (contentment)","IV.58 (glory)"],["IV.52"]],
    ["IV.53 (passion)","Two failures of the same exercise are indistinguishable and have different causes",["IV.53 (passion)","IV.54 (remorse)"],["IV.53"]],
    ["IV.54 (remorse)","A clear source of the earlier deed would still be recognizable",["IV.54 (remorse)"],["IV.54"]],
    ["IV.55 (steps)","The agent moves from an accurate endpoint one supported level at a time",["IV.55 (steps)","IV.56 (panel)"],["IV.55"]],
    ["IV.56 (panel)","Practical evidence admits every total compatible with the self-report",["IV.56 (panel)"],["IV.56"]],
    ["IV.57 (visitors)","Compare visits against the same starting point",["IV.57 (visitors)"],["IV.57"]],
    ["IV.58 (glory)","The judge praises a lesson that opens a question",["IV.58 (glory)"],["IV.58"]],
    ["IV.59 (movement)","A rational view identifies the relevant inputs while keeping the operation available",["IV.59 (movement)"],["IV.59"]],
    ["IV.60 (parts)","The rest of the body can supply independent information",["IV.60 (parts)"],["IV.60"]],
    ["IV.61 (breadth)","Measure excess by the number of distinct moves on one occasion",["IV.61 (breadth)"],["IV.61"]],
    ["IV.62 (dates)","The direct causes agree across presentations",["IV.62 (dates)"],["IV.62"]],
    ["IV.63 (flight)","Compare the response with a view that includes the power at stake",["IV.63 (flight)"],["IV.63"]],
    ["IV.64 (causes)","An outside interruption admits the alternative failure tested in III.59",["IV.64 (causes)"],["III.59 (failures)","IV.64"]],
    ["IV.65 (comparison)","The gains and losses are comparable by inclusion",["IV.65 (comparison)"],["IV.65"]],
    ["IV.66 (delay)","The forecast preserves the ordering on a common scale",["IV.66 (delay)"],["IV.66"]],
    ["V.21","Every sufficient rule for an affection of this body requires this body",
      ["V.21","V.23","V.23 (absence)","V.23 (lives)","V.31","V.34","V.39"],
      ["V.21 (duration)","V.21 (report)","V.23 (source)","V.29","V.34 (report)","V.36 (acts)","V.42"]],
    ["V.21 (report)","Traces require a living body",
      ["V.21 (report)","V.34 (report)"],["V.21","V.23","V.23 (lives)","V.31","V.34","V.39"]],
    ["V.23 (absence)","Each registered affection admits a sufficient rule",
      ["V.23","V.23 (lives)","V.31","V.36","V.39"],["V.23 (constituents)","V.23 (source)","V.29","V.36 (acts)","V.42"]],
    ["V.23 (source)","Timelessness means one act uniquely prescribed in every lawful history",
      ["V.23","V.31","V.36 (acts)","V.39","V.42"],["V.23 (absence)","V.23 (constituents)","V.29"]],
    ["V.34","Indicating the present constitution of the body counts as presenting it",
      ["V.34"],["V.21","V.34 (report)"]],
    ["V.21 (duration)","Recall requires a currently perceived cue",["V.21 (duration)"],["V.21"]],
    ["III.9", "On alternatives left open by reflection, mental presence starts the exercise at date zero",
      ["III.9","III.9 (access)"],["II.23 (transfer)","III.6 (return)","III.7","III.8"]],
    ["III.9 (access)", "Mental presence and presence at date zero agree in both directions in every history",
      ["III.9 (access)"],["III.9","III.9 (profile)","III.8"]],
    ["III.9", "The same laws of support and renewal apply wherever the mind is present",
      ["III.9","III.9 (profile)","III.9 (origins)"],["III.9 (moves)","III.8","III.10"]],
    ["III.10", "Present exclusion means that the two objects cannot coexist",
      ["III.10","III.10 (affirmation)"],["III.10 (transfer)","III.5"]],
    ["III.11", "Matched trials preserve all other contributions to each result and its idea",
      ["III.11","III.12","III.13"],["III.11 (scales)","III.11 (trials)","III.12 (options)"]],
    ["III.12", "Every lost requirement of an earlier bodily event passes a test no present requirement passes",
      ["III.12","III.25 (aim)","III.25"],["III.12 (support)","III.12 (carrier)","III.19","III.21","III.22","III.45"]],
    ["III.12", "The reflected view identifies the episode of joint exercise",
      ["III.12 (support)","III.12","III.19","III.21"],["III.12 (options)","III.12 (bound)","III.13"]],
    ["III.13 (request)", "A durable encounter links the supplier to something incompatible with the object",
      ["III.13 (request)","III.13","III.20"],["III.13 (options)","III.13 (recovery)","III.12","III.20 (release)"]],
    ["III.14", "Each gain has a working replacement and each loss a continuing resource conflict",
      ["III.14","III.15","III.16"],["III.14 (images)","III.14 (pair)","III.15 (features)"]],
    ["III.15 (desire)", "The test monitors one required contribution to the new thought",
      ["III.15 (desire)"],["III.15","III.15 (net)","III.16"]],
    ["III.16 (attribution)", "Credit a perceived external contact absent at the reference that contributes to a later effect of the body",
      ["III.16 (attribution)","III.16"],["III.16 (similarity)","III.16 (features)","III.17 (features)"]],
    ["III.17", "Both changes are credited to the same perceived contact",
      ["III.17","III.17 (weights)"],["III.17 (features)","III.16"]],
    ["III.18", "The observer reads the current phase and a marker paired with the object",
      ["III.18"],["III.18 (dates)","III.14"]],
    ["III.19", "Preservation is pictured through a present affection requiring the loved object, without an excluding cue",
      ["III.19","III.21","III.22"],["III.12","III.12 (support)","III.20","III.23","III.26"]],
    ["III.19", "The excluding event competes with each way of regaining the tested ability",
      ["III.19","III.19 (baseline)"],["III.19 (options)","III.20"]],
    ["III.19 (baseline)", "Every bodily rule exercised at exclusion can also run at the original encounter",
      ["III.19 (baseline)"],["III.19","III.21","III.22"]],
    ["III.12 (carrier)", "The ideas of current bodily events admit finite analysis",
      ["III.13 (loss)"],["III.13","III.13 (request)","III.20 (release)","III.20"]],
    ["III.13", "For each sufficient rule, some original mark can only be carried at a cost incompatible with a required input",
      ["III.13"],["III.13 (request)","III.13 (loss)","III.20"]],
    ["III.20", "All other partners in one rule are ready and controlled",
      ["III.20"],["III.20 (release)","III.20 (options)","III.13","III.23","III.26"]],
    ["III.20 (release)", "Other contributors to each gained response and its thought are matched across the two dates",
      ["III.20 (release)","III.20","III.23","III.24","III.26","III.47"],["III.13","III.21"]],
    ["III.21 (grades)", "Repeated tests count as distinct occasions of exercise",
      ["III.21 (grades)","III.21","III.22","III.23","III.24"],["III.21 (outlook)","III.19"]],
    ["III.22 (role)", "Removal of one pictured person leaves the other interventions in place",
      ["III.22 (role)","III.22","III.24"],["III.22 (outlook)","III.21","III.23"]],
    ["III.23", "A diagnostic mark of the requested memory is produced in the exercise that was blocked",
      ["III.23","III.23 (uniform)","III.24"],["III.23 (outlook)","III.22","III.20"]],
    ["III.23", "For every activity available at the request, one rule keeps all its contributors",
      ["III.23","III.24","III.26","III.47"],["III.13 (request)","III.20 (release)","III.20"]],
    ["III.24 (levels)", "The final capacity is fixed by the description",
      ["III.24 (levels)","III.24"],["III.24 (outlook)","III.22","III.23"]],
    ["III.25 (aim)", "For denial the affected route is monitored and an incompatible memory is retained",
      ["III.25 (aim)","III.25"],["III.25 (outlook)","III.21","III.26","III.27"]],
    ["III.26", "A tested question separates the two reports",
      ["III.26"],["III.26 (outlook)","III.25","III.26 (judgment)"]],
    ["III.26 (judgment)", "Select a compatible estimate giving the greatest response among the possibilities",
      ["III.26 (judgment)"],["III.26","III.25"]],
    ["III.27 (marks)", "The impact requires the person conceptually or both bodies register the same feeling",
      ["III.27","III.29 (joint)","III.30"],["III.27 (display)","II.17"]],
    ["III.27 (marks)", "On recall, marks persist and each lost earlier requirement can be distinguished from all current ones",
      ["III.27 (marks)","III.27","III.29","III.30","III.45"],["III.12","III.25","III.27 (display)"]],
    ["III.27", "No displayed sign consulted by the viewer is inhibited",
      ["III.27","III.30","III.45"],["III.27 (marks)","III.27 (display)"]],
    ["III.27 (marks)", "Other inputs cannot supply a sign tested by the viewer",
      ["III.27 (marks)","III.27","III.27 (emulation)"],["III.27 (display)","III.26"]],
    ["III.27 (emulation)", "Both people use the same signs for the same objects",
      ["III.27 (emulation)"],["III.27","III.27 (marks)"]],
    ["I.30 (names)","Substances are presented through attributes",
      ["I.30 (names)"],["I.30","I.30 (direct)","I.31 (act)"]],
    ["I.30","An empty description cannot explain what is perceived of substance",
      ["I.30","I.30 (finite)"],["I.30 (direct)","I.30 (natures)","I.30 (names)","I.30 (growth)"]],
    ["I.30 (direct)","D4 identifies the constituents of a substantial description with the attributes perceived in that act",
      ["I.30 (direct)","I.31 (act)"],["I.30","I.31","I.30 (names)"]],
    ["I.30","A6 supplies an actual object for each act of understanding",
      ["I.30","I.30 (direct)","I.30 (names)","I.31 (act)"],["I.30 (natures)","I.30 (growth)"]],
    ["I.31 (contrast)","A different operation agrees on every report outside the concept of thought",
      ["I.31 (contrast)","I.31","I.32","I.32 (operation)","II.1 (acts)"],["I.31 (bearer)","I.31 (requirement)","I.32 (histories)","II.1"]],
    ["I.31 (bearer)","An aid dispensable for an attribute can be left out in conceiving its bearer",
      ["I.31","I.32","I.32 (operation)","II.1 (acts)"],["I.31 (contrast)","I.31 (gap)","I.31 (act)","I.32 (histories)","II.1"]],
    ["I.31 (requirement)","A particular thought requires a distinct concept",
      ["I.31 (requirement)","I.32 (histories)"],["I.31","I.32","I.32 (operation)","II.1 (acts)","II.48"]],
    ["II.3 (analysis)","Each usable rule for a represented mode has a represented input with a formable idea",
      ["II.3 (analysis)","II.3 (formation)","II.3","II.4"],["II.1","II.3 (candidates)","II.3 (obstruction)","II.4 (candidates)"]],
    ["II.3 (formation)","Each applicable production rule with represented inputs admits a thought of its product that passes the finite tests on those inputs",
      ["II.3 (formation)","II.3"],["II.3 (analysis)","II.3 (candidates)","II.20","V.22","V.35"]],
    ["II.3 (candidates)","Thought can form the idea of each consequence",
      ["II.3 (candidates)","II.4 (candidates)","II.20 (choices)","V.22","V.35"],["II.3 (analysis)","II.3 (formation)","II.3","II.4"]],
    ["II.4","Distinct thoughts differ in their objects or in what they assert about them",
      ["II.4"],["II.4 (candidates)","II.4 (content)","II.4 (profiles)","II.4 (multiplicity)","II.3"]],
    ["II.4 (profiles)","For every partial description its constitutive attributes are exactly the appearances of its constituents",
      ["II.4 (profiles)","II.4 (content)","II.4"],["II.4 (candidates)","I.30","II.3"]],
    ["II.4 (content)","A thought of substance uses actual constituents and accounts for every attribute",
      ["II.4 (content)","II.4"],["II.4 (profiles)","II.4 (multiplicity)","II.3","I.30"]],
    ["I.35","Every world is represented by some history",
      ["I.35","II.3"],["I.34","I.35 (range)","I.35 (histories)","I.35 (ability)","I.35 (exercise)","I.35 (closure)","II.3 (candidates)"]],
    ["I.35","Every answer table that fits on each finite list can be realized by one act",
      ["I.35","II.3"],["I.35 (closure)","I.35 (concept)","I.35 (exercise)","I.35 (histories)","II.3 (candidates)"]],
    ["I.35 (exercise)","An enabled act that fits all the prescribed answers occurs",
      ["I.35 (exercise)","I.35","I.35 (closure)"],["I.35 (concept)","I.35 (range)","I.35 (ability)","I.35 (histories)"]],
    ["I.35 (concept)","A conception answers every finite challenge using only capacities already established for consulted causes",
      ["I.35 (concept)","I.35 (exercise)","I.35","I.35 (closure)"],["I.34","I.35 (range)","I.35 (histories)"]],
    ["I.35 (ability)","Acting requires presence in the history",
      ["I.35 (ability)","I.35 (histories)","I.36 (events)","II.3","II.3 (candidates)"],["I.35","I.35 (range)","I.35 (closure)"]],
    ["I.36","Every selection preserving a sufficient subfamily of each admissible rule contains every existing mode",
      ["I.36","II.13 (kinds)","II.13"],["I.36 (reductions)","I.25","I.34","I.36 (routes)","I.36 (deletion)","I.36 (observations)","II.13 (profiles)","III.7"]],
    ["I.36","On independently available inputs, agreement on efficient causes fixes whether a rule can produce its result",
      ["I.36","I.36 (reductions)"],["II.13","I.36 (routes)","I.36 (deletion)","I.36 (events)","III.1"]],
    ["I.36 (observations)","The observations reveal which attributes the contributors express",
      ["I.36 (observations)","II.13 (effects)","III.1","III.7"],["I.36","I.36 (events)","I.36 (reductions)"]],
    ["I.34","A universal power must reach every thing in every solution of the causal equation",
      ["I.34","I.34 (action)","I.35","I.35 (range)","I.35 (closure)","I.36"],["I.34 (profiles)","I.34 (effects)","I.34 (source)","I.34 (loop)","I.35 (histories)","I.36 (observations)","II.13 (profiles)","IV.4"]],
    ["I.34 (source)","Each cause acts through its own existence and power can pass through a cause to its effect",
      ["I.34 (source)","I.34 (loop)","I.34","I.34 (action)"],["I.34 (profiles)","I.34 (effects)","I.20","I.26"]],
    ["I.34 (profiles)","Power includes every attribute whose effects it covers",
      ["I.34 (profiles)"],["I.34","I.34 (source)","I.34 (action)","I.34 (effects)","II.13 (profiles)"]],
    ["I.33 (source)","Each endless chain of consulted questions meets a rule whose answer depends only on the source",
      ["I.33 (source)","I.33"],["I.33 (total)","I.33 (local)","I.33 (dates)","I.33 (suppliers)","V.22"]],
    ["I.33 (complete)","Every expression of the divine source occurs at some date in each history",
      ["I.33 (complete)","I.33"],["I.29","I.33 (source)","I.33 (dates)","I.33 (total)"]],
    ["I.33 (dates)","At each date the order is generated by the events of that date",
      ["I.33 (dates)","I.33 (suppliers)","I.33 (gap)"],["I.33","I.28","I.29","I.33 (total)"]],
    ["I.33 (total)","No test depends on an infinite chain of earlier tests",
      ["I.33 (total)","V.22 (prescription)"],["I.33","I.33 (source)","I.33 (local)"]],
    ["I.32 (eternal)","Direct consequences express their source attribute",
      ["I.32 (eternal)","I.32"],["I.23","I.32 (exercise)","I.32 (suppliers)","I.32 (histories)","II.48"]],
    ["I.32","The exercise of will occurs at the date under study",
      ["I.32"],["I.31","I.32 (eternal)","I.32 (event)","I.32 (exercise)","I.32 (suppliers)"]],
    ["I.28","Every external consultation is direct from an attribute or mediated by that contributing mode",
      ["I.28","I.32 (suppliers)","I.32"],["I.32 (exercise)","I.32 (eternal)","I.32 (histories)","II.48"]],
    ["II.1","Distinct attributes differ in what can be derived from substantial expressions",
      ["II.1","II.2","II.5","II.6"],["II.1 (names)","II.1 (common)","II.1 (regress)","II.1 (growth)","II.2 (names)","II.5 (roles)","II.6 (roles)"]],
    ["II.1 (common)","The concept of thought fixes the substantial expressions and the sufficient inputs to each modal rule",
      ["II.1 (common)","II.1","II.2","II.5"],["II.1 (rules)","II.1 (names)","II.5 (roles)","I.25"]],
    ["II.2","The concept of extension fixes the substantial expressions and the sufficient inputs to each modal rule",
      ["II.2"],["II.1","II.2 (names)","II.6"]],
    ["II.1 (names)","Names of attributes expressed by modes identify those attributes",
      ["II.1 (names)","II.2 (names)","II.5 (roles)","II.6 (roles)"],["II.1","II.1 (common)","II.2","II.5","II.6"]],
    ["II.6 (roles)","Every produced mode has at least one explanatory role",
      ["II.6 (roles)","II.5 (roles)","II.9 (choice)","II.36 (total)","II.45","III.2","IV.29"],["II.36","II.5","II.6","II.6 (assignment)"]],
    ["II.6","Every mode requires at least one indispensable aid for its conception",
      ["II.6","II.9"],["II.6 (assignment)","II.6 (source)","II.6 (roles)","II.5","II.9 (choice)"]],
    ["II.6","For each concept the attributes bearing it agree on substantial expressions and sufficient inputs",
      ["II.6"],["II.6 (mode)","II.6 (roles)","II.5","II.5 (thought)"]],
    ["II.3 (analysis)","At least one thought with an object can be formed under the essence of substance",
      ["II.3","II.5"],["II.5 (thought)","II.5 (roles)","II.6"]],
    ["II.5 (roles)","Every object and attribute has an idea",
      ["II.5 (roles)"],["II.5","II.5 (thought)","II.3","II.6 (roles)"]],
    ["II.1 (common)","There are particular thoughts, all modes requiring the concept of thought",
      ["II.1"],["II.1 (acts)","I.31","I.32 (operation)"]],
    ["I.31 (act)", "The given act admits the first operation and excludes the second",
      ["I.31 (act)"],["I.31","I.30","I.32"]],
    ["III.28 (body)", "A registered operation corresponds to each relevant route of effort",
      ["III.28 (body)","III.28","III.28 (remedy)","III.29"],["III.28 (means)","III.25","III.30"]],
    ["III.29 (joint)", "The spectator also contributes directly to the observer’s impression",
      ["III.29 (joint)","III.29","III.31","III.40","III.45","III.47","IV.34"],["III.27","III.30","III.28"]],
    ["III.29 (spectator)", "One movement sensitive to the signs controls a contribution to the thought",
      ["III.29 (spectator)","III.29"],["III.29 (rehearsal)","III.27","III.28"]],
    ["III.30 (agency)", "The present view retains the earlier occasion on which the deed was registered",
      ["III.30 (agency)","III.30"],["III.30 (rehearsal)","III.27","III.29"]],
    ["III.31", "The new impression preserves the earlier grounds and all patterns of mark loss are possible",
      ["III.31","III.31 (emulation)"],["III.31 (backing)","III.31 (linked)","III.32"]],
    ["III.31 (attachment)", "The names of possible external partners are read from the contact",
      ["III.31","III.31 (linked)","III.32"],["III.31 (backing)","III.27","III.33"]],
    ["III.32", "Continued availability to both users governs a contribution to the observer’s exercise",
      ["III.32"],["III.32 (forecast)","III.32 (joint)","III.33"]],
    ["III.33", "The pictured recipient can identify the agent behind the decisive condition",
      ["III.33","III.34 (report)","III.34","III.34 (intervals)"],["III.33 (forecast)","III.32"]],
    ["III.34", "The two reports have the same starting capacity and each person keeps a fixed scale",
      ["III.34"],["III.34 (forecast)","III.34 (report)","III.34 (intervals)","III.33"]],
    ["IV.45", "Withdrawal competes with the offer of evidence",
      ["IV.45","IV.46"],["IV.45 (mixed)","IV.37","IV.41"]],
    ["IV.46", "Each answer admits a remedy",
      ["IV.46"],["IV.46 (choice)","IV.45"]],
    ["IV.47", "Count the contrary histories actually considered",
      ["IV.47"],["IV.47 (affect)","IV.41","IV.43"]],
    ["IV.48", "A rational exercise distinguishes the rival estimates",
      ["IV.48","IV.49"],["IV.48 (error)","IV.27"]],
    ["IV.49", "The initial self-estimate is accurate",
      ["IV.49"],["IV.49 (trust)","IV.48"]],
    ["IV.41", "Measure direct benefit by adding the gained exercises to the common perceptions",
      ["IV.41","IV.42","IV.43","IV.44"],["IV.41 (signed)","IV.38","IV.45 (mixed)"]],
    ["IV.42", "Read equal affection as proportional change across every part",
      ["IV.42"],["IV.42 (minimum)","IV.41","IV.43"]],
    ["IV.43", "The alternative needs a free channel and an intact reserve",
      ["IV.43","IV.44"],["IV.43 (diversion)","IV.41"]],
    ["IV.44", "The sustained responses have distinct useful controls",
      ["IV.44"],["IV.44 (magnitude)","IV.43","III.37"]],
    ["IV.37", "The anticipated opportunity is a transmission of evidence",
      ["IV.37"],["IV.37 (exchange)","IV.37 (schema)","IV.36"]],
    ["IV.38", "A new rule can vary without altering the old results",
      ["IV.38","IV.39"],["IV.38 (repertoire)","IV.38 (schema)","IV.27"]],
    ["IV.39", "Together the required pairs connect all roles",
      ["IV.39"],["IV.39 (synchronization)","IV.39 (schema)","IV.38"]],
    ["IV.40 (lines)", "Each input in isolation produces different responses to yes and no",
      ["IV.40 (lines)","IV.40"],["IV.40 (joint)","IV.32 (trials)"]],
    ["IV.40", "Partners agree on the outcome of every separate performance",
      ["IV.40"],["IV.40 (lines)","IV.40 (schema)","IV.35"]],
    ["IV.31", "The two organizations share an indispensable contributor",
      ["IV.31","IV.32","IV.35"],["IV.31 (safeguard)","IV.31 (schema)","IV.30"]],
    ["IV.32", "Vary circumstances independently at each fixed view",
      ["IV.32","IV.33","IV.35"],["IV.32 (trials)","IV.32 (judgments)","IV.32 (schema)","IV.31"]],
    ["IV.32 (trials)", "Every alternative at the fixed view can be reached through shared partner histories",
      ["IV.32 (trials)"],["IV.32","III.3"]],
    ["IV.33", "At contact the conditioning input participates exactly when ready",
      ["IV.33"],["IV.33 (exposure)","IV.33 (cue)","IV.32"]],
    ["IV.34", "The allocation excludes joint use of the desired object",
      ["IV.34"],["IV.34 (attack)","III.32"]],
    ["IV.35", "Participants share the activities that distinguish the two providers",
      ["IV.35"],["IV.35 (task)","IV.35 (schema)","IV.31"]],
    ["IV.36", "Read equal enjoyment as equal possession of the content",
      ["IV.36"],["IV.36 (student)","IV.36 (schema)","IV.28 (priority)"]],
    ["IV.25", "Compare occasions on which the subject is alive",
      ["IV.25","IV.26","IV.27","IV.28"],["IV.25 (purpose)","IV.25 (schema)","IV.22"]],
    ["IV.26", "Changing the goal alone preserves this approval",
      ["IV.26","IV.27"],["IV.26 (questions)","IV.26 (schema)","IV.25"]],
    ["IV.27", "Equal evidence admits the same disturbances",
      ["IV.27","IV.28"],["IV.27 (comparison)","IV.27 (schema)","IV.26"]],
    ["IV.28", "Rank prerequisites by lost deductions and lost guidance",
      ["IV.28","IV.28 (priority)"],["IV.28 (profile)","IV.28 (schema)","IV.27"]],
    ["IV.28 (priority)", "All starting properties come from this observer’s affections",
      ["IV.28 (priority)"],["IV.28","II.16"]],
    ["IV.29", "An inventory sufficient to conceive the exercise suffices for each actual contributor",
      ["IV.29","IV.30"],["IV.29 (causal)","IV.30 (loss)","IV.8"]],
    ["IV.30", "The incoming demand crowds out a live exercise under a common resource limit",
      ["IV.30"],["IV.30 (loss)","IV.29","IV.8","IV.31","III.6 (return)","III.4 (renewal)"]],
    ["IV.19", "On recalling a loss, the subject can distinguish missing earlier requirements",
      ["IV.19","IV.37"],["IV.8","III.28","IV.9"]],
    ["IV.46", "The sender can trace the pictured cause of love by finite analysis at the identified carrier",
      ["IV.46"],["IV.19","IV.37","IV.71 (thanks)"]],
    ["IV.71 (thanks)", "The identified carrier on each side admits finite analysis for attributing love",
      ["IV.71 (thanks)"],["IV.19","IV.37","IV.46","IV.71"]],
    ["IV.19", "A single carrier and target link the judgment to the image",
      ["IV.19"],["IV.19 (direction)","IV.19 (schema)","IV.8"]],
    ["IV.20", "Earlier exercises remain and the new disposition settles the inputs to each success",
      ["IV.20"],["IV.20 (credit)","IV.20 (duration)","IV.21 (act)","IV.22"]],
    ["IV.20 (duration)", "Every date has a returning test calibrated to continued life",
      ["IV.20 (duration)"],["III.8","IV.20","IV.20 (credit)"]],
    ["IV.21", "Forecasts for the target and the person agree with the represented outcomes",
      ["IV.21"],["IV.21 (plans)","IV.21 (act)","IV.22"]],
    ["IV.22", "Read priority by inclusion of live histories preserving a description",
      ["IV.22","IV.24"],["IV.22 (priority)","IV.22 (schema)","IV.23"]],
    ["IV.23", "The person and the observer admit the same relevant input patterns",
      ["IV.23","IV.24"],["IV.23 (exercise)","IV.23 (report)","IV.23 (virtue)"]],
    ["IV.24 (sources)", "Allow only the given common notions as starting points for inference",
      ["IV.24 (sources)"],["IV.24","IV.24 (report)","IV.23"]],
    ["IV.13", "A bodily sign expresses the verdict at the reference date",
      ["IV.13"],["IV.13 (salience)","IV.9","IV.12"]],
    ["IV.14", "Tests of truth admit repetitions of every trial",
      ["IV.14","IV.15","IV.16","IV.17"],["IV.14 (impulses)","IV.8","IV.18"]],
    ["IV.15 (rivals)", "Distinguish rivals by the operation sought under a fixed plan",
      ["IV.15 (rivals)"],["IV.15","IV.15 (sources)","IV.16"]],
    ["IV.16", "A supplier responds to the difference in presentation",
      ["IV.16","IV.16 (extinction)","IV.17"],["IV.16 (discount)","IV.15"]],
    ["IV.17", "The possible and present reports agree on the available exercises",
      ["IV.17"],["IV.17 (ranking)","IV.16","IV.12"]],
    ["IV.18", "Measure strength by the challenges an operation can meet with affirmative help",
      ["IV.18"],["IV.18 (paired)","IV.18 (help)","IV.8"]],
    ["IV.7", "Each earlier supplier stays effective if it fits alongside each current load separately",
      ["IV.7"],["IV.7 (calls)","IV.7 (competition)","IV.7 (impulses)"]],
    ["IV.8", "Utility is measured by affirmative returning efforts",
      ["IV.8"],["IV.8 (judgment)","III.37 (monitor)"]],
    ["IV.9", "Retain each changed response when the image is presented as present",
      ["IV.9","IV.10","IV.11"],["IV.9 (salience)","IV.11 (question)","IV.12"]],
    ["IV.10", "Each radius excludes dates outside its interval around now",
      ["IV.10"],["IV.10 (salience)","IV.9"]],
    ["IV.11", "Every imagined failure has a cue whose readings add no active input",
      ["IV.11"],["IV.11 (question)","IV.12","IV.11 (ranking)"]],
    ["IV.12", "Considering an available route revives the hour in only one report",
      ["IV.12","IV.12 (noon)"],["IV.12 (ranking)","IV.11 (question)","III.18"]],
    ["IV.1", "An initial supplier and the threatened mode admit joint renewal with their natures fixed",
      ["IV.1"],["IV.1 (entries)","IV.1 (forecast)","II.35"]],
    ["IV.2", "Every infinite internal chain feeding this exercise reaches an answer settled by the subject",
      ["IV.2"],["IV.2 (variation)","IV.2 (loop)","IV.2 (isolated)"]],
    ["IV.3 (outsiders)", "Each destructive capacity admits a dated exercise with joint renewal",
      ["IV.3 (outsiders)"],["IV.3","IV.4","IV.4 (personal loss)","IV.4 (risk)","IV.3 (scale)"]],
    ["III.7", "Every outgoing supply link with a path back has a test that always names its recipient",
      ["III.7","IV.4 (ascent)"],["IV.4","IV.4 (personal loss)","IV.4 (joint report)"]],
    ["IV.4 (ascent)", "Proper singular parts with a gap have a supplier whenever present",
      ["IV.4 (ascent)"],["IV.4","IV.4 (joint report)","IV.4 (personal loss)","IV.68 (birth)","IV.3 (outsiders)"]],
    ["IV.4 (personal loss)", "Renewal fixes every answer of the act",
      ["IV.4 (personal loss)","IV.4","IV.4 (ascent)","IV.4 (joint report)","IV.68 (birth)"],["IV.4 (risk)","IV.3 (outsiders)","III.7","IV.4 (supplier)"]],
    ["IV.4 (supplier)", "Compare an actual loss with renewal preserving the answers of the subject and a supplier",
      ["IV.4 (supplier)","IV.4 (joint report)"],["III.4","IV.4","II.31 (corollary)"]],
    ["IV.4 (joint report)", "Use the paired suppliers with two opposed classes from the IV.4 example",
      ["IV.4 (joint report)"],["IV.4 (supplier)","IV.4","III.4"]],
    ["IV.5", "Measure force by the number of exercises calling for maintenance or repair",
      ["IV.5","IV.6","IV.6 (ascent)"],["IV.5 (contrast)","IV.6 (monotone)","IV.3"]],
    ["IV.6 (ascent)", "Greater source power preserves successful responses at each delay",
      ["IV.6 (ascent)"],["IV.6","IV.3","IV.5"]],
    ["IV.6 (forever)", "A finite list represents all the relevant input courses",
      ["IV.6 (forever)","IV.6 (passion)"],["IV.6","IV.6 (ascent)","IV.5"]],
    ["III.54", "The image has at least one mark",
      ["III.54","III.54 (answer)","III.55"],["III.54 (intention)","III.7","III.9"]],
    ["III.55 (censure)", "Attribution of sadness to the deed selectively blocks specified contributors",
      ["III.55 (censure)"],["III.55","III.54 (answer)","III.30"]],
    ["III.56", "Only the source and recipient supply the tested features of the impression",
      ["III.56","III.56 (demands)"],["III.56 (changes)","III.56 (grouping)","III.57"]],
    ["III.57", "Gains retain all earlier exercises and losses introduce none",
      ["III.57"],["III.57 (bodies)","III.57 (roles)","III.56 (changes)"]],
    ["III.58", "An affirmative answer about a registered contribution determines the effective inputs at its response",
      ["III.58"],["III.58 (contributor)","III.53","III.59"]],
    ["III.59 (trace)", "Each answer has a finite set of inputs sufficient for it at that assignment",
      ["III.59 (trace)","III.59 (interventions)"],["III.59 (failures)","III.59","IV.64 (causes)"]],
    ["III.59 (failures)", "The failures change disjoint sets of inputs and look alike to the observer",
      ["III.59 (failures)","III.59 (interventions)","IV.64 (causes)","IV.68 (birth)"],["III.59 (trace)","III.59","IV.64"]],
    ["III.59 (mental replay)", "The same source has a rule with every other required input ready at each trial",
      ["III.59 (mental replay)","III.59 (trace)"],["III.58","III.59","III.59 (withdrawal)","III.59 (failures)"]],
    ["III.59", "The report cannot distinguish two failures that differ on an effective input from a perceived idea",
      ["III.59"],["III.59 (withdrawal)","III.59 (diagnosis)","III.1"]],
    ["III.49", "Every pictured determinant also contributes effectively throughout",
      ["III.49"],["III.49 (portrait)","III.49 (allocation)","III.48 (description)"]],
    ["III.50", "The alternatives assign trials to the pictured date",
      ["III.50","III.50 (reversal)"],["III.50 (forecast)","III.15","III.18"]],
    ["III.51", "Each input alone permits one movement that their combination blocks",
      ["III.51"],["III.51 (uniform)","III.51 (variation)","II.17"]],
    ["III.52", "Every suggested companion of the familiar object outranks the initial hold",
      ["III.52"],["III.52 (recall)","III.52 (delay)","III.52 (immediate)"]],
    ["III.52 (delay)", "Each positive level of hold on the familiar object is eventually undercut",
      ["III.52 (delay)"],["III.52 (recall)","III.52","II.18"]],
    ["III.58", "The observer’s designated subject is extended",
      ["III.58"],["III.53","III.58 (contributor)","III.59"]],
    ["III.58", "The earlier report allows this very exercise to be absent",
      ["III.58"],["III.53","III.58 (contributor)"]],
    ["III.53", "At baseline one input to the thought tracks affirmation of the subject’s contribution",
      ["III.53","III.58"],["III.53 (routes)","III.53 (degree)","III.53 (reflection)","II.23"]],
    ["III.42 (venues)", "The reminder has a direct channel from the giver and controls a needed condition",
      ["III.42 (venues)"],["III.42 (beginning)","III.42","III.28"]],
    ["III.43", "Only a strictly stronger friendly effort deploys the repair rules",
      ["III.43","III.44","III.44 (overlap)"],["III.43 (reply)","III.43 (rehearsal)","III.44 (winning)"]],
    ["III.44", "Use the smaller friendly gain for the history without hatred",
      ["III.44","III.44 (overlap)"],["III.43","III.44 (winning)","III.38"]],
    ["III.45 (target)", "The interpretation of a sign must identify the target",
      ["III.45 (target)","III.45"],["III.45 (outlook)","III.40","III.21"]],
    ["III.46", "Only the group name supplies the learned cue",
      ["III.46"],["III.46 (classification)","III.16","III.45"]],
    ["III.47 (inhibition)", "The signs left after interference can be tried on the same bodily disposition",
      ["III.47 (inhibition)","III.47"],["III.27","III.47 (outlook)","III.23"]],
    ["III.48 (description)", "Each active contributor makes a detectable difference to the pictured change",
      ["III.48 (description)","III.48 (budget)"],["III.48","III.22","V.2"]],
    ["III.37", "Count distinct effective controls sought on a finite panel as the strength of desire",
      ["III.37","III.38","III.39"],["III.37 (recruitment)","III.37 (monitor)","III.38 (frustration)"]],
    ["III.38 (blockage)", "The final encounter adds no exercises",
      ["III.38 (blockage)","III.38"],["III.37","III.38 (frustration)","III.39"]],
    ["III.39 (prospect)", "The other person seeks the opportunity shown",
      ["III.39 (prospect)","III.39"],["III.39 (dilemma)","III.37","III.33"]],
    ["III.40", "Each pair of explanations admits one using only their common candidates",
      ["III.40","III.41"],["III.40 (omission)","III.40 (echo)","III.41 (stranger)"]],
    ["III.41 (stranger)", "A past deed can explain these signs only through an earlier encounter",
      ["III.41 (stranger)","III.41"],["III.40","III.41 (echo)","III.16"]],
    ["III.42", "Every positive response compatible with the message identifies the giver",
      ["III.42","III.42 (message)"],["III.42 (attribution)","III.42 (beginning)","III.42 (notice)"]],
    ["III.42 (beginning)", "The action and the image are each tested against the same baseline",
      ["III.42 (beginning)","III.42 (message)"],["III.42","III.42 (attribution)","III.28"]],
    ["III.5 (network)", "Any internally supplied group retaining one constituent of a subject retains the other",
      ["III.5 (network)"],["III.5","III.4","III.6"]],
    ["III.35 (tie)", "The advantage sought is sole precedence at the earlier rank",
      ["III.35 (tie)","III.35","III.35 (loss)"],["III.35 (bond)","III.32","III.34"]],
    ["III.35", "Recalling the joint image suffices for associative credit to the rival",
      ["III.35","III.35 (loss)"],["III.35 (tie)","III.35 (bond)","III.31"]],
    ["III.36 (wish)", "The operation monitors a contribution readable to the agent",
      ["III.36 (wish)","III.36","III.36 (absence)"],["III.36 (recall)","III.15","III.28"]],
    ["III.36", "Operations begun on a common date only add to a common stock of conditions",
      ["III.36"],["III.36 (wish)","III.36 (absence)","III.36 (recall)"]],
    ["III.3 (parallel)", "Every infinite chain starting at an immediate input reaches a marked pair",
      ["III.3 (parallel)"],["III.3 (thought)","III.3 (encounter)","III.3","III.3 (body)","II.29","II.38"]],
    ["III.3 (thought)", "The answers of the body and of its idea distinguish the same histories at each setting",
      ["III.3 (thought)"],["III.3 (parallel)","III.3 (encounter)","III.3","III.3 (body)","II.29","II.38"]],
    ["III.3 (encounter)", "The answer to each bodily question determines the response at its setting",
      ["III.3 (encounter)","III.3 (thought)","III.3 (parallel)"],["III.3","III.3 (body)","II.29","II.38"]],
    ["III.3", "Every infinite chain from an immediate input visits a question in the mind’s account that is itself an immediate input to this exercise",
      ["III.3","IV.23"],["III.3 (body)","III.3 (encounter)","III.3 (strict)","III.9 (origins)","III.1"]],
    ["III.3 (strict)", "Every immediate input belongs to the conceptual ancestry of the first idea",
      ["III.3 (strict)"],["III.3 (body)","III.3","II.15 (strict)"]],
    ["III.1", "The selected test registers the power of each relevant perceived source",
      ["III.1"],["III.3","III.3 (body)","III.3 (strict)"]],
    ["III.1", "An adequate account settles the answer and each declared immediate input through the same view",
      ["III.1","III.1 (counts)","III.3"],["III.1 (isolated)","III.2","IV.2 (isolated)"]],
    ["III.2 (classes)", "Every dispensable concept can be omitted in a calculation of the target response",
      ["III.2","III.2 (gap)","III.2 (motion)","III.2 (chains)"],["III.2 (calculation)","III.2 (edges)","III.2 (decree)"]],
    ["III.2 (gap)", "The particular mind is absent in at least one state",
      ["III.2 (gap)"],["III.2","II.11 (mode)","III.2 (classes)","III.2 (chains)","III.2 (motion)"]],
    ["II.11 (mode)", "At a chosen instant of each state substance is present and the object has its actual presence",
      ["II.11 (mode)","III.2"],["II.11","II.8 (calendar)","III.2 (gap)","III.2 (classes)"]],
    ["II.11 (mode)", "Occurrences of ideas of modes with gaps agree with their dated entries",
      ["II.11 (mode)","III.2"],["II.11 (focus)","II.8 (dates)","III.2 (gap)"]],
    ["III.2 (calculation)", "All declared inputs to the recipient are modes",
      ["III.2 (calculation)"],["III.2 (classes)","III.2"]],
    ["III.2 (dates)", "The decree has the dated bodily determination as its topic",
      ["III.2 (dates)","III.2 (decree)"],["III.2","II.49"]],
    ["III.5 (parts)", "Essential parts accompany their bearer at the starting date",
      ["III.5 (parts)","III.5","III.6","IV.4 (personal loss)"],["III.4","III.7","III.8"]],
    ["III.4", "Each supplier present at the actual start admits joint renewal",
      ["III.4","III.5"],["III.6","IV.4 (personal loss)","IV.31","III.9","III.4 (loss)","III.5 (essential)","IV.1 (entries)","III.7","III.8"]],
    ["III.4 (renewal)", "A supplier present at the start and at a later date can reach the next date in a comparison preserving both natures and initial presence",
      ["III.4","III.5","III.6","III.8","IV.31"],["III.6 (return)","III.7"]],
    ["III.8", "Presence at zero and at a later date entails presence in between",
      ["III.8","III.9","IV.20 (duration)"],["III.4","III.6","III.7","III.8 (unimpeded)"]],
    ["III.6 (return)", "No nonempty subgroup omitting the subject supplies itself",
      ["III.6 (return)","IV.31"],["III.6","III.7","III.8","III.9","IV.4","III.6 (actions)"]],
    ["III.6 (withdrawal)", "No self-supplying remainder without the subject retains all its original internal suppliers",
      ["III.6 (withdrawal)","III.6","III.7","III.8","III.9","IV.4","III.6 (actions)"],["IV.31","III.6 (return)","III.6 (bypass)","III.6 (moves)","III.8 (limit)","III.6 (exchange)","III.6 (challenge)"]],
    ["III.6 (exchange)", "The closing stocks restore every pairwise proportion",
      ["III.6 (exchange)"],["III.6 (challenge)","III.6 (withdrawal)","III.6","III.7"]],
    ["III.6 (challenge)", "Supply links transmit presence at each date",
      ["III.6 (challenge)","III.6 (exchange)","III.6"],["III.6 (withdrawal)","III.6 (return)"]],
    ["III.7", "Every outgoing supply link with a path back has a test that always names its recipient",
      ["III.7","III.7 (recovery)","III.7 (constitution)","III.7 (parts)"],["III.6","III.7 (moves)","III.8"]],
    ["III.7 (parts)", "Each test of a separate recipient reports one current transmission in the bodily form",
      ["III.7 (parts)"],["II.15","II.24","III.6","III.7","III.7 (constitution)"]],
    ["III.7 (parts)", "Every infinite chain from this recipient reaches a decisive question of the body",
      ["III.7 (parts)"],["III.7","III.7 (constitution)"]],
    ["III.7 (constitution)", "Every infinite chain of inputs from the subject reaches a returning recipient",
      ["III.7 (constitution)"],["III.7","III.7 (recovery)","III.6","III.8"]],
    ["III.7 (constitution)", "Every infinite chain from a returning recipient reaches a decisive question of the subject",
      ["III.7 (constitution)"],["III.7","III.7 (recovery)","III.6"]],
    ["II.45", "An indispensable explanatory role requires its concept",
      ["II.45","II.46","II.47"],["II.45 (report)","II.47 (report)","II.49"]],
    ["II.46 (queries)", "The available comparisons are fixed across interpretations",
      ["II.46 (queries)"],["II.46","II.47","II.46 (contact)"]],
    ["II.47", "Possession means recoverable content in ideas actually perceived",
      ["II.47","II.47 (encounter)","II.47 (names)"],["II.46","II.47 (report)","IV.36 (student)"]],
    ["II.10 (essence)", "One conception of formal essences agrees with each mode and permits each omission available under any attribute of substance",
      ["II.10 (essence)"],["II.8","II.10","II.10 (modes)","II.10 (price)","II.10 (comparison)","II.11"]],
    ["II.10 (price)", "Every mode requires at least one indispensable aid for its conception",
      ["II.10 (price)","II.10 (essence)"],["II.10","II.10 (modes)","II.10 (comparison)","II.11"]],
    ["II.10 (reciprocal)", "Different objects have different causal pasts",
      ["II.10 (reciprocal)","II.32 (report)","II.49 (answer)"],["II.10","II.7","II.48 (absence)","II.34","III.6 (partners)"]],
    ["II.34 (local)", "Each consulted entry has a canonical code or is identified by its causal past and tested direct effects",
      ["II.34 (judgment)","III.6 (partners)"],["II.32","II.34","II.35","III.6"]],
    ["III.6 (partners)", "The record tests direct effects separately from effects reached through intermediaries",
      ["III.6 (partners)"],["III.6","II.32","II.34"]],
    ["II.7 (names)","Each name of an expression has a single attribute",
      ["II.7 (names)"],["II.7 (identity)","II.7 (converse)","II.7 (biconditional)"]],
    ["II.7 (biconditional)","Each conceptual requirement is itself a direct cause of the thing requiring it",
      ["II.7 (biconditional)","II.7 (acts)"],["II.7 (identity)","II.7 (converse)","II.7 (analysis)","II.7"]],
    ["II.7","For each causal edge some single input change can alter a response",
      ["II.7","II.7 (contents)","II.7 (source)","II.7 (acts)"],["II.7 (biconditional)","II.7 (analysis)","II.7 (inputs)","II.7 (cost)","II.32","V.10"]],
    ["II.7 (inputs)","Two input tables agree in their effect on a thing exactly when they agree at its idea under every common source setting",
      ["II.7 (inputs)","II.7","II.7 (contents)"],["II.7 (analysis)","II.7 (source)","II.7 (cost)","II.9","II.32"]],
    ["II.8","II.D2 · A mode and its formal essence can be conceived from exactly the same stocks",
      ["II.8"],["II.8 (mode)","II.8 (transfer)","II.8 (dates compared)","II.8 (expression)","II.8 (dates)","II.9","II.15","V.23"]],
    ["II.8 (mode)","Each attribute can be conceived with its own concept alone",
      ["II.8 (mode)","II.8 (transfer)","II.8"],["II.3","II.6","II.7","II.8 (expression)","II.8 (dates compared)"]],
    ["II.8","Adding an attribute to any finite list yields a new derivable consequence",
      ["II.8"],["II.8 (transfer)","II.8 (expression)","II.8 (calendar)","II.9"]],
    ["II.10 (reciprocal)", "II.7 analysis covers one member of the pair",
      ["II.10 (reciprocal)","II.49 (answer)","II.49 (unique)"],["II.10","II.49","II.49 (identity)"]],
    ["II.49 (answer)", "Each act and its idea can be conceived with exactly their Part I requirements",
      ["II.49 (answer)","II.49 (unique)"],["II.49","II.49 (identity)","II.49 (replay)"]],
    ["II.49 (unique)", "Acts with the same topic and polarity coincide",
      ["II.49 (unique)","II.49 (identity)","III.2 (decree)"],["II.49","II.49 (answer)","II.48","III.2 (dates)"]],
    ["II.49 (replay)", "An issued verdict uses a higher route on the intrinsic stock",
      ["II.49 (replay)"],["II.48","II.49","II.49 (evening)"]],
    ["II.40 (answer)", "Every infinite path reaches a specified earlier premise test",
      ["II.40 (answer)","II.41","II.42","II.44"],["II.40 (report)","II.41 (global)","II.43","II.44 (grounded)"]],
    ["II.43", "The answer varies somewhere in the range of histories",
      ["II.43"],["II.43 (certainty)","II.43 (report)","II.44"]],
    ["II.44", "Necessity preserves the causes used by this test",
      ["II.44","II.44 (eternity)"],["II.44 (grounded)","II.44 (rivals)","II.44 (evening)"]],
    ["II.33 (retention)", "Test the feature at its object or an effect of that object in the canonical account",
      ["II.33 (retention)","II.33","II.33 (scope)"],["II.32","II.32 (representatives)","II.33 (transfer)"]],
    ["II.32", "Full agreement of explanatory predecessors counts as truth",
      ["II.32","II.33","II.34","II.35","II.36"],["II.32 (report)","II.32 (truth)","II.32 (representatives)","II.33 (retention)","II.33 (scope)","II.41 (global)","IV.1 (entries)"]],
    ["II.34", "The perceived idea draws on an initial act and its answers are determined by the source and constitutive inputs",
      ["II.34","II.34 (scale)","II.35 (correction)"],["II.34 (tests)","II.34 (judgment)","II.35"]],
    ["II.35", "Paired active inputs use the same test scale",
      ["II.35","II.35 (correction)"],["II.34","II.35 (judgment)","II.35 (encounter)"]],
    ["II.36 (self)", "Equal object answers yield equal answers at the idea for every common source setting",
      ["II.36 (self)","II.36 (two perceptions)"],["II.36","II.36 (total)","II.35 (correction)"]],
    ["II.34 (judgment)", "Every chain for the specified answer meets a readable earlier test at the first idea",
      ["II.34 (judgment)"],["II.34","II.34 (record)","II.34 (local)","II.35"]],
    ["II.35 (judgment)", "The prompting image is an available singular mode of thought",
      ["II.35 (judgment)","II.35 (encounter)"],["II.35","II.35 (stocks)","II.35 (freedom)","IV.1 (entries)"]],
    ["II.37", "Every dated manifestation of the inhabited kind has a bearer in the whole or a part",
      ["II.37"],["II.37 (separation)","II.37 (inseparable)","II.38"]],
    ["II.38 (mark)", "The affection combines sampled values into a mark distinguishing equal pairs",
      ["II.38","II.38 (profiles)"],["II.39","II.38 (report)","II.41 (global)"]],
    ["II.39", "The observed mark has just one possible equal input pair under the physical law",
      ["II.39","II.39 (aptitude)"],["II.39 (occasion)","II.38","II.43"]],
    ["II.28", "An affected part supplies an indispensable input or the external body can be present without the recipient exercising",
      ["II.28"],["II.24 (constitutive acts)","II.28 (profiles)","II.28 (inputs)","II.29"]],
    ["II.27 (formation)", "Each individual name is assigned a single attribute when comparing different orders of ideas",
      ["II.27 (formation)","II.29"],["II.27","II.28","II.29 (identity)","II.29 (profiles)","II.29 (all orders)"]],
    ["II.24 (exchange)", "Form and surroundings exhaust the observer’s report",
      ["II.24","II.28 (profiles)","II.28 (scholium)","II.29 (joint test)"],["II.24 (extra reading)","II.25","II.28","II.29"]],
    ["II.25 (responses)", "A prior singular cause contributes and one untested movement can vary independently",
      ["II.25","II.26 (corollary)","II.27","II.28 (profiles)","II.29 (profiles)"],["II.28","II.29","II.25 (coupling)","II.26","II.29 (corollary)","II.25 (report)"]],
    ["II.26 (removal)", "Removal introduces no tested response and preserves independent exercises",
      ["II.26","II.26 (corollary)"],["II.25","II.26 (image)","II.27"]],
    ["II.30 (one date)", "On each chain whose objects share the loss one earlier object can reproduce a later occurrence under the same report",
      ["II.30 (one date)"],["II.30 (ideas)","II.30 (past)","II.30","II.31"]],
    ["I.29 (selection)", "Use one history per test across all actors",
      ["I.29 (selection)","II.31 (two dates)","II.31 (same rule)"],["I.29","II.30","II.31","II.31 (comparison)"]],
    ["II.31 (two dates)", "The rule tests the immediate supplier today and at the preceding date",
      ["II.31 (two dates)","II.31 (same rule)"],["I.29 (selection)","II.31","II.31 (comparison)"]],
    ["II.31 (same rule)", "Compare a common endpoint with all finite endpoints under the same rule",
      ["II.31 (same rule)"],["II.31 (two dates)","II.31 (comparison)","II.31 (corollary)"]],
    ["II.30 (access)", "Every immediate mental cause supplies the same date test as one of the inputs",
      ["II.30 (access)","II.31 (explanation)"],["II.30","II.31","II.31 (two dates)","II.31 (same rule)"]],
    ["II.31 (explanation)", "The act of an idea records the dates of its occurrence",
      ["II.31 (explanation)"],["II.30 (access)","II.40","II.40 (act)","II.31 (same rule)"]],
    ["II.30 (open dates)", "The current inventory fixes the view",
      ["II.30","II.31"],["II.30 (sources)","II.30 (joint inputs)","II.31 (contributors)"]],
    ["II.30 (sources)", "The initial inventory agrees with presence in the causal account",
      ["II.30 (sources)","II.30 (joint inputs)","II.31 (contributors)"],["II.30","II.31","II.30 (warning)"]],
    ["II.30 (joint inputs)", "Every input to an actual joint rule is necessary for the effect",
      ["II.30 (joint inputs)"],["II.30 (sources)","II.31 (contributors)","II.30","II.31"]],
    ["II.31 (contributors)", "Two different joint rules can produce one affection",
      ["II.31 (contributors)"],["II.30 (sources)","II.30 (joint inputs)","II.31 (same rule)"]],
    ["II.30 (governed acts)", "Whole instants may be rearranged after observation provided every original instant still occurs somewhere",
      ["II.30 (governed acts)","II.31 (fixed perceptions)"],["II.30 (past)","II.30","II.31","II.31 (two dates)"]],
    ["II.30 (past)", "Future inventories obey the stated laws at each date with no further law connecting dates",
      ["II.30 (past)","II.30 (calendars)","II.31 (comparison)"],["II.30","II.31","II.31 (corollary)"]],
    ["II.30 (calendars)", "Keep the observer and the initial record fixed when comparing completions",
      ["II.30 (calendars)","II.31 (comparison)"],["II.30 (past)","II.30","II.31"]],
    ["II.30 (open dates)", "Some history with this inventory eventually loses all direct sources",
      ["II.30","II.31","II.31 (corollary)"],["II.30 (renewal)","II.30 (warning)","II.31 (report)","II.30 (past)","II.30 (calendars)","II.31 (comparison)"]],
    ["II.20 (source)", "At the first idea, equal answers on the corresponding inputs give equal answers at its idea for any shared source setting",
      ["II.20 (source)","II.20 (suppliers)"],["II.20","II.20 (aligned)","II.19 (contributors)","II.20 (omission)"]],
    ["II.20","Each substance is present at every instant selected by the clock",
      ["II.20"],["II.9","II.20 (aligned)","II.20 (choices)","II.20 (dates)","II.20 (obstruction)","II.23 (calendar)"]],
    ["II.20 (dates)", "The clock records the thought and its idea accurately in every world",
      ["II.20 (dates)","II.43","II.43 (path)","II.43 (occurrence)"],["II.20","II.43 (certainty)"]],
    ["II.20 (chains)", "Finite analysis covers the mode and its idea",
      ["II.20 (choices)","II.20 (steps)","II.22 (rules)","II.23 (calendar)"],["II.20","II.20 (report)","II.20 (obstruction)","II.21","II.22","II.23"]],
    ["II.22 (exercise)", "The selected perceptions include the act being reflected upon",
      ["II.22 (exercise)","II.23 (reflection)"],["II.21 (union)","II.22 (direct input)","II.23 (silence)","II.19","II.23"]],
    ["II.22 (direct input)", "Equal answers at the event’s idea give equal answers at the next level for each common source setting",
      ["II.22 (direct input)"],["II.22 (exercise)","II.21 (union)","II.23 (reflection)","II.23"]],
    ["II.21 (individual)", "Use the extended source and the current attribute to identify an expression",
      ["II.21","II.22","II.23","II.21 (union)","II.22 (exercise)","II.23 (reflection)"],["II.20","II.21 (report)","II.21 (reflection)","II.23 (report)"]],
    ["II.22", "An exercised bodily contribution has a corresponding causal path in thought",
      ["II.22","II.23","III.9 (access)"],["III.9","III.9 (origins)","III.54","II.22 (exact test)","II.22 (rules)","II.22 (removal)","II.23 (calendar)","III.9 (moves)"]],
    ["II.23", "The body and its idea agree in presence across the observer’s alternatives",
      ["II.23"],["II.19","II.23 (report)","II.23 (transfer)","II.23 (calendar)","III.53 (reflection)"]],
    ["II.16 (contact)", "The given affection has a named external contributor distinct from the receiving body",
      ["II.16 (contact)","II.17 (absence)","II.17 (history)"],["II.17 (causal chain)","II.16","II.14","II.16 (three inputs)","II.17","II.17 (exchange)"]],
    ["II.17 (distinctions)", "Equal answers at both affections yield equal answers at their ideas for every common source setting",
      ["II.17 (distinctions)"],["II.17 (absence)","II.17 (exchange)","II.16 (contact)","II.17"]],
    ["II.17 (duration)", "Incoming carriers replace losses of each relevant mark before exclusion",
      ["II.17 (duration)"],["II.17","II.17 (return)","II.18","II.19"]],
    ["II.17 (motion)", "Four reflectors bound the path and the particle travels freely between contacts",
      ["II.17 (motion)","II.17 (return)"],["II.17","II.17 (duration)","II.18"]],
    ["II.18 (companions)", "At the original affection each supplier has an input whose silence fixes every answer at a given source",
      ["II.18 (companions)","II.18 (immediate)"],["II.17 (history)","II.18 (cue test)","II.18 (selection)","II.18 (ambiguity)","II.18"]],
    ["II.18 (cue test)", "The same exchange of input roles applies to every comparison and undoes itself",
      ["II.18 (cue test)","II.18 (immediate)"],["II.18 (companions)","II.18 (ambiguity)","II.18","III.14"]],
    ["II.18 (archive)", "All matching impressions release their surviving marks together",
      ["II.18 (archive)","II.18","III.14","III.15","III.16"],["II.18 (immediate)","II.18 (report)","II.17","III.14 (pair)","III.52 (immediate)"]],
    ["II.19 (contributors)", "Postulate IV gives two distinct extended modes other than the body whose inputs can each affect its response",
      ["II.19 (contributors)","II.19","II.20 (suppliers)"],["II.20 (source)","II.19 (first act)","II.19 (changes)","II.19 (two reports)","II.19 (signals)","II.23"]],
    ["II.19 (changes)", "For each selected idea of a proper extended object, equal answers at the object imply equal mental answers at each shared source setting",
      ["II.19 (changes)","II.19"],["II.13","II.19 (contributors)","II.19 (signals)","II.23"]],
    ["II.19 (interruption)", "The unaided information can stay fixed when at most one supplier acts",
      ["II.19 (interruption)","II.19 (signals)","II.19 (positive evidence)","II.23","II.23 (calendar)"],["II.19","II.19 (supplies)","II.19 (report)","II.23 (report)","III.53"]],
    ["II.14", "Postulate III supplies distinct changes in this body with inputs from it and another extended individual",
      ["II.14"],["II.16 (contact)","II.14 (dates)","II.14 (replacement)","II.14 (trials)","III.11 (trials)"]],
    ["II.14 (dates)", "The locus of each bodily change is specified independently of its contributors",
      ["II.14 (dates)","II.14","II.16 (contact)","II.17 (absence)"],["II.12 (input)","II.13","II.14 (replacement)","II.14 (trials)"]],
    ["II.14 (trials)", "Postulate III supplies a family of distinct affections from external bodies",
      ["II.14 (trials)","III.11 (trials)"],["II.14","II.14 (responses)","II.14 (family)","II.14 (report)","II.15","III.11 (scales)"]],
    ["II.14 (extension)", "Every earlier occasion remains available",
      ["II.14 (extension)"],["II.14","II.14 (reversal)","III.11 (extras)"]],
    ["II.15 (last step)", "Every direct requirement of the whole is detectable at some finite depth",
      ["II.15 (last step)","II.15 (strict)","II.24 (strict)","III.3 (strict)"],["III.3","III.3 (body)","III.9 (origins)","II.15","II.24","II.28","II.15 (given)","II.15 (components)","II.15 (formation)","II.15 (prediction)"]],
    ["II.15 (components)", "Levels increase from components to the whole and never decrease along requirements",
      ["II.15 (components)","II.15 (strict)","II.24 (strict)","III.3 (strict)"],["III.3","III.3 (body)","III.9 (origins)","II.15","II.24","II.28","II.15 (formation)"]],
    ["II.15 (sufficiency)", "Equal physical answers give equal answers at the idea for every common source setting at the tested whole",
      ["II.15 (sufficiency)","II.15","II.24 (additional inputs)"],["II.24 (constitutive acts)","II.24 (two parts)","II.13","II.16 (contact)","II.17 (absence)","II.15 (necessity)","II.15 (constituents)","II.15 (extra input)","II.15 (rules)","II.24","III.3"]],
    ["II.15 (necessity)", "At least two distinct bodily parts lie outside the background and each is needed in every collection determining the bodily answers",
      ["II.15 (necessity)","II.15 (constituents)","II.15 (sufficiency)","II.15","II.24 (constitutive acts)","II.24 (additional inputs)"],["II.13","II.15 (extra input)","II.15 (rules)"]],
    ["II.15 (rules)", "Counting the component ideas required to display a complete rule gives an account of mental composition",
      ["II.15 (rules)","II.15 (strict)","II.24","II.28 (profiles)","III.3"],["II.28","II.15","II.13","II.15 (formation)","II.15 (components)"]],
    ["III.11 (extras)", "The count of other perceptions stays fixed",
      ["III.11 (extras)"],["III.11","III.11 (counts)","III.11 (trials)","II.14"]],
    ["II.9 (shared inputs)", "Every change of answer at a thing is detectable at its idea on the copied inputs with some common source setting",
      ["II.9 (shared inputs)","II.9 (paired chains)","II.9","II.12 (input)","II.12 (mind)","II.20 (aligned)","II.20"],["II.7","II.9 (test)","II.9 (choice)","II.9 (limits)","II.20 (obstruction)","II.20 (choices)"]],
    ["II.9 (occurrence)", "Dated ideas and their objects occur together",
      ["II.9 (occurrence)","II.9 (paired chains)","II.9","II.9 (choice)"],["II.8","II.8 (dates)","II.9 (limits)"]],
    ["II.9 (choice)", "Whenever a relevant idea has a live cause, one such cause is an idea of a mode that can be absent",
      ["II.9 (choice)","II.20 (chains)","II.20 (choices)","II.23 (calendar)","II.30 (one date)"],["II.9","II.20","II.9 (all sources)","II.9 (comparison)","II.9 (selection)","II.9 (paths)","II.20 (comparison)","II.20 (dates)","II.43"]],
    ["II.9 (all sources)", "All declared sources of these ideas are ideas of modes that can be absent",
      ["II.9 (all sources)","II.30 (ideas)","II.31 (comparison)"],["II.30 (one date)","II.30 (calendars)","II.9","II.20 (chains)","II.20","II.43","II.9 (comparison)","II.9 (selection)","II.9 (paths)"]],
    ["II.9 (comparison)", "Among available causes of each relevant idea one is a designated idea whose entry at the comparison would imply occurrence",
      ["II.9 (comparison)","II.20 (comparison)"],["II.9","II.9 (selection)","II.9 (paths)","II.20 (chains)"]],
    ["II.11 (omissions)", "Any two living states admit a living state retaining only acts exercised in both",
      ["II.11 (omissions)","II.11 (first act)","II.11 (object)","II.11","II.12 (mind)"],["II.12 (input)","II.11 (limits)","II.11 (priority)","II.11 (focus)","II.12"]],
    ["II.11", "Separation by a closed scope within a kind is recorded as limitation",
      ["II.11"],["II.11 (object)","II.11 (first act)","II.11 (limits)","II.12"]],
    ["II.11 (priority)", "Priority among constitutive ideas is well founded",
      ["II.11 (priority)","II.11 (absence)"],["II.10","II.11 (given)","II.11 (focus)","II.12","II.13"]],
    ["II.11 (priority)", "The object of each minimal idea can be absent",
      ["II.11 (priority)","II.11 (focus)","II.12"],["II.11 (absence)","II.12 (report)"]],
    ["II.13 (effects)", "The probe covers every proposed object of this mind",
      ["II.13 (effects)","II.13 (trace)","II.13 (profiles)"],["II.13 (sensation)","II.14 (family)"]],
    ["II.12 (input)", "An event in the object occurs and is sensitive to an input from that object",
      ["II.12 (input)","II.12 (mind)"],["II.12 (exercise)","II.12 (contrast)","II.11 (object)","II.12"]],
    ["II.12", "Every input active for the event stays active at fixed information of the first idea",
      ["II.12","II.13 (profiles)","II.13 (joint)","II.14 (family)"],["II.12 (input)","II.12 (mind)","II.12 (report)","II.13 (sensation)","II.13 (report)","II.14 (report)"]],
    ["II.13 (variation)", "Bodies can vary independently",
      ["II.13 (variation)","II.13 (joint)"],["II.13 (profiles)","II.13 (sensation)","II.13 (trace)"]],
    ["II.11 (first act)", "For any two distinct constituent ideas some living state lacks at least one",
      ["II.11 (first act)","II.11 (object)","II.11"],["II.13","II.13 (presence)","II.13 (kinds)"]],
    ["II.13 (presence)", "Every other eligible individual in either permitted kind can exist at an instant of bodily absence",
      ["II.13 (presence)","II.13","II.14 (dates)","II.14","II.15 (constituents)","II.15"],["II.15 (necessity)","II.15 (rules)","II.14 (trials)","II.13 (production)","II.13 (kinds)","II.13 (tied)","II.13 (profiles)","II.20"]],
    ["II.13 (kinds)", "Every mode occurs at some date",
      ["II.13 (kinds)","II.13"],["II.13 (presence)","II.13 (tied)","I.36","II.12 (input)"]],
    ["II.13 (profiles)", "A rival sharing an output expresses some power beyond the body",
      ["II.13 (profiles)"],["II.13 (effects)","II.13 (trace)","II.14 (family)"]],
    ["I.8 (scholium 1)", "For each respect some state accepts only manifestations at least that demanding",
      ["I.8 (scholium 1)"],["I.8","I.8 (degrees)","I.8 (one world)","I.11"]],
    ["I.8 (independent)", "For a limit to count under D2 the limiter must be conceivable without what it limits",
      ["I.8 (independent)"],["I.8","I.8 (independence)","I.8 (kind)","I.11"]],
    ["I.8 (one world)", "In one designated state substances present together that share an attribute are identical",
      ["I.8 (one world)"],["I.8","I.8 (possibility)","I.8 (countermodels)","I.8 (boundary)"]],
    ["I.12", "If the whole survives, at least one piece must be intelligible using only the pieces",
      ["I.12"],["I.12 (survival)","I.12 (cover)","I.12 (link)","I.13 (modes)","I.13 (scholium)"]],
    ["I.12 (joint)", "The intersection of two sufficient stocks suffices",
      ["I.12 (joint)"],["I.12","I.12 (conception)","I.12 (examples)"]],
    ["I.13 (scholium)", "Strict enlargement within a retained attribute suffices for one substance to limit another",
      ["I.13 (scholium)"],["I.13","I.13 (examples)","I.13 (partition)","I.12 (cover)"]],
    ["I.13", "A division must exhaust the whole, so if every piece loses substantial nature the whole ceases to exist",
      ["I.13","I.13 (corollary)"],["I.13 (modes)","I.13 (scholium)","I.14"]],
    ["III.37 (acts)", "Different changed tests call for different useful acts",
      ["III.37 (acts)","III.37 (steps)","III.44 (winning)","III.44 (necessity)","IV.18 (paired)","IV.18 (final)"],
      ["III.37 (recruitment)","III.37 (scale)","III.38 (frustration)","III.43 (rehearsal)","III.44 (credit)","IV.18 (stimulus)"]],
    ["III.37 (steps)", "Mental power is positive even at the lowest level",
      ["III.37 (steps)","IV.18 (final)"],["III.37 (recruitment)","III.37 (acts)","IV.18 (paired)"]],
    ["III.37 (scale)", "Both responses have the same positive multiplier",
      ["III.37 (scale)","III.39 (scale)","III.43 (scale)","III.44 (credit)","III.56 (intensity)","III.57 (intensity)","IV.33 (intensity)","IV.15 (sources)","IV.18 (stimulus)"],
      ["III.37 (recruitment)","III.37 (acts)","III.38 (frustration)","III.39 (dilemma)","III.39 (units)","III.43 (rehearsal)","III.44 (winning)","III.56 (grouping)","III.57 (roles)","IV.33 (exposure)","IV.18 (paired)"]],
    ["III.42 (praise)", "Praise for this deed comes with recognizable signs of unearned love",
      ["III.42 (praise)"],["III.42 (notice)","III.42 (motive)","III.42 (intention)","III.42 (refinement)","III.42 (silence)"]],
    ["III.42 (intention)", "Judge the response by the love the recipient thinks the giver felt",
      ["III.42 (intention)","III.42 (praise)"],["III.42 (refinement)","III.42 (motive)","III.42 (notice)"]],
    ["III.42 (evidence)", "The verdict fits at least one reception consistent with the signal",
      ["III.42 (evidence)","III.42 (notice)","III.42 (refinement)","III.42 (motive)","III.42 (silence)"],
      ["III.42 (effort)","III.42 (credit)","III.42 (shortfall)","III.41 (echo)"]],
    ["III.42 (silence)", "The signal distinguishes delivery from silence",
      ["III.42 (silence)"],["III.42 (notice)","III.42 (evidence)","III.42 (refinement)","III.39 (dilemma)"]],
    ["III.42 (refinement)", "A later report can distinguish any of the present possibilities",
      ["III.42 (refinement)"],["III.42 (notice)","III.42 (evidence)","III.42 (silence)"]],
    ["III.40 (signs)", "Credit an external person if adding them to some finite group can restore the direction of feeling",
      ["III.40 (echo)","III.40 (split)","III.41 (echo)","III.41 (meeting)","III.43 (rehearsal)","III.45 (outlook)","IV.34 (attack)","IV.71"],
      ["III.27 (display)","III.40 (sources)","III.41 (sources)","III.45 (source)"]],
    ["III.41 (meeting)", "The other person has never seen me before this meeting",
      ["III.41 (meeting)"],["III.16 (features)","III.40 (echo)","III.41 (echo)","IV.71"]],
    ["III.40 (sources)", "Only the two participants are candidates for causing the response",
      ["III.40 (sources)","III.41 (sources)","III.45 (source)"],
      ["III.40 (echo)","III.41 (echo)","III.43 (rehearsal)","III.45 (outlook)","IV.34 (attack)","IV.71"]],
    ["IV.34 (attack)", "Each forecasted injury has the size of the sadness directed at that person",
      ["IV.34 (attack)"],["III.40 (echo)","III.41 (echo)","III.45 (outlook)","IV.71"]],
    ["III.39 (fear)", "An alternative must be chosen before the uncertainty is resolved",
      ["III.39 (fear)","III.39 (dilemma)","III.39 (units)","III.39 (scale)","III.42 (credit)","III.42 (silence)","IV.18 (help)","IV.34 (attack)","IV.45 (mixed)","IV.46 (choice)","IV.71"],
      ["III.39 (aim)","III.39 (net)","III.37 (recruitment)","III.42 (notice)","IV.18 (paired)"]],
    ["III.39 (aim)", "Every compatible forecast must serve the intended end",
      ["III.39 (aim)","III.39 (dilemma)","III.39 (units)","III.42 (effort)","III.42 (evidence)","III.42 (notice)","III.42 (silence)","IV.18 (help)"],
      ["III.39 (fear)","III.39 (scale)","III.42 (credit)","IV.34 (attack)"]],
    ["III.39 (units)", "For love, equal steps above and below every interior baseline carry equal changes of mental power",
      ["III.39 (units)","IV.18 (help)"],["III.39 (dilemma)","III.39 (scale)","IV.18 (paired)"]],
    ["III.36 (memory)", "The remembered object can itself trigger a fresh association",
      ["III.36 (memory)","III.36 (recall)","III.36 (once)","III.36 (cues)","III.36 (dates)","III.36 (plans)"],
      ["III.15 (features)","III.28 (means)","III.36 (assumption)"]],
    ["III.36 (recall)", "The original gains remain unblocked when the scene is pictured",
      ["III.36 (recall)","III.36 (once)","III.36 (cues)","III.36 (dates)","III.36 (plans)"],
      ["III.36 (memory)","III.36 (assumption)","III.12"]],
    ["III.36 (once)", "There was only one earlier delight in the object",
      ["III.36 (once)"],["III.36 (memory)","III.36 (recall)","III.36 (cues)","III.36 (plans)"]],
    ["III.36 (cues)", "The observer can hold selected positive details fixed in the forecast",
      ["III.36 (cues)"],["III.36 (recall)","III.36 (once)","III.36 (plans)"]],
    ["III.36 (dates)", "The observer can distinguish presence from absence on the first date",
      ["III.36 (dates)"],["III.36 (recall)","III.36 (once)","III.36 (cues)","III.36 (plans)"]],
    ["III.36 (plans)", "Any two available plans can be combined while preserving what each secures",
      ["III.36 (plans)"],["III.28 (means)","III.36 (recall)","III.36 (once)","III.36 (cues)"]],
    ["III.31 (backing)", "The new occasion can survive the loss of every old ground",
      ["III.31 (backing)","III.31 (desire)","III.35 (pursuit)","III.35 (bond)","V.20"],
      ["III.27 (display)","III.31 (scale)","III.35 (scale)","V.20 (letter)","V.20 (scale)"]],
    ["III.31 (desire)", "The attributed feeling supplies a motive for the same project",
      ["III.31 (desire)","III.35 (pursuit)","III.35 (bond)"], ["III.31 (backing)","III.34 (forecast)","V.20"]],
    ["III.35 (bond)", "A matching bond removes a more joyful exclusive forecast",
      ["III.35 (bond)"], ["III.35 (pursuit)","III.34 (comparison)","III.35 (scale)","V.20"]],
    ["V.20", "Different companions supply separately removable grounds",
      ["V.20"], ["V.20 (letter)","V.20 (scale)","III.31 (backing)","III.35 (bond)"]],
    ["III.21 (comparison)", "At least one question changes its answer whenever the pictured capacity changes",
      ["III.21 (comparison)", "III.23 (comparison)"],
      ["III.21 (outlook)", "III.22 (outlook)", "III.23 (outlook)", "III.24 (outlook)", "III.21 (finite)", "III.23 (precision)", "III.47 (outlook)"]],
    ["III.53 (first)", "Earlier evidence left the presence of the subject open",
      ["III.53 (first)","III.58 (judgment)","III.58 (effect)","V.15"],["III.53 (reflection)","III.53 (capacity)","III.59 (diagnosis)"]],
    ["III.54 (positive)", "Pursued images use only conjunctions and alternatives among acts",
      ["III.54 (positive)"],["III.54 (intention)","III.55 (distinction)","III.55 (movement)","IV.53"]],
    ["III.55 (lost act)", "The entire goal fails in the later repertoire",
      ["III.55 (distinction)","III.55 (movement)","III.55 (report)","III.59 (task)","IV.53"],
      ["III.54 (intention)","III.55 (balance)","III.59 (diagnosis)","IV.53 (error)"]],
    ["III.55 (movement)", "Each relevant act initially has an enabling bodily movement",
      ["III.55 (movement)","III.55 (report)"],["III.55 (distinction)","III.55 (balance)","III.55 (lost act)","IV.53"]],
    ["IV.53 (humility)", "Within the current report this effect preserves the answers required by the plan",
      ["IV.53 (humility)"],["IV.53","IV.53 (error)","III.55 (distinction)","III.59 (diagnosis)"]],
    ["IV.23 (virtue)", "Virtuous acts are active in the relevant respect",
      ["IV.23 (virtue)"],["IV.23 (report)","IV.53","III.59 (diagnosis)"]],
    ["III.59 (active)", "Every produced effect of the idea is active",
      ["III.59 (active)"],["III.59 (effects)","III.59 (origin)","III.59 (task)"]],
    ["III.59 (effects)", "Among cases still compatible with the report the effects together distinguish the earlier evidence",
      ["III.59 (effects)","III.59 (origin)","III.59 (active)"],["III.59 (diagnosis)","III.59 (task)","III.58 (effect)"]],
    ["III.59 (diagnosis)", "An active transition admits an adequate judgment and preserves the earlier evidence",
      ["III.58 (judgment)","III.59 (diagnosis)","IV.53"],["III.55 (distinction)","III.59 (effects)","III.59 (task)"]],
    ["III.50 (outcomes)", "Any rival outcome compatible with the evidence counts as uncertainty",
      ["III.50 (evidence)","III.50 (companion)","IV.47 (prospect)"],["III.50 (forecast)","IV.47 (image)","IV.47 (turn)"]],
    ["IV.33 (cue)", "Compare the gain and loss at a single common cue",
      ["IV.33 (cue)"],["IV.33 (exposure)","III.56 (grouping)","III.57 (roles)"]],
    ["III.56 (cue)", "Only the tested cue can reach the body in each trial",
      ["III.56 (grouping)","III.56 (joy)","III.56 (desire)","III.57 (roles)","III.57 (pooled)","IV.33 (exposure)"],
      ["III.56 (effect)","III.56 (intensity)","III.57 (ideas)","III.57 (settings)","IV.33 (intensity)"]],
    ["III.56 (joint)", "The effects together recover the external object",
      ["III.56 (joint)"],["III.56 (grouping)","III.56 (effect)","III.57 (roles)","IV.33 (exposure)"]],
    ["III.56 (desire)", "The feeling supplies a setting for the same subject",
      ["III.56 (desire)"],["III.56 (grouping)","III.56 (awareness)","III.57 (finite)","IV.33 (exposure)"]],
    ["III.57 (settings)", "Allow arbitrary reassignments of settings under the same action laws",
      ["III.57 (settings)"],["III.57 (finite)","III.57 (roles)","III.56 (desire)"]],
    ["III.57 (degree)", "Measure difference by a positive whole number for each test on which the profiles disagree",
      ["III.57 (degree)"],["III.57 (roles)","III.57 (pooled)","III.57 (ideas)","IV.33 (exposure)"]],
    ["III.57 (ideas)", "Each movement follows a common rule depending only on its own earlier availability",
      ["III.57 (ideas)"],["III.57 (amount)","III.57 (roles)","III.55 (balance)"]],
    ["III.51 (histories)", "Each pair of bodily dispositions can occur together and successively",
      ["III.51 (variation)","IV.33 (exposure)","IV.33 (intensity)"],["III.56 (grouping)","III.57 (roles)","III.51 (movement)","III.51 (gain)","III.51 (example)"]],
    ["III.52 (immediate)", "Recognizing an object can recall its companions even when attention selects a novel feature",
      ["III.52 (immediate)","III.52 (release)"],["III.52 (features)","III.52 (bonus)","II.18"]],
    ["IV.55 (rank)", "Greatest means that neither end of the discrepancy can move farther outward",
      ["IV.55","IV.55 (gaps)","IV.56","IV.56 (interval)"],["IV.55 (bound)","IV.56 (budget)","IV.56 (minimum)","IV.57"]],
    ["IV.56", "For the minimum, every varying contribution reveals at least one informative increasing distinction about power among those cases",
      ["IV.56"],["IV.55","IV.56 (disclosure)","IV.56 (interval)","IV.56 (middle)"]],
    ["IV.56 (interval)", "The evidence omits no realized intermediate rank between two possible ranks",
      ["IV.56 (interval)"],["IV.55 (gaps)","IV.56","IV.56 (minimum)","IV.56 (middle)"]],
    ["IV.57 (choice)", "Model self-love by choosing the most pleasing compatible self-image, with pleasure strictly increasing in the rating",
      ["IV.55 (ceiling)","IV.56 (middle)","IV.57 (selection)","IV.57"],["IV.55","IV.56","IV.57 (score)","IV.57 (mean)"]],
    ["IV.57 (backing)", "The listener perceives the external visitor as a cause of the change",
      ["IV.57 (backing)","IV.57"],["IV.57 (choice)","IV.57 (selection)","IV.57 (mean)"]],
    ["IV.47 (affect)", "The subject feels the consequences of both live possibilities",
      ["IV.47 (affect)"],["IV.47 (value)","IV.47 (image)","IV.47 (prospect)","IV.50","III.50 (forecast)"]],
    ["IV.47 (turn)", "Measure successive changes from the preceding image and count joy and pain separately",
      ["IV.47 (image)","IV.47 (prospect)"],["IV.47 (affect)","III.50 (companion)","III.19 (options)","III.20 (options)"]],
    ["III.45 (outlook)", "Replay only signs familiar to the observer in both people",
      ["III.45 (outlook)","III.45 (thresholds)","III.46 (hostility)"],["III.45 (filter)","III.40 (echo)","III.46 (classification)"]],
    ["III.16 (background)", "The subject credits a cue exactly when it makes a difference to recall",
      ["III.16 (contrast)","III.46 (classification)","III.46 (hostility)"],["III.16 (features)","III.46 (recognition)","III.45 (outlook)"]],
    ["III.46 (ambiguity)", "Only one name has been paired with this feeling",
      ["III.46 (ambiguity)"],["III.46 (classification)","III.46 (background)","III.46 (hostility)"]],
    ["III.47 (memory)", "The remembered report lowers the power pictured in the hostile image",
      ["III.47 (memory)","III.47 (comparison)"],["III.47 (outlook)","III.47 (combination)"]],
    ["III.49 (shares)", "Hold total credit fixed across the two images",
      ["III.49 (shares)"],["III.49 (allocation)","III.49 (threshold)","V.5"]],
    ["III.22 (outlook)", "The observer retains a description naming the actor when feeling the response",
      ["III.22 (outlook)", "III.24 (outlook)", "III.45 (filter)"], ["III.45 (outlook)", "III.21 (outlook)", "III.23 (outlook)", "III.25 (outlook)", "III.26 (outlook)", "III.47 (outlook)", "III.22 (scale)"]],
    ["III.26 (outlook)", "The questions distinguish the two states in this encounter",
      ["III.22 (outlook)", "III.24 (outlook)", "III.25 (outlook)", "III.26 (outlook)", "III.43 (rehearsal)", "III.45 (filter)", "III.47 (combination)"],
      ["III.45 (outlook)", "III.47 (outlook)", "III.19 (options)", "III.20 (options)", "III.21 (outlook)", "III.23 (outlook)", "III.25 (scale)", "III.26 (scale)", "III.27 (display)"]],
    ["III.21 (outlook)", "Each answered question contributes a distinct occasion for picturing the person",
      ["III.21 (outlook)", "III.23 (outlook)", "III.45 (outlook)", "III.47 (outlook)", "III.23 (finite)"],
      ["III.19 (options)", "III.20 (options)", "III.21 (scale)", "III.23 (scale)", "III.23 (precision)"]],
    ["III.43 (possibility)", "A way of carrying out each helpful act can be chosen independently",
      ["III.43 (possibility)"],["III.43 (rehearsal)","III.43 (projects)","III.43 (erasure)","III.44 (winning)"]],
    ["III.43 (erasure)", "The helpful acts bring back no feature paired with the injury",
      ["III.43 (erasure)","III.44 (winning)","III.44 (necessity)","IV.46 (reception)"],
      ["III.43 (rehearsal)","III.43 (possibility)","III.43 (scale)","III.44 (recovery)","IV.46 (choice)"]],
    ["III.44 (winning)", "Credit relief to anyone whose signs can turn a losing or tied effort into a winner",
      ["III.44 (winning)","IV.46 (reception)"],["III.43 (rehearsal)","III.44 (necessity)","III.44 (recovery)","III.44 (credit)","IV.46 (choice)"]],
    ["III.44 (relief)", "Hold the reminders of both projects fixed while varying the friendly signs",
      ["III.44 (relief)"],["III.43 (rehearsal)","III.44 (winning)","III.44 (necessity)","III.44 (credit)","IV.46 (reception)"]],
    ["III.44 (necessity)", "Credit relief only to someone needed for every successful reconstruction",
      ["III.44 (necessity)"],["III.44 (winning)","III.44 (recovery)","IV.46 (reception)"]],
    ["III.43 (erasure)", "No independent cue recalls the hurt",
      ["III.43 (erasure)", "III.44 (winning)", "III.44 (necessity)", "IV.46 (reception)"],
      ["III.43 (rehearsal)", "III.43 (memory)", "III.44 (credit)", "IV.46 (choice)", "III.44 (addition)"]],
    ["III.44 (credit)", "The former enemy receives credit for the relief",
      ["III.44 (credit)"], ["III.44 (winning)", "III.38 (frustration)", "III.43 (erasure)", "IV.46 (choice)"]],
    ["III.38 (endpoint)", "Compare the same endpoint with and without the prior attachment",
      ["III.38 (endpoint)", "III.44 (winning)", "III.44 (credit)"],
      ["III.38 (frustration)","III.38 (comparison)","III.38 (scale)", "III.43 (rehearsal)", "III.43 (erasure)", "IV.46 (balance)"]],
    ["III.38 (aims)", "The recipient’s joy registers during the former attachment",
      ["III.38 (aims)","III.38 (survival)","III.38 (blame)","III.38 (frustration)","III.38 (comparison)"],
      ["III.21 (outlook)","III.23 (outlook)","III.33 (forecast)","III.38 (endpoint)","III.38 (scale)"]],
    ["III.38 (blame)", "The recipient’s joy still registers after the injury",
      ["III.38 (blame)","III.38 (frustration)","III.38 (comparison)"],["III.38 (aims)","III.38 (survival)","III.38 (endpoint)"]],
    ["III.38 (frustration)", "The injury on its own opens no possibility outside the neutral repertoire",
      ["III.38 (frustration)","III.38 (comparison)"],["III.38 (survival)","III.38 (blame)","III.38 (endpoint)","III.44 (winning)"]]
  ]) {
    await search(reading);
    await page.getByText(premise, {exact:true}).click();
    for (const key of [...affected,...intact]) {
      await search(key);
      assert.equal(await page.locator(".focus.off").count(),Number(affected.includes(key)),key);
    }
    await page.click("#reset");
  }
  await search("III.34 (comparison)");
  await page.getByText("Each person keeps the same scale and starting capacity across comparisons", {exact:true}).click();
  for (const [key,off] of [["III.34 (comparison)",1],["III.34 (forecast)",0],["III.42 (love)",0],["III.42 (honor)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.42 (honor)");
  await page.getByText("Praise for the act requires the recipient to credit the giver", {exact:true}).click();
  for (const [key,off] of [["III.42 (honor)",1],["III.42 (love)",0],["III.42 (notice)",0],["III.34 (forecast)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.42 (love)");
  await page.getByText("A recipient who credits the giver has a way to help in return", {exact:true}).click();
  for (const [key,off] of [["III.42 (honor)",1],["III.42 (love)",1],["III.42 (notice)",0],["III.42 (shortfall)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.19 (options)");
  await page.getByText("After exclusion each remaining possibility has a distinct counterpart at baseline", {exact:true}).click();
  for (const [key,off] of [["III.19 (options)",1],["III.19 (scale)",0],["III.20 (options)",0],["III.19 (cost)",0],["III.42 (notice)",0],["III.42 (honor)",1],
    ["III.42 (love)",1],["III.42 (shortfall)",0],["III.39 (dilemma)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.40 (echo)");
  await page.getByText("Each sign is directly presented by the other person or previously paired with them", {exact:true}).click();
  for (const [key,off] of [["III.27 (display)",0],["III.40 (echo)",1],["III.41 (echo)",1],["III.45 (outlook)",0],["III.45 (filter)",1],
    ["III.40 (split)",0],["III.47 (outlook)",0],["IV.34 (attack)",1],["IV.58",0],["IV.71",1],["III.41 (scale)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.27 (display)");
  await page.getByText("Each possible movement has a distinct counterpart in the other body under the same cues", {exact:true}).click();
  for (const [key,off] of [["III.27 (display)",1],["III.27 (addition)",0],["III.29 (rehearsal)",1],["III.30 (rehearsal)",1],
    ["III.41 (echo)",1],["III.47 (outlook)",1],["III.47 (addition)",0],["IV.58",1],["IV.71",1],["III.48",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.48");
  assert.match(await page.textContent("#audit summary"), /Derived from stated foundations/);
  await search("III.49 (allocation)");
  await page.getByText("Every part of the feeling has a perceived cause", {exact:true}).click();
  for (const [key,off] of [["III.49 (allocation)",1],["III.49 (scale)",0],["III.48",0],["V.2",0],
    ["V.5",1],["V.5 (ranking)",0],["V.6",1],["V.6 (budget)",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.click("#reset");
  await search("III.16 (features)");
  await page.getByText("The subject credits this image’s object for the recalled feeling", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"III.16 (contrast) · Comparing cues", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("III.17 (features)");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"III.17 (net) · Net preference", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("V.2");
  assert.equal(await page.locator(".focus.off").count(), 0);
  assert.match(await page.textContent("#audit summary"), /Derived from stated foundations/);
  await page.getByRole("button", {name:"V.2 (recall) · Detaching the recalled joy", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("III.7");
  await page.getByRole("button", {name:"III.7 (names) · Identity of candidates", exact:true}).click();
  await page.getByText("No other candidate responds like the actual essence in every setting", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  for (const key of ["III.7", "III.9", "V.24", "V.42"]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(), 0);
  }
  await search("V.24 (all topics)");
  await page.getByText("Two actual essences with the same responses are identical", {exact:true}).click();
  for (const [key,off] of [["V.42",0],["V.39",0],["V.25",0],["V.24 (all topics)",1],["V.24",0]]) {
    await search(key);
    assert.equal(await page.locator(".focus.off").count(),off,key);
  }
  await page.getByRole("button", {name:"V.24 (count) · Counting particulars", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("III.9 (moves)");
  await page.getByText("The disposition is fixed throughout the comparison", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"III.9 (varying) · Which power?", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("III.8");
  await page.getByRole("button", {name:"III.8 (dates) · No finite deadline", exact:true}).click();
  await page.getByText("Presence at each tick implies presence at every earlier tick from birth", {exact:true}).click();
  await search("V.23");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.getByRole("button", {name:"V.23 (lives) · Arbitrarily long lives", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#reset");
  await search("V.23");
  assert.equal(await page.textContent("#place"), "Part V · Proposition 23");
  await page.click("#proofMode");
  assert.match(await page.textContent("#analysis"), /Ethica.Proofs.V.prescribedIff/);
  assert.doesNotMatch(await page.textContent("#analysis"), /eternity_without_memory/);
  await search("V.23 (comparison)");
  assert.match(await page.textContent("#analysis"), /eternity_without_memory/);
  await search("V.23");
  await page.check("#primaryOnly");
  assert.match(await page.textContent("#analysis"), /Ethica.Proofs.V.p23/);
  assert.match(await page.textContent("#network"), /V.22/);
  await page.click("#overview summary");
  await page.waitForFunction(() => document.querySelectorAll(".grid button").length === 259);
  await page.click("#overview summary");
  await search("I.34");
  const labels = await page.locator("#network button.node strong").allTextContents();
  assert.ok(labels.includes("I.20") && labels.includes("I.17"), labels.join(", "));
  assert.match(await page.textContent("#audit"), /recoverProfile/);
  const powerCalls = await page.evaluate(() => calls["Ethica.Proofs.I.p34"]);
  for (const key of ["rangeOfPower", "p16Cor", "p20", "CausalPower.actual"])
    assert.ok(powerCalls.includes("Ethica.Proofs.I."+key),key);
  assert.ok(!powerCalls.some(key => /Tests|profilePower|saturatedIff/.test(key)));
  await search("I.24");
  assert.match(await page.textContent("#audit summary"), /Derived from stated foundations/);
  assert.match(await page.textContent("#audit"), /intrinsicChoice/);
  for (const test of ["withoutA4","sameActs","noProduction","noStates","canOmitEmpty","allAccounts"]) {
    assert.ok((await page.textContent("#audit")).includes(test),test);
  }
  assert.match(await page.textContent("#audit"), /Witness\.necessaryMode/);
  await search("I.30");
  assert.match(await page.textContent("#audit"), /directObjects/);
  await page.uncheck("#primaryOnly");
  await search("III.2 (edges)");
  await page.locator("#network button.node").filter({hasText:"III.2 (roles)"}).click();
  await page.locator("#network button.node").filter({hasText:"II.6 (exclusion)"}).click();
  await page.check("#primaryOnly");
  assert.equal(await page.textContent("#place"), "Part II · Proposition 6");
  assert.match(await page.textContent("#audit"), /exclusionIff/);
  await search("II.5");
  assert.match(await page.textContent("#audit"), /Tests\.objectAsCause/);
  await search("II.1");
  assert.ok((await page.locator("#network button.node strong").allTextContents()).includes("I.10"));
  for (const [key, inputs, ...tests] of [
    ["I.2", [], "overlapIff", "primitiveCost", "ContentTests.indirect", "ContentTests.unequal"],
    ["I.4", [], "allThings", "discernibilityCost", "AttributeCuts.discern", "Models.withoutDiscernibility"],
    ["I.5", ["I.4"], "substanceSharingCost", "ProductionCost.sharingIff", "Counting.classCost", "Counting.forcedOne", "CountingTests.mixedTwenty", "CountingTests.absentCandidate", "Copies.unlimited"],
    ["I.6", [], "p6Text", "viaPrimitive"],
    ["I.7", ["I.6"], "substanceReasonCost", "ProductionCost.extendReasons", "AttributeCuts.reasonsIff", "ProductionCost.necessityIff", "accountCost", "reasonCost", "givenCost", "exclusiveCost", "ReasonTests.boundary", "ReasonTests.separateClauses"],
    ["I.8", ["I.5","I.7"], "independentSuffices","KindLimits.independentIff","IndependentLimits.otherMode","PartialNegation.testIff","PartialNegationTests.partialYetNecessary","PossibleLimitTests.movingBoundary","LocalInfinityTests.equalExtents"],
    ["I.12", ["I.2","I.5","I.6","I.7","I.8"], "linkedPieces","Breakup.pathsIff","BreakupTests.exactCover","BreakupTests.unrelated","ConceivingPartTests.infinitelyMany"],
    ["I.13", ["I.5","I.11"], "Breakup.divineCut","Breakup.corollary","BreakupTests.twoModes","FiniteParts.scholium","FinitePartTests.splitAttributes","FinitePartTests.withoutComparison"],
    ["I.9", [], "perceptionCost", "cardinalCost", "merged"],
    ["I.10", [], "a2Cost", "removeList", "AttributeTests.cofiniteTest", "AttributeTests.sameBearer"],
    ["II.1", ["I.10","I.15","I.16","I.25"], "ProductiveNames.shared","ProductiveNames.cost","ProductiveNames.exclusiveIff","Regress.failure","Distinct.noCommon", "omissionIff", "formerPassage", "Tests.ambiguous", "Tests.unusedNames", "Tests.separateCauses", "particularsOfContrast","thoughtFromActs"],
    ["II.2", ["II.1"], "Distinct.both","Distinct.leastOnly","Tests.noSingleton", "Tests.flexibleModel"],
    ["II.5", ["I.10","I.15","I.16","I.18","II.1","II.3"], "Tests.flexibleModel","throughThought","SourceRolesTests.sourceIdea","SourceRolesTests.localOnly","SourceRolesTests.bothSorts"],
    ["II.6", ["I.10","I.15","I.16","I.18","I.25"], "SourceRoles.coverageCost","SourceRoles.soleDerivation","SourceRoles.survivalIff","SourceRolesTests.allModes","SourceRolesTests.Loop.independent", "Tests.mixedCost", "roleExclusion", "Tests.missingRole"],
    ["III.1", ["I.16","I.18","I.34"], "OriginCountsTests.twoRequired", "throughAlone", "throughOthers", "Response.someCost", "Response.partialIff", "ConsequenceTests.erased", "ConsequenceTests.mixedInputs"],
    ["III.3", ["I.16","I.18","I.34","II.10","II.12"], "OriginOfAction.locateChange","OriginOfAction.atBody","OriginOfAction.missed","OriginOfAction.localizesIff","p3Strict",
      "ParallelAnswers.uniformIff","ParallelAnswers.answersIff","ParallelAnswers.cost","ParallelAnswers.mentalOrigins",
      "ParallelAnswersTests.joint","ParallelAnswersTests.separated","ParallelAnswersTests.outputAlone",
      "EncounterOrigins.formalExercise","FormalExerciseTests.unpaired","FormalExerciseTests.intervention","FormalExerciseTests.different",
      "EncounterOrigins.contrast","EncounterOrigins.exercises","EncounterOriginsTests.joint","EncounterOriginsTests.disconnected",
      "ProximateInputsTests.simultaneous","ProximateInputsTests.effective","ProximateInputsTests.comparison","ProximateInputsTests.mixed","EssentialInputsTests.infinite", "Response.eachCost", "ConsequenceTests.divided", "ConsequenceTests.resolution"],
    ["IV.23", ["I.16","I.18","III.1"],"OwnLawsTests.dividedCredit","OwnLawsTests.poorer","OwnLawsTests.richer","OwnLawsTests.neverDecisive", "sufficientAgencyIff", "exerciseCost", "passiveReport"],
    ["III.2", ["I.6","I.10","I.15","I.16","I.18","II.10","II.21"], "p2OfGap", "secondCollapse", "formalPresence", "BodilyDeterminationTests.speech", "calculationIff", "independentLaws", "misidentified", "confinedCoverageIff", "twoDecrees", "dependencyCost", "DeterminationTests.crossed", "DeterminationTests.compatible", "DeterminationTests.withoutOwn", "DeterminationTests.strictlyWeaker"],
    ["I.14", ["I.5", "I.11"], "monismCost", "ProductionCost.identify", "Counting.scholiumMonism", "GroundAudit.fails", "GroundAudit.independent", "AttributeCuts.split"],
    ["I.11", ["I.5", "I.7", "I.8"], "ReasonTests.neverPresent", "Absence.negativeCost", "Absence.universalCost", "Absence.unityOfExtended", "AbsenceTests.interruption", "AbsenceTests.swapping", "AbsenceTests.rival"],
    ["I.15", ["I.14"], "inherenceCost", "Root.necessaryIff", "ReasonTests.emptyState", "ReasonTests.globalCosts", "ReasonTests.scopedGround", "ReasonTests.scopedRoot", "ReasonTests.unrealized", "formerIff", "modeCost", "groundCost", "Absence.viaAbsence", "Absence.replaceFields", "ReasonTests.missingSource"],
    ["I.16", ["I.7", "I.15"], "GrowthTests.distinctWithoutGrowth", "GrowthTests.actualProfiles", "rangePlenitude", "SourceExpressions.efficacyIff", "growthIffRecovery"],
    ["I.17", ["I.16"], "Ethica.Proofs.I.p17"],
    ["I.18", ["I.16"], "GrowthTests.withoutEfficacy", "ProductionCost.immanenceIff", "ProductionCost.twinsExcluded", "ProductionCost.hubInsufficient", "ProductionCost.missingNecessity"],
    ["I.21", ["I.19"], "datedIff", "LimitTests.badBoundary", "ScopeTests.missingDate"],
    ["I.22", ["I.21"], "traceAttribute", "underStep"],
    ["I.23", ["I.19", "I.21", "I.22"], "ScopeTests.rotatingSources", "ScopeTests.jointOnly", "viaLimit"],
    ["I.28", ["I.18","I.21","I.22","I.24","I.26"],"Acting.origins","ActingTests.line","ActingTests.variation","eventCause", "LimitTests.fullRegress", "LimitTests.actionGap", "ScopeTests.recurringRegress"],
    ["I.25", ["I.16","I.18","I.20"], "EssenceProduction.coverageIff","EssenceProduction.entry", "SourceExpressions.accountIff",
      "EssenceProductionTests.independent","EssenceProductionTests.unsupported","EssenceProductionTests.multipleSolutions",
      "EssenceProduction.bridgeIff", "EssenceProduction.viaIdentity",
      "EssenceProduction.composed", "EssenceProductionTests.closedModes", "EssenceProductionTests.mediatedOnly",
      "EssenceProductionTests.finiteComposition"],
    ["I.26", ["I.25"], "Ethica.Proofs.I.p26","Determination.directsIff","PositiveDeterminationTests.bothWays",
      "PositiveDeterminationTests.silent","PositiveDeterminationTests.missingEssence"],
    ["I.27", [], "directionPersists","Cancellation.silentIff","Cancellation.withoutSelf","Cancellation.lossIff",
      "Cancellation.uniformIff","CancellationTests.silence","CancellationTests.retained","CancellationTests.replaced"],
    ["I.29", ["I.16","I.26","I.27"],"DatedNecessity.meetsIff","DatedNecessity.uniformIff",
      "DatedNecessityTests.fromTail","DatedNecessityTests.line","DatedNecessityTests.otherCalendars",
      "Chronicle.iffOperation","Chronicle.spliceIff","DatedNecessityTests.different","DatedNecessityTests.omitted",
      "actionsAvailable","Operation.supplied", "HistoryTests.indistinct", "HistoryTests.impossibleAnswers", "HistoryTests.absentActor","realizationIff","syncCompatible"],
    ["I.31", ["I.10","I.15","I.16","I.24"], "ThoughtForm.contrastIff","ThoughtForm.bearerCost","ThoughtForm.excludes",
      "ThoughtFormTests.everyAct","ThoughtFormTests.bothRanges","ThoughtFormTests.permanent","ThoughtFormTests.failedAccess",
      "ThoughtFormTests.merged","ThoughtFormTests.leaked","ThoughtFormTests.changedExpression","modeOfRequirement",
      "DeterminateThoughtTests.fullRange","DeterminateThoughtTests.blind","DeterminateThoughtTests.confused",
      "DeterminateThoughtTests.separateNames","DeterminateThoughtTests.missingTransfer"],
    ["I.32", ["I.21","I.22","I.23","I.28","I.29","I.31"],
      "Volition.active","Volition.finite","Volition.eternal","Volition.Chain.constrained","Volition.eventIff",
      "DatedWillTests.transient","DatedWillTests.perpetual","DatedWillTests.wrongName","DatedWillTests.replay","DatedWillTests.separateEvent","willInHistories", "ThoughtForm.willUnder","ThoughtFormTests.will", "HistoryTests.constrainedVariation", "HistoryTests.throughThought"],
    ["I.33", ["I.16","I.29"],"DatedOrder.sourceDiff","DatedOrder.completeIff","DatedOrder.exactness","DatedOrder.gapObstruction",
      "DatedOrderTests.moved","DatedOrderTests.incomplete","DatedOrderTests.alignedOrder","DatedOrderTests.Line.prescribed","DatedOrderTests.Line.twoOrders","stableHistories", "GrowthTests.lawfulExample", "HistoryTests.alternatives", "HistoryTests.infiniteLine", "HistoryTests.precedenceGap", "functionalIff", "coverageIff", "groundedIff", "Unobserved.agree"],
    ["I.34", ["I.16", "I.17", "I.20"], "GrowthTests.powerOmission", "PowerTests.restoresOmission", "saturatedIff",
      "CausalPower.actual","CausalPower.possible","CausalPower.single","CausalPower.exercise","CausalPowerTests.switch","CausalPowerTests.tags",
      "CausalPowerTests.omission","CausalPowerTests.noTrace","CausalPowerTests.twoActions"],
    ["I.35", ["I.34"], "jointIff", "PowerTests.dormant", "PowerTests.finiteSwitches", "PowerTests.necessaryWithoutUnique",
      "Conception.obstructionIff","Conception.realize","Conception.failure","Conception.guaranteeIff","Conception.collapse",
      "ConceptionTests.Live.realized","ConceptionTests.Live.reached","ConceptionTests.Circle.circular",
      "ConceptionTests.beyondSeparate","ConceptionTests.noClosure","ConceptionTests.noEnactment"],
    ["I.36", ["I.16","I.25","I.34"], "Contribution.routesIff", "Contribution.uniformIff", "ContributionTests.alternate",
      "ContributionTests.idle", "Paired.live", "Paired.disconnected", "probeCost", "PowerTests.inert", "PowerTests.sharedOutput"],
    ["II.3", ["I.16","I.18","I.34","I.35","II.1"], "Formation.allIff", "Formation.cost", "Formation.failure", "FormationTests.realized", "FormationTests.noProduct", "FormationTests.wrongInput", "DivineIdeas.fromOneAttribute", "DivineIdeas.noFormation"],
    ["II.4", ["I.15","I.30","II.3"], "sameAccount", "Uniqueness.cost", "UniquenessTests.original", "UniquenessTests.twoIdeas", "UniquenessTests.manyOnly", "soleReferent", "DivineIdeas.duplicate", "DivineIdeas.Unmarked.sameTests", "DivineIdeas.onePresentation"],
    ["I.30", ["I.15"], "Intellect.expressionIff","Intellect.deletionIff","Intellect.commonIff",
      "Intellect.finiteField","Intellect.directRange","IntellectTests.alternatives","IntellectTests.surplus",
      "IntellectTests.noMinimum","IntellectTests.unbounded","IntellectTests.mixed","IntellectTests.absent",
      "allNatures","literalRange","ReasonTests.absentContent"],
    ["II.7", ["I.6","I.15"], "AnswerOrder.inputs","AnswerOrder.formal","AnswerOrder.cost", "JointFoundation.readingsDiffer","AnswerOrder.sourceMatters",
      "ModeIdentity.distinctNames","ModeIdentity.identify","ModeIdentity.cost","ModeIdentityTests.independence",
      "ModeIdentityTests.exercise","ModeIdentityTests.unqualified","contentIff","MutualA4.acts","A4Tests.strict","A4Tests.extra",
      "AnswerOrderTests.realized","AnswerOrderTests.contentOnly","OrderNeighbours.failure","OrderNeighbours.independent",
      "OrderOutsider.stronger","byAnalysis","contentCost","parallelCost", "detectedPath", "pathDetected", "analysisOfLocal", "ParallelTests.longChains", "ParallelTests.endless", "ParallelTests.optionalDelay", "ParallelTests.restrictedImages"],
    ["II.8", ["I.15","I.19","II.3","II.6"], "FormalEssences.tests","FormalEssences.price","comprehensionCost",
      "FormalEssenceTests.realized","FormalEssenceTests.sameDates","FormalEssenceTests.collision",
      "FormalEssenceTests.stillParallel","byExpression","calendarIff", "Apart.series", "undatedIdea", "ParallelTests.falseDate", "ParallelTests.strayDate"],
    ["II.10", ["I.7"], "NatureOfMan.price","NatureOfMan.constituent","NatureOfManTests.collision",
      "NatureOfManTests.separation","HumanEssence.constantIff","HumanEssence.restrictedCost","HumanEssence.unrestrictedCost","HumanEssenceTests.restrictedOnly","HumanEssenceTests.directions","HumanEssence.scholium"],
    ["II.12", ["I.15","II.10"], "PerceptionGapTests.oneBit","seesIff","PerceptionGapTests.missing",
      "InTheObject.inMind","InTheObject.reflection","InTheObject.occurrenceOnly","InTheObjectTests.heard",
      "MissingTransfer.failed","OnlyExercise.switches"],
    ["II.13", ["I.16","I.18","I.26","I.36","II.10"], "ConstituentBody.perceived","ConstituentBody.excludesOptional",
      "ConstituentBodyTests.separated","ConstituentBodyTests.tied","ConstituentBodyTests.stronger","byResponseProfiles",
      "BodyIdentificationTests.identified","BodyIdentificationTests.bothAdmitted","BodyVariation.sharedAffection","VariationTest.Correlated.tied"],
    ["II.14", ["I.16","I.18","I.26","II.13"], "PerceptualRange.tracks","PerceptualRange.growth","PerceptualRangeTests.comparison","byRegisteredTrials","bodilyCapacity","Trials.moreIff","PossibilityTests.possibleApart","RegisteredCounts.reversal","RegisteredCounts.unionGain"],
    ["II.15", ["I.16","I.18","II.13"], "AnswerParts.down","AnswerParts.border","AnswerParts.explains","AnswerPartsTests.twoLayers","AnswerPartsTests.obstruction","byFormationRules", "IdeaParts.composed","IdeaParts.adjoinIff","p15Strict","IdeaParts.byFinalStep","IdeaParts.nested","CompositeMindTests.integrated","Unaccounted.lost","Unaccounted.localEnough"],
    ["II.9", ["I.16","I.18","I.21","I.26","I.28","II.6"], "IdeaInputs.lift","IdeaInputs.fromTests","IdeaInputs.overlapIff",
      "IdeaInputsTests.pairs","IdeaInputsTests.weaker","DisjointInputs.failure","byChoice",
      "Tests.mentalChain", "Tests.withoutSource", "selectionIff", "RegressTests.onlyPaths"],
    ["II.48", ["I.7","I.15","I.16","I.18","I.21","I.22","I.23","I.24","II.10"], "Ethica.Proofs.II.p48","subjectSeries","VerdictTests.regress", "JointFoundation.bothConstrained","VerdictTests.scopedRegress","VerdictTests.brokenStep",
      "VerdictTests.twoEvents","VerdictTests.unlinkedAction"],
    ["II.11", ["I.16","I.18","I.21","I.22","II.10"], "ConstitutiveActs.first","ConstitutiveActs.identified", "JointFoundation.foundation","ConstitutiveActs.limited",
      "ConstitutiveActsTests.alternating","ConstitutiveActsTests.coexist","RecedingActs.regress",
      "ConstitutiveActsTests.missingBoundary","ConstitutivePermanence.retained","byPriority",
      "firstInTime", "FirstThought.firstIff", "FirstThoughtTests.withoutGlobalReasons", "FirstThoughtTests.regress", "FirstThoughtTests.gapLinks","Tests.withoutFocus", "inIntellect", "jointAccount", "privateAccount", "partialPerception", "ParticipationTests.onlyPrivate", "ParticipationTests.redundant", "ParticipationTests.downstream", "ParticipationTests.lost"],
    ["II.16", [], "natureOfCause", "perceivedAffection", "AffectionTests.jointInputs", "AffectionTests.hiddenInputs","JointContact.encounter","JointContactTests.nine"],
    ["II.17", ["II.12","II.16"], "appearanceTrace", "Imagery.untilExcluded","ImageTests.fading","ImpressionTests.escape","ReturningImageTests.together","LastingImage.recurrence","LastingImageTests.noDetector","TraceBoundary.transmitted","TraceBoundary.incompatible","TraceBoundaryTests.indiscriminate"],
    ["II.18", ["II.17"], "Coactivation.replayIff","CoactivationTests.partialReplay","ImageTests.together","ImageTests.weak",
      "CueDependence.immediate","CueDependenceTests.selection","CueComparison.obstruction","CueComparison.missed"],
    ["II.19", ["I.16","I.18","I.26","II.13"], "BodilyPresence.tests","BodilyPresenceTests.direct",
      "BodilyPresenceTests.undecided","BodilyPresenceTests.combined","byBodilySignals", "Regeneration.negative","RegenerationTests.correlated","BodilyKnowledgeTests.integrated","BodilyKnowledgeTests.silent","BodilyClaimTests.silenceMatters"],
    ["II.20", ["I.16","I.18","I.21","I.26","I.34","II.6","II.9","II.10","II.12"], "IdeaInputs.aligned","IdeaInputs.trimReflects",
      "ReflectedCauses.exactIff","ReflectedCauses.withSource","ReflectedCauses.atFirst",
      "ReflectedCausesTests.paired","ReflectedCausesTests.missing","ReflectedCausesTests.comparison",
      "AlignmentTests.agreement","AlignmentTests.integrated","SecondOrderTests.obstruction","byTwoChoices","SecondOrder.paired","SecondOrderTests.differentInputs"],
    ["II.21", ["I.16","I.34","II.10","II.12"], "distinctNames", "unitedPresence", "sameForm", "Form.noDecoder","Form.finest","FormTests.incidence","Form.Display.iterated","FormTests.names","RepeatedPerception.united"],
    ["II.22", ["II.12","II.21"], "reflectionIff", "Tests.reflectionWithoutPresence", "Form.cost","ReflectiveOrderTests.missingOrder","HiddenDate.missingDate","FormTests.noPath","RepeatedPerception.series","RepeatedPerception.settled","RepeatedPerception.blocked","RepeatedPerceptionTests.together"],
    ["II.23", ["I.15","I.16","I.34","II.10","II.12","II.17","II.22"], "Tests.extraInformation", "SelfAccessTests.gained","SelfAccessTests.lost","Form.fromCalendar","ConnectedMindTests.connected","RepeatedPerception.self","RepeatedPerceptionTests.stillOpen"],
    ["II.24",["I.15","I.16","I.18","I.34","II.10","II.12"],"p24Strict","PartKnowledgeTests.hidden","PartKnowledgeTests.informative","KnowingParts.incomplete","KnowingParts.repair","KnowingPartsTests.both","KnowingPartsTests.exactRows"],
    ["II.25",["I.15","II.12","II.16"],"Profiles.alternative","PresenceProfileTests.couplingObstruction","MotionSource.Examples.otherContributor","EncounterLimits.separate","EncounterLimits.participants","EncounterLimits.eventOnly","EncounterLimits.otherInputs","EncounterLimits.cost","EncounterLimits.oneSource"],
    ["II.26",["I.16","I.34","II.10","II.12","II.16","II.17"],"ExternalPresenceTests.silent","ExternalPresenceTests.indirect","PresenceProfileTests.repeated","EncounterLimits.fromContact","EncounterLimits.access","EncounterLimitsTests.report","EncounterLimitsTests.removalTen","EncounterLimitsTests.correlation"],
    ["II.27",["I.15","II.12","II.16"],"ResponseProfileTests.both","EncounterLimitsTests.splitContact"],
    ["II.28",["I.16","I.18","I.26","II.13","II.16"],"ExplanatoryLimits.obstruction","ExplanatoryLimitsTests.feedback","byMissingProfiles","MissingPremiseTests.confused","Profiles.recode"],
    ["II.29",["I.16","I.18","I.26","II.13","II.16"],"ExplanatoryLimits.disagreement","ExplanatoryLimitsTests.higher","ExplanatoryLimitsTests.literal","byRepeatedProfiles","MissingPremiseTests.fallible","MissingPremiseTests.richer","EncounterOrderTests.relative","MotionSource.Examples.integrated"],
    ["II.30",["I.16","I.18","I.21","I.22","I.34","II.10","II.12"],"DurationKnowledgeTests.informed","BodyContinuanceTests.noActualEnd","BodyContinuanceTests.endlessSupply","DurationKnowledge.bodyCalendars","DurationKnowledge.divergeIff","DurationCalendarsTests.copyLimit","DurationKnowledge.alongThought","DeterminedDuration.bodyEndpoints","PresentContributions.separates","PresentContributions.price","PresentContributions.unanswered","DurationKnowledgeTests.warningBeyond"],
    ["II.31",["I.18","I.21","I.22"],"ExternalDurationTests.survives","ExternalDurationTests.everyMode","DurationCalendarsTests.alternatives","DurationCalendarsTests.stillThought","DeterminedDuration.feasibleIff","DeterminedDuration.gapTest","DeterminedDuration.Realization.knowsIff","DeterminedDuration.sameRule","DurationKnowledge.fromIdeas","DeterminedDuration.noProof","DeterminedDuration.contrast","PresentContributionsTests.exactly","PresentContributionsTests.participates","PresentContributionsTests.runs","PresentContributionsTests.comparison"],
    ["II.32",["I.15"],"ReferralTests.onlyNecessity","ReferralTests.onlyForward","Referral.fromTrue","Referral.someAccountIff"],
    ["II.33",["II.32"],"ReferralTests.noTransfer","ReferralTests.unnamed","PositiveTruthTests.extra","PositiveTruthTests.scope"],
    ["II.34",["II.32"],"MentalAnswersTests.presentFour","MentalAnswersTests.mismatch","byAvailableAnswers","ConstitutiveAnswerTests.integrated","EncounterJudgment.answerIff"],
    ["II.35",["II.33"],"MentalAnswers.restore","MentalAnswersTests.wrongAtSeven","MentalAnswersTests.sameView","MentalAnswersTests.restoreEight","byPromptedJudgment","PositiveContentTests.sameImage","EncounterJudgmentTests.attribution","EncounterJudgmentTests.blocked"],
    ["II.36", ["I.26","II.32"],"byTotalOperation","EqualDirection.withoutSelf","EqualDirectionTests.together","EqualDirectionTests.hidden","SameNecessityTests.explanation","SameNecessityTests.fixedContent"],
    ["II.37",["I.21","I.22"],"CommonBearersTests.firstObject","CommonBearersTests.lapse","SharedEssenceTests.inseparable","SharedKnowledgeTests.properPart"],
    ["II.38",["II.12","II.16","II.17","II.26"],"SharedKnowledgeTests.across","CommonFeaturesTests.hiddenCommon","CommonFeatures.oneMediator"],
    ["II.39",["I.16","I.34","II.10","II.12","II.16","II.17"],"SharedKnowledgeTests.lit","CommonAptitudeTests.missedIncrease","CommonFeaturesTests.leavesGroup","CommonFeatures.atView","CommonFeatures.registeredAt"],
    ["II.34", ["II.32"], "FullAccount.isolatesIff","FullAccount.emptyPanel", "byConsultedAnswers", "EvidenceBook.supportIff", "EvidenceBook.answerCost", "PrivationTests.Private.measurement"],
    ["II.35", ["II.33"], "EvidenceBook.correction", "EvidenceBook.isolationIff", "JointFoundation.joint", "PrivationTests.noImage", "PrivationTests.everyFiniteCheck", "PrivationTests.unsupported"],
    ["IV.1", ["I.18","I.21","I.22","II.32","II.33","III.4"],"TruthAloneTests.predecessor","TruthAloneTests.specific","TruthAloneTests.forecast", "removalIff", "removalDistinguishes", "stillAppears"],
    ["II.32", ["I.15"], "Tests.twins", "ParallelTests.restrictedTruth"],
    ["II.40", [], "SourceClosure.countermodel","SourceClosure.consequenceIff", "SourceClosure.observationIff","SourceClosureTests.redundant","SourceClosure.whole", "ConsequentIdeasTests.hiddenTest","ConsequentIdeasTests.partialConfusion"],
    ["II.41", ["I.16","I.18","II.10","II.32","II.33"], "Provenance.clear","LocalKinds.codedHere","LocalKinds.Origin.judgment","Provenance.limit","Merchants.glance","Merchants.nonScaling"],
    ["II.42", ["I.16","I.18","II.10","II.32"], "LocalKinds.Origin.discriminate","EvidenceBook.failureIff","Merchants.taught","Merchants.roteSix","Merchants.withoutProof","Merchants.explainingSix","Provenance.rationalTests"],
    ["II.43", ["I.16","I.18","II.10","II.21","II.32"], "Tests.lucky", "CertaintyTests.withoutRegress", "certaintyAt","Certainty.atView","Certainty.fixedReflection"],
    ["II.36", ["I.26","II.32"], "HistoryExamples.unequalAccess"],
    ["II.44", ["I.16","I.18","II.10","II.32"], "NecessityOfReason.silentCost","TemporalRecallTests.simultaneous", "necessityAt", "NecessityOfReasonTests.varying", "Tests.spuriousAlternatives", "HistoryExamples.localNecessity", "HistoryExamples.trueButVariable"],
    ["II.45", ["I.10","I.15","I.16","I.18","I.19","I.24"], "EssentialKnowledge.sourceFor","EssentialKnowledgeTests.otherAttribute","EssentialKnowledgeTests.throughout"],
    ["II.46", ["II.45"], "EssentialKnowledge.recoverFor","EssentialKnowledge.sharedSource","fixedProfile","SourceQueriesTests.exactCost","EssentialKnowledgeTests.twoLevels"],
    ["II.47", ["I.16","I.34","II.10","II.12","II.21","II.46"], "UniversalKnowledge.possessionIff","descentIff", "JointFoundation.implicitOnly","UniversalKnowledgeTests.oneSign","UniversalKnowledge.throughEncounter"],
    ["II.49", ["I.15"], "ModeIdentity.tokenCost","VerdictTests.missedConcept", "ModeIdentity.tokenByOrder","VerdictTests.exactIdentity",
      "VerdictTests.surplus","VerdictTests.sameAnswers","VerdictTests.verdictWithoutRegress","VolitionKnowledgeTests.silent","VolitionKnowledgeTests.evening","Tests.dividedVerdict",
      "Deliberation.coherent","stagesIff","VerdictTests.additional","VerdictTests.coincide","VerdictTests.wingedHorse","VerdictTests.triangle"],
    ["III.4", ["I.18","I.21","I.22"], "ExternalDestructionTests.withdrawal", "fromPreservation", "ownAccountIff", "traceLoss", "DestructionTests.internalDrift"],
    ["III.5", ["I.18","I.21","I.22","III.4"], "ExternalDestructionTests.exercise", "CommonSubjectTests.gathered","CommonSubjectTests.localOnly","CommonSubjectTests.coupled","fromLifting", "DestructionTests.separation"],
    ["III.6", ["I.34"], "MotionReturn.p6OfExchange","MotionReturnTests.noWithdrawal","MotionReturnTests.exchange","MotionReturnTests.drift","Sustaining.withdrawalByActs","SupplierActsTests.twoSources","SupplierActsTests.challenged","SupplierActsTests.enlarged", "ReturningCauses.obstruction","ReturningCauses.ambiguous","ReturningCauses.transitive","ReturningCausesTests.correct","ReturningCausesTests.mistaken", "SustainingTests.survivesDeletion", "SustainingTests.contrast", "resistance", "structuralAt", "StrivingTests.passiveAlternative"],
    ["III.7", ["I.16","I.18","I.34"], "CompositeStriving.cost","CompositeStriving.rigidity","CompositeStriving.formIff","CompositeStriving.replacement","CompositeStrivingTests.challenged","CompositeStrivingTests.distinction","CompositeStrivingTests.properParts","CompositeStrivingTests.unreported","CompositeStrivingTests.boundary","CompositeStrivingTests.feedbackLoss","PartnerActivity.identification","PartnerActivity.agreementIff","PartnerActivityTests.recovered","PartnerActivityTests.missedPartner","PartnerActivityTests.missedSubject","PartnerActivityTests.tooBroad","AnswerPaths.collisionAcross","AnswerPaths.collision", "ActualEssence.recoveryIff", "ActualEssenceTests.allLaws", "ActualEssenceTests.indirect", "ActualEssenceTests.fixedLaw", "ActualEssenceTests.hidden", "StrivingTests.indistinguishable", "identityOfDistinction"],
    ["III.8", [], "LastingEffortTests.finite", "LastingEffortTests.gaps", "persists", "IndefiniteTests.finiteLives", "IndefiniteTests.missingClock", "StrivingTests.quietPersistence"],
    ["III.9", ["I.16","I.18","II.21","III.7","III.8"], "p9WithReflection","ReturningMindTests.noReflection","ReturningMindTests.awareBoth", "AwareEffortTests.change","AwareEffortTests.lateStart","AwareEffort.consciousIff","EffortOriginsTests.masked","StrivingTests.hiddenPartner", "StrivingTests.recognition", "StrivingTests.duplicateNames"],
    ["III.10", ["I.16","I.18","I.21","I.22","I.34","II.10","II.12","III.5"], "ExcludingIdeaTests.split","ExcludingIdeaTests.suggested"],
    ["III.11", ["I.15","II.12"], "PowerVariationTests.spectator","PowerVariationTests.replacement","CapacityTests.unreported","PerceptualCounts.trialComparison","PerceptualCounts.trialScales"],
    ["III.12", ["I.15","II.12","III.7","III.8"], "ImaginedAffection.earlierIff","PreservingLoveTests.Direct.pursuitWithoutAttribution","PreservingLoveTests.Direct.missedInput","SupportForImages.tracedGain","SupportForImages.supportAt","SupportForImagesTests.active","SupportForImagesTests.separate","PursuingImagesTests.bypass","Scene.appearances","ImaginedAffection.detectionIff","ImaginedAffection.detectsOfBounded","ImaginedAffectionTests.Unlabelled.lostSource","ImaginedAffectionTests.InfiniteStock.unbounded"],
    ["III.13", ["I.15","II.12","II.17","III.7","III.8"], "PreservingLoveTests.Direct.unattributed","RecallReliefTests.affordable","RecallReliefTests.limits","RecallReliefTests.fulfilled","UntilExcludedTests.Return.relief","EndeavourTests.equalRelief"],
    ["III.14", ["II.12","II.18","III.11"], "RecalledAffectTests.together","RecalledAffectTests.idle","RecalledAffectTests.Loss.negative"],
    ["III.15", ["II.12","II.17","II.18","III.11"], "AccidentalAffectTests.uncoupled","AccidentalAffectTests.offset","IncidentalDesireTests.silent","arbitraryCue"],
    ["III.16", ["II.12","II.17","III.15"], "ResemblingAffectTests.incomplete","ResemblingAffectTests.loveAndHate","AssociationTests.withoutAttribution"],
    ["III.17", ["II.12","III.11","III.16"], "JointAttachmentTests.simultaneous","JointAttachmentTests.unequal","AmbivalenceTests.localOnly", "AmbivalenceTests.noTransfer"],
    ["III.48", [],"ChangeOfFocus.redirect","ChangeOfFocusTests.pain","ChangeOfFocusTests.joy","ChangeOfFocusTests.noReplacement","ChangedAttributionTests.added","ChangedAttributionTests.replacedOne","ChangedAttributionTests.replacedAll","ChangedAttributionTests.budgets", "withdrawal", "amountPositive", "replaced"],
    ["III.49", ["III.48"],"ImputedFreedomTests.retain","ImputedFreedomTests.irrelevant","ImputedFreedomTests.conserved", "CreditTests.shared", "CreditTests.transfer", "CreditTests.insensitive", "CreditTests.understood", "Division.strictTotal", "DividedCreditTests.reversal", "DividedCreditTests.missed"],
    ["V.2", ["III.48"], "ChangeOfFocus.separate","ChangeOfFocusTests.trained","allGone", "DetachmentTests.alias", "DetachmentTests.independent", "resolveResemblance"],
    ["III.18", ["II.12","II.17","II.18"], "DatedAffectTests.bothDates","DatedAffectTests.sameImage","TemporalTests.dateMatters"],
    ["III.19", ["I.15","II.12","II.16","II.17","III.7","III.8"], "PreservingLoveTests.Direct.twoReports","PreservingLoveTests.twoReports",
      "PreservingLove.sadnessIff","PreservingLoveTests.Compensation.offset","PreservingLoveTests.Compensation.fall","PreservingLoveTests.unimpeded","Scene.bothNews", "GiftTests.madeUp", "GiftTests.fromOneState"],
    ["III.20", ["I.15","II.12","II.17","III.7","III.8"], "SoughtRelief.balance","SoughtReliefTests.contrasts","SoughtReliefTests.outcomes","GiftTests.relieved"],
    ["III.34", ["I.15","II.10","III.11","III.27","III.30","III.33"], "ReturnedJoyTests.twoReturns","ReturnedJoyTests.reversal","ReturnIntervalsTests.differentStarts","ReturnIntervalsTests.steps","GiftTests.raisesEsteem", "GiftTests.movingScale", "GiftTests.twoServices"],
    ["III.42", ["I.15","II.10","II.12","III.11","III.19","III.27","III.30"],"GiftChoiceTests.booked","GiftChoiceTests.inactive","GiftChoiceTests.result","UngratefulResponseTests.unsigned","UngratefulResponseTests.received","UngratefulResponseTests.costless","HopedGlory.coincidence","HopedGloryTests.disappointed","HopedGloryTests.invited",
      "Requital.effort","Notice.seesIff","Notice.robustIff","Notice.intentionIff","Notice.praiseIff","SightTests.intention","Notice.silenceIff","SightTests.interrupted","SightTests.corrected",
      "SightTests.gloryAlone","SightTests.informative","SightTests.useless","SightTests.substitute", "loveLoss", "honorLoss", "GiftTests.disappointed", "GiftTests.afraid", "GiftTests.unable", "GiftTests.audience", "GiftTests.uncertain"],
    ["III.21", ["III.19"], "SharedTransitionTests.integrated","SharedTransitionTests.reversal","Disposition.newTest", "countOccasions", "OutlookTests.nonlinear", "OutlookTests.unnoticed", "OutlookTests.plateau", "OutlookTests.overlap", "OutlookTests.movingStart", "OutlookTests.everySample"],
    ["III.22", ["III.21"], "CreditTrials.friend","ThirdPartyCauseTests.actualReports","ThirdPartyCauseTests.missedContribution","Explanation.remains", "OutlookTests.blame"],
    ["III.23", ["I.15","II.12"], "OpposedTransition.gradedOrder","OpposedTransition.passage","OpposedTransitionTests.survivor",
      "OpposedTransitionTests.full","OpposedTransitionTests.noRelease","Outlook.reverseBound", "OutlookTests.everySample", "OutlookTests.finer"],
    ["III.24", ["III.23"], "ContraryCreditTests.performance","ContraryCreditTests.duetBlame","Outlook.opposition", "OutlookTests.blame"],
    ["III.25", ["II.12","III.7","III.8","III.21"], "FavouredBeliefTests.favour","FavouredBeliefTests.failedDenial","EndeavourTests.ambivalence"],
    ["III.26", ["I.15","II.12","III.7","III.8","III.23"], "ResistedBeliefTests.unbounded","ResistedBeliefTests.bothEfforts","ResistedBeliefTests.overestimate","ResistedBeliefTests.missingKey","opposes"],
    ["III.27", ["I.15","II.10","II.12","II.16","II.17"], "FellowFeeling.personIff","FellowFeeling.single","Mediated.throughFeeling","FellowFeeling.tracedBodies","Recall.copied","Recall.missed","Recall.silenced","FellowFeelingTests.imaged","FellowFeelingTests.ownSign","EmulationTests.exchanged","EmulationTests.silence","Display.intact", "ImitationTests.opposite", "ImitationTests.differentSizes"],
    ["III.30", ["I.15","II.10","II.12","III.27"], "Mediated.appraisal","SelfAppraisalTests.conceit","SelfAppraisalTests.regret","SelfAppraisalTests.alternative","ImitationTests.misplaced"],
    ["III.28", ["II.10","II.12","III.7","III.8"], "PromotingActionTests.active","PromotingActionTests.bypass","PromotingActionTests.twoExclusions","EndeavourTests.missingMeans"],
    ["III.29", ["I.15","II.10","III.27","III.28"], "ApprovalEffort.Audience.imitation","ApprovalEffort.Audience.impactInputs","ApprovalEffortTests.binary","Mediated.onlyContact","Mediated.noBooking","ApprovalEffortTests.performance","ApprovalEffortTests.alternateRoute","ApprovalEffortTests.wrongPerformance","ApprovalEffort.feelsIff"],
    ["III.32", ["I.15","II.10","III.27","III.28","III.29"], "RivalryTests.onePlace","RivalryTests.sharing","RivalryTests.confused","EndeavourTests.competition"],
    ["III.33", ["I.15","II.10","II.12","III.12","III.29"], "RequitedLoveTests.shared","RequitedLoveTests.anonymous","EndeavourTests.creditMatters"],
    ["III.31", ["I.15","II.10","III.27"], "SharedPreferenceTests.together","SharedPreferenceTests.redundant","LinkedMarksTests.common","LinkedMarksTests.separateScore","Backing.firmerIff","ConstancyTests.repeated","ConstancyTests.forgotten","ConstancyTests.desire","ConstancyTests.plateau"],
    ["III.35", ["I.15","II.10","II.12","III.12","III.27","III.28","III.31"], "JealousAttachmentTests.tie","JealousAttachmentTests.twoMemories","JealousAttachmentTests.separated","JealousAttachmentTests.measure","Bond.pursuit","Bond.obstruction","BondTests.greaterBond","BondTests.tie","BondTests.missed","BondTests.untroubled"],
    ["III.36", ["II.12","II.18","III.7","III.8","III.15","III.28"], "ReturningPleasureTests.attempts","ReturningPleasureTests.differentHours","ReturningPleasureTests.substitute","Reprise.dependence","Reprise.exactIff","RepriseTests.secondCue","RepriseTests.forgotten","RepriseTests.interference","RepriseTests.sharp","Reprise.datedReturn","RepriseTests.guestTest","RepriseTests.undated","PlansTests.everyProper","PlansTests.noLastPlan","PlansTests.oneMovement"],
    ["III.37", ["II.12","III.7","III.8"],"StrengthOfDesireTests.loss","StrengthOfDesireTests.gain","StrengthOfDesireTests.surviving", "Scene.greaterChange","Recruitment.strict","Recruitment.attachment","StrengthTests.sharedAct","StrengthTests.reversal"],
    ["III.38", ["II.12","III.7","III.8","III.37"],"LoveToHateTests.comparison","LoveToHateTests.limited",
      "Rupture.projects","Rupture.surviving","Rupture.realized","Rupture.detectable","Rupture.attribution","deeperHatred",
      "RuptureTests.graduated","RuptureTests.masked","RuptureTests.unnoticed","RuptureTests.unchangedEffort","Scene.reversal","strongerResentment","ReversalTests.resentment"],
    ["III.43", ["I.15","II.10","II.12","III.27","III.37","III.40","III.41"],"HatredExchangeTests.independent","HatredExchangeTests.earned","HatredExchangeTests.contrast",
      "Contest.replayIff","Contest.outcomes","Contest.breaksTie","Contest.possible","Contest.victory",
      "RehearsingTests.sameVictory","RehearsingTests.collision","RehearsingTests.scaleMatters","RehearsingTests.tieBroken",
      "RehearsingTests.canReconcile","Exchange.injury","Exchange.contest","Exchange.reminded","ReversalTests.reciprocalPain","ReversalTests.draw","ReversalTests.memory"],
    ["III.44", ["II.12","III.7","III.8","III.43"],"RestoredLoveTests.complete","RestoredLoveTests.selective","RestoredLoveTests.alreadyCounted", "Contest.source","Exchange.recovery","RehearsingTests.replacement",
      "RehearsingTests.reconciliation","Contest.reliefIff","RehearsingTests.creditForWhat","greaterLove","Exchange.baseline","ReversalTests.credit","ReversalTests.changedEndpoint"],
    ["III.39", ["I.15","II.10","II.12","III.7","III.8","III.28","III.37"],"ForecastRestraintTests.withdrawal","ForecastRestraintTests.contrasts", "Dilemma.attempt","Peril.restraintIff",
      "Peril.prevention","Dilemma.safeguards","balancedIff","Dilemma.deterrence","RestraintTests.departure","RestraintTests.noCommonChoice",
      "RestraintTests.collision","RestraintTests.differentUnits","RestraintTests.defeated","RestraintTests.advantage","EndeavourTests.tie"],
    ["III.40", ["I.15","II.10","III.27","III.30"],"ReciprocatedHatredTests.returned","ReciprocatedHatredTests.thirdParty","ReciprocatedHatredTests.backups", "Testimony.exactInput","EchoTests.sharedNeed","Testimony.alternatives","Testimony.exchange","EchoTests.twoMessengers","EchoTests.hearsay","directedIff", "reciprocal", "ImitationTests.thirdParty", "Account.excludesSelf", "ImitationTests.ownReaction"],
    ["III.41", ["I.15","II.10","III.27","III.30"],"ReciprocalKindnessTests.love","ReciprocalKindnessTests.twoFailures","ReciprocalKindnessTests.invented", "fromResemblance","EchoTests.stranger","EchoTests.recalled","reciprocal", "ImitationTests.pair", "ImitationTests.together"],
    ["III.47", ["I.15","II.10","III.23","III.27"],"MixedReliefTests.mixed","MixedReliefTests.unmixed","MixedReliefTests.interference", "ImitationTests.enemy", "MixedJoyTests.partiallyBlocked", "MixedJoyTests.blockedRecall"],
    ["III.45", ["I.15","II.10","III.21","III.27","III.40"],"HatredByAffectionTests.recognizedSender","HatredByAffectionTests.anonymous","HatredByAffectionTests.selfBlame", "WitnessingTests.disagreement", "BlameTests.difference", "BlameTests.verdict", "OutlookTests.hostileRelay", "EndeavourTests.selfBlame"],
    ["III.46", ["III.16"],"GeneralizedAffectTests.everyone","GeneralizedAffectTests.mistaken","GeneralizedAffectTests.inert", "NamesTests.missed", "NamesTests.spillover", "CarriedTests.carried", "CarriedTests.incidental", "CarriedTests.later", "AssociationTests.unnoticed"],
    ["III.50", ["III.15","III.18"],"ChanceSignsTests.both","ChanceSignsTests.sameChange","ChanceSignsTests.update", "TemporalTests.contrast", "Omen.mattersIff", "OmenTests.oneSided", "OmenTests.learnedWhen"],
    ["III.51", ["I.15","II.10","II.12","II.16","II.17"],"DifferentResponsesTests.opposite","DifferentResponsesTests.constant","DifferentResponsesTests.uniform", "VariationTests.saturation", "BodyTrial.oppositeIff", "VariationBodyTests.twoDates", "VariationBodyTests.equalGain"],
    ["III.52", ["II.17","II.18"],"WonderTests.delayed","WonderSpanTests.noUniform","WonderSpanTests.tie","WonderSpanTests.shorter", "VariationTests.dividedAttention", "AttentionSpanTests.finiteLooks", "AttentionSpanTests.recognizedNovel", "AttentionSpanTests.tie"],
    ["III.53", ["I.15","II.12","III.11"],"EnjoyingPowerTests.Hidden.separation","EnjoyingPowerTests.SameBody.alternative","EnjoyingPowerTests.SameBody.responses","EnjoyingPowerTests.SameBody.replay","EnjoyingPowerTests.SameBody.idle","EnjoyingPowerTests.First.firstReflection","EnjoyingPowerTests.substitute","ReflectionRoutesTests.gains","ReflectionRoutesTests.fatigue", "StrivingTests.sharperView", "SelfPowerTests.compare", "SelfPowerTests.linked"],
    ["III.54", ["III.7","III.8","III.9"],"SustainingPowerTests.sideEffect","SustainingPowerTests.unmarked","SustainingPowerTests.fatigue", "StrivingTests.idleDenial", "AffirmPowerTests.unused", "AffirmPowerTests.fragile", "AffirmPowerTests.indirect"],
    ["III.55", ["II.12","III.7","III.8"],"FeltIncapacityTests.checkedLoss","FeltIncapacityTests.persistent","FeltIncapacityTests.criticism", "StrivingTests.blockedPlan", "AffirmPowerTests.exchange", "ImpedimentTests.compensation", "ImpedimentTests.distinguished"],
    ["III.56", ["II.12","II.16","II.17"],"KindsOfAffectTests.masked","KindsOfAffectTests.pooled","KindsOfAffect.consciousKinds", "VariationTests.creditSplits", "Encounters.species", "PassionKinds.binary", "PassionKindsTests.profileKinds", "Encounters.elicited", "DesireTests.partnerHidden", "BodilyKindsTests.distinguishSources"],
    ["III.57", ["I.16","I.18","II.12","III.7","III.8"],"IndividualAffectTests.Aligned.losses","IndividualAffectTests.Aligned.convergence","IndividualAffectTests.Recipients.separate", "everyObject", "Encounters.pooled", "DegreeTests.classAndDegree", "DesireTests.sharp", "TransitionKindsTests.calibration", "TransitionKindsTests.hidden", "TransitionKindsTests.named"],
    ["III.58", ["I.16","I.18","II.12","III.7","III.8","III.53"],"ActiveJoyTests.bothActive","ActiveJoyTests.sameOutput", "StrivingTests.activePair", "ActiveChangeTests.reflective", "ActiveChange.lawIff"],
    ["III.59", ["I.16","I.18","II.12","III.1","III.7","III.8"],"ActiveLimit.failedAnswer","ActiveLimitTests.contrast","ActiveLimitTests.Detail.paired","WithdrawalTests.twoQuestions","WithdrawalTests.ownLoss","Withdrawal.reversal","WithdrawalTests.activeLoss","WithdrawalTests.insufficient","WithdrawalTests.activeReturn","WithdrawalTests.jointGain","Withdrawal.traceWithdrawal","WithdrawalCausesTests.fatigue","WithdrawalCausesTests.alternating","WithdrawalCausesTests.boundaryChoice","WithdrawalCausesTests.veto","WithdrawalCausesTests.noSingleSwitch","WithdrawalCausesTests.admitted", "StrivingTests.awareOfLoss", "ActiveChangeTests.dividedLoss", "ActiveChangeTests.wholeLoss", "ActiveChangeTests.hiddenLoss", "ActiveChangeTests.exchange"],
    ["IV.2", ["I.15","I.16","I.18"],"ExternalAccountTests.beyond","InternalFeedbackTests.finite","InternalFeedbackTests.one", "AgencyTests.external", "outsideCause", "reportLimits"],
    ["IV.3", [],"ExternalAscentTests.alternating","ExternalAscentTests.noOutsideChain", "ComparativeTests.bounded", "ComparativeTests.cycle", "escapes"],
    ["IV.4", ["I.16","I.18","I.21","I.22","I.24","I.34","III.6"],"p4WithAscent","HumanLimitsTests.MissingParts.obstruction","HumanLimitsTests.atRisk","HumanLimitsTests.protectedLife","HumanLimitsTests.forewarned","HumanLimits.needsTrace","HumanLimits.outsideBoth","HumanLimits.accountsIff","HumanLimitsTests.jointDurationIff","HumanLimitsTests.everyPair","HumanLimitsTests.together", "AgencyTests.protection", "ComparativeTests.sometimes"],
    ["IV.5", ["II.12","II.16","III.7","III.8"],"PassionStrengthTests.One.passiveRenewal","PassionStrengthTests.One.sameForce","PassionStrengthTests.Two.flatDuration", "accumulated", "ExposureTests.sameDuration", "relativeIff"],
    ["V.28", []],
    ["IV.6", ["IV.5"],"PersistentPassionTests.Rehearsal.noPool","StubbornPassionTests.Rehearsal.unbounded","StubbornPassionTests.Loss.passiveLoss", "AgencyTests.fades", "ExposureTests.openContacts", "ExposureTests.oneContact", "ExposureTests.separateDates"],
    ["IV.7",["II.12","III.7","III.8"],"ResistanceTests.whole","ResistanceTests.disappears","CounteringAffectTests.withdrawal"],
    ["IV.9",["II.12","II.16","II.17","III.7","III.8"],"PresentCauseTests.gain","PresentCauseTests.tied","PresentCauseTests.reversed"],
    ["IV.10",["II.12","II.16","II.17","III.7","III.8","IV.9"],"TemporalDistanceTests.beyond","TemporalDistanceTests.masked","TemporalDistanceTests.sharp"],
    ["IV.11",["II.12","II.16","II.17","IV.9"],"ImaginedNecessityTests.noDenial","ImaginedNecessityTests.noIncrease","ImaginedNecessityTests.strongerImage"],
    ["IV.12",["II.12","III.18"],"PossibleReturnTests.OneMore.twoAgainstOne","PossibleReturnTests.tied","PossibleReturnTests.noReminder"],
    ["IV.8", ["I.15","I.16","I.18","II.12","II.22","III.7","III.8"],"ConsciousValueTests.bothWays","ConsciousValueTests.twoReadings","ConsciousValueTests.wrongThing", "AgencyTests.hiddenEffect"],
    ["IV.13",["II.12","II.17","II.18","IV.9"],"RecalledPastTests.simultaneous","RecalledPastTests.undisplayed","RecalledPastTests.tied"],
    ["IV.14",["I.16","I.18","II.12","II.32","III.7","III.8"],"TruthAndForceTests.strict","TruthAndForceTests.tie","TruthAndForceTests.survives"],
    ["IV.16",["I.16","I.18","II.12","III.7","III.8","IV.9"],"EasierChecksTests.strict","EasierChecksTests.persists","SeparateLossTests.together","SeparateLossTests.allPlans"],
    ["IV.17",["I.16","I.18","II.12","II.16","II.17","III.7","III.8"],"ContingentDesireTests.competition","ContingentDesireTests.shared"],
    ["IV.15", ["I.16","I.18","II.12","III.7","III.8","III.37","IV.8"],"WeakerDesireTests.strict","WeakerDesireTests.limits","OtherDesiresTests.one","OtherDesiresTests.merged","OtherDesiresTests.transparent", "onceIff", "manyIff", "RivalTests.several", "RivalTests.aligned", "RivalTests.justOne"],
    ["IV.18", ["I.16","I.18","II.12","III.7","III.8"],"StrongerDesireTests.strict","StrongerDesireTests.bypass","StrongerDesireTests.repair", "pairedWork","finalForceOrder","AgencyTests.equalStimuli","firstExtra","allLarger","helping"],
    ["IV.19", ["I.16","I.18","II.12","III.7","III.8","III.28","IV.8"],"JudgingDesireTests.decides","JudgingDesireTests.invited","JudgingDesireTests.opposite", "AgencyTests.noRoute"],
    ["IV.22", ["I.16","I.18","III.7"],"FirstVirtueTests.onlyBasis","FirstVirtueTests.coarse","FirstVirtueTests.part", "ownPower"],
    ["IV.20",["I.16","I.18","III.4","III.7"],"SelfPreservationTests.aid","SelfPreservationTests.outside","EnduranceTests.arbitrary","EnduranceTests.newCredit"],
    ["IV.21",["II.12","III.7","III.8"],"DesiringLifeTests.reserveTest","DesiringLifeTests.actualLife","DesiringLifeTests.repair"],
    ["IV.24",["I.16","I.18","III.7","III.8"],"GuidedLifeTests.coarse","GuidedLifeTests.duration","GuidedLifeTests.localOnly","RationalSourcesTests.current","RationalSourcesTests.split"],
    ["IV.25", ["I.16","I.18","III.7","III.8"],"OtherEndsTests.supplier","OtherEndsTests.plan","OtherEndsTests.lost", "AgencyTests.project"],
    ["IV.26", ["I.16","I.18","IV.24"],"ReasonEndTests.useful","ReasonEndTests.onlyProbe","ReasonEndTests.ulterior","ReasonEndTests.less", "ReasonTests.rationalPlan"],
    ["IV.27", ["I.16","I.18","II.10","II.32","IV.24","IV.26"],"CertainValueTests.integrated","CertainValueTests.unknown","CertainValueTests.differentEnd", "ReasonTests.verdictOnly"],
    ["IV.28", ["I.16","I.18","II.47","IV.24"],"HighestUnderstandingTests.twoWithdrawals","HighestUnderstandingTests.insufficient","EqualOmissionsTests.all","EqualOmissionsTests.separate", "ReasonTests.indispensable"],
    ["IV.29",["I.10","I.15","I.16","I.18","II.10","II.12","III.7","III.8","IV.8"],"CommonPowerTests.supplied","CommonPowerTests.goodAndBad","CommonPowerTests.different"],
    ["IV.30", ["I.10","I.15","I.16","I.18","II.10","II.12","II.22","III.7","III.8","IV.8"],"OpposedExerciseTests.fatigue","OpposedExerciseTests.withdrawalOnly", "OppositionTests.survivesLoss"],
    ["IV.31", [],"AgreeingPowerTests.linked","AgreeingPowerTests.two","AgreeingPowerTests.separate","AgreeingPowerTests.alternatives", "OppositionTests.joint"],
    ["IV.32", ["I.16","I.18","III.7","III.8"],"PassiveAgreementTests.paired","PassiveAgreementTests.active","JointTrialsTests.locked","JointTrialsTests.singleChange","JointTrialsTests.chain", "OppositionTests.coincidence"],
    ["IV.33", ["I.15","II.10","II.16","II.17","III.51"],"VariablePassionsTests.twoContrasts","VariablePassionsTests.closed","VariablePassionsTests.exactView", "OppositionTests.changing", "InconstancyTests.onlyOne", "InconstancyTests.twoPassions", "InconstancyTests.sameJoy", "InconstancyTests.joyAlone"],
    ["IV.34", ["I.15","II.10","II.12","II.16","III.27","III.29","III.32","III.40"],"SharedBookingTests.exchange","SharedBookingTests.reciprocal","SharedBookingTests.opposedSettings","SharedBookingTests.interrupted","SharedBookingTests.sequence","SharedBookingTests.silent","SharedBookingTests.difference","SharedBookingTests.noContinuation","SharedBookingTests.trackingWithoutPath","SharedBookingTests.changedAttribution","OpposedRivals.returnIff","OpposedRivals.hearing","Participants.faithful","SharedBookingTests.coincidence","OpposedRivals.Receipt.responseIff","OpposedRivals.Receipt.witnessIff","SharedBookingTests.limits","SharedBookingTests.separation","OpposedRivalsTests.exchange","Participants.mutual","OpposedRivalsTests.oneWay","OpposedRivalsTests.noParticipants","OpposedRivalsTests.noPerspective","OpposedRivalsTests.roles","OpposedRivalsTests.actionFrame","OpposedRivalsTests.noActionParticipants","OpposedRivalsTests.distinctTests","OpposedRivalsTests.noIndirectReturn","OpposedRivalsTests.noIndirectObservers","OpposedRivalsTests.twoViews","OpposedRivalsTests.mistaken", "OppositionTests.restrained","OppositionTests.sharedBlame"],
    ["IV.35", ["II.41","IV.31"],"MutualReasonTests.stable","MutualReasonTests.bothActive","MutualReasonTests.implement","MutualReasonTests.maxima", "OppositionTests.coincidence"],
    ["IV.36", ["I.16","I.34","II.10","II.12","II.47"],"CommonContentTests.difference","CommonContentTests.exclusive","CommonContentTests.rational", "ReasonTests.common"],
    ["IV.37", ["IV.19"],"SharingUnderstandingTests.heard","SharingUnderstandingTests.degrees","SharingUnderstandingTests.Partners.usable", "ReasonTests.cooperation"],
    ["IV.38",["II.12"],"WiderCapacityTests.redundant","WiderCapacityTests.growth","WiderCapacityTests.credited"],
    ["IV.39", ["II.12"],"PreservingFormTests.diminished","PreservingFormTests.missed","PreservingFormTests.totalLoss", "CoordinationTests.replacement"],
    ["IV.40",["I.16","I.18","IV.26"],"SeparateDutiesTests.masked","CivicAccordTests.joint","CivicAccordTests.synchronized","CivicAccordTests.rankings"],
    ["IV.41",["II.12"],"DirectValueTests.cause","DirectValueTests.collateral","DirectValueTests.reversal"],
    ["IV.42",["II.12"],"BalancedJoyTests.inheritedIdeas","BalancedJoyTests.saturated","BalancedJoyTests.sameAddition"],
    ["IV.43",["II.12","III.7","III.8"],"LimitedPleasureTests.persistent","LimitedPleasureTests.restoration","LimitedPleasureTests.tooMuch","LimitedPleasureTests.jumps"],
    ["IV.44",["II.12","III.7","III.8","IV.5"],"ExcessiveAttachmentTests.separate","ExcessiveAttachmentTests.merged","ExcessiveAttachmentTests.stronger"],
    ["IV.45", ["I.15","I.16","I.18","I.34","II.10","II.12","III.7","III.8","IV.8","IV.37","IV.41"],"HarmfulHatredTests.topic","HarmfulHatredTests.invitation","HarmfulHatredTests.restrained", "OppositionTests.mixed"],
    ["IV.46", ["I.16","I.18","II.12","III.7","III.8","IV.37","IV.41"],"GenerousReplyTests.attempt","GenerousReplyTests.deployment","GenerousReplyTests.contrast", "Occasion.sharedTask", "OppositionTests.privateCost","OppositionTests.kindness"],
    ["IV.47", ["II.12"],"UnsteadyHopeTests.Rehearsal.ignored","UnsteadyHopeTests.Stranger.substitute", "ReasonTests.hopeAlone", "Suspense.turns", "SuspenseTests.whichEvent", "SuspenseTests.fearedFailure"],
    ["IV.48",["I.16","I.18"],"MisplacedEsteemTests.verdict","MisplacedEsteemTests.correctable","MisplacedEsteemTests.incompleteScale"],
    ["IV.49",["I.15","II.10","II.12","III.7","III.8","III.27","III.30"],"PraisedEstimateTests.verdict","PraisedEstimateTests.intermediate","PraisedEstimateTests.blocked","PraisedEstimateTests.alternative"],
    ["IV.53", ["I.16","I.18","I.34"], "SelfTests.truthfulLoss", "SelfTests.sameSource"],
    ["IV.55", [], "Ranking.severity", "SelfErrorTests.gap", "SelfErrorTests.lucky", "AppraisalCases.cohort", "AppraisalCases.scope"],
    ["IV.56", ["I.16","I.18","I.34","IV.55"], "VirtueKnowledge.minimumIff", "VirtueKnowledge.leastWithoutGaps", "ExtremesTests.minimumWithActivity", "ExtremesTests.middleSurvives", "ExtremesTests.losingMiddle"],
    ["IV.57", ["I.15","II.10","II.16"], "SelfTests.critic", "FlatteryTests.visitors", "FlatteryTests.insufficient", "FlatteryTests.noCredit"],
    ["IV.58", ["I.15","I.16","I.18","I.34","II.10","II.16"], "SelfTests.honored"],
    ["IV.59", ["I.16","I.18","I.34"], "SelfTests.obscured"],
    ["IV.60", ["I.15","I.16","I.18","I.34","II.10","II.16"], "CoordinationTests.bothImpulses"],
    ["IV.63", [], "activeAffect"],
    ["IV.64", ["I.15","II.10"], "AgencyTests.reportOnly"],
    ["IV.65", ["I.16","I.18","I.34"], "OppositionTests.equalValues"],
    ["IV.66", ["IV.62", "IV.65"], "OppositionTests.delayed"],
    ["IV.68", ["IV.64"], "verdict"],
    ["IV.71", ["I.15","II.10","II.16"], "OppositionTests.service"],
    ["IV.72", ["I.16","I.18","I.34","IV.65"], "OppositionTests.temptation"],
    ["V.3", ["I.16","I.34"], "cessation", "internalCost", "testCost", "ClarityTests.oneDetail", "ClarityTests.crossed", "ClarityTests.gained"],
    ["V.4", ["I.15","II.10"], "RemedyTests.detail"],
    ["V.5", ["III.48"], "RemedyTests.addedAttention"],
    ["V.6", ["I.16","I.18","I.21","I.22","I.34","V.5"], "RemedyTests.determinedYetUnknown", "effectOfNecessity"],
    ["V.1", [], "Ethica.Proofs.V.p1"],
    ["V.10", ["I.16","I.18","I.34","V.1"], "RemedyTests.interference", "executableOrder", "planOrder"],
    ["V.11", ["V.8"], "RemedyTests.distinctCues"],
    ["V.12", ["I.16","I.18","I.34","V.11"], "RemedyTests.opportunities"],
    ["V.13", ["V.11"], "RemedyTests.distinctCues"],
    ["V.14", ["I.8","I.15","I.18","I.19","II.10","V.4"], "ReferenceTests.conscious"],
    ["V.15", ["I.15","II.10","II.16","V.14"], "ReferenceTests.clearer"],
    ["V.16", ["I.8","I.15","I.18","I.19","V.11","V.15"], "ReferenceTests.renewalTest"],
    ["V.17", ["I.15","I.19"], "DevotionTests.fixedProfile"],
    ["V.18", ["V.14"], "DevotionTests.lostDetail"],
    ["V.19", ["V.17"], "DevotionTests.mistakenReturn"],
    ["V.20", ["I.8","I.15","I.16","I.18","I.19","I.34","II.10","II.16","V.15","V.18"], "Company.threshold","CompanyTests.headcount","CompanyTests.oneLetter","CompanyTests.unequal","DevotionTests.rank"],
    ["V.21", [], "Register.seed", "Register.ofDating", "Register.unsupportedIff", "RegisterTests.noReplay",
      "PassionDates.bypass", "PassionDates.misdated", "DatedImages.registeredImage"],
    ["V.34", ["V.21"], "Register.ownImage", "PassionDates.ambiguity", "PassionDates.loss"],
    ["V.22", ["I.16", "I.18", "I.27"], "fromSource"],
    ["V.23", ["I.6","I.15","I.16","I.18","I.34","II.10","V.21","V.22"],
      "Biography.modeWithGap", "Biography.sound", "Biography.silence", "prescribedIff", "sameCue", "noPerpetuity", "namedContentIff", "LifetimeTests.anyHorizon", "LifetimeTests.noPermanentMemory"],
    ["V.24", [], "InsightTests.fixedAttributes", "binaryGrowthIff", "PerfectionTests.twoSubjects",
      "topicCost","exerciseCost","exercisedGrowth","TopicTests.restricted","TopicTests.dormant"],
    ["V.25", ["I.8","I.15","I.16","I.18","I.19","I.34","V.24"], "InsightTests.bounded"],
    ["V.26", ["V.24", "V.25"], "InsightTests.intensities"],
    ["V.27", ["V.25"], "InsightTests.joy"],
    ["V.29", ["I.15","I.16","I.18","I.34","II.10"], "FormalTests.incidental"],
    ["V.31", ["I.6","I.8","I.15","I.16","I.18","I.19","II.10","V.21","V.22","V.25","V.29","V.30"], "FormalTests.intuition"],
    ["V.32", ["I.18","V.27"], "creditedInsight"],
    ["V.33", ["I.18","V.31","V.32"], "FormalTests.lasting"],
    ["V.35", ["I.7","I.15","I.16","I.18"], "SelfLoveTests.coincidentPowers"],
    ["V.36", ["I.15","I.18","II.10","V.22","V.31","V.35"], "SelfLoveTests.properPart"],
    ["V.37", ["I.18","V.33"], "FormalTests.interference"],
    ["V.38", ["I.16","I.18","I.34"], "InsightTests.unrelatedGain"],
    ["V.39", ["I.6","I.15","I.18","II.10","V.10","V.16","V.21","V.22","V.25","V.29","V.33"], "AptitudeTests.outnumbered"],
    ["V.40", ["I.9","I.16","I.18","I.34"], "ReportTests.growthInsufficient", "ReportTests.sharedContrasts", "PerfectionTests.falseConverse"],
    ["V.41", ["I.8","I.15","I.16","I.18","I.19","I.34","II.10","II.16","IV.69","IV.72"], "PracticalTests.exclusive", "PracticalTests.unnamedPower"],
    ["V.42", ["I.15","I.16","I.18","I.34","II.10","V.22","V.32","V.35","V.38"], "BlessednessTests.paidLesson", "BlessednessTests.taggedLove", "BlessednessTests.attributeBoundary",
      "identityIff","acquisitionAtIff","bodilyCoverage","bodilyIdentity","BlessednessTests.twoProfiles","BlessednessTests.fixedTopicGap"]
  ]) {
    await search(key);
    const nodes = await page.locator("#network button.node strong").allTextContents();
    for (const input of inputs) assert.ok(nodes.includes(input), key + " needs " + input);
    const audit = await page.textContent("#audit");
    for (const test of tests) assert.ok(audit.includes(test), key + " lacks " + test);
  }
  const costs = await page.evaluate(() => Object.fromEntries(texts.map(({id,audit}) =>
    [id,[audit.hypotheses,audit.explicit,audit.grounds]])));
  assert.equal(Object.keys(costs).length,259);
  for (const [props,total,grounds] of Object.values(costs)) {
    assert.ok(Number.isInteger(props) && Number.isInteger(total) && props <= total);
    assert.ok(grounds === 0 || grounds === 1);
  }
  assert.deepEqual(costs["2.15"],[15,16,1]);
  assert.deepEqual(costs["2.24"],[3,8,1]);
  assert.deepEqual(costs["2.28"],[15,16,1]);
  assert.deepEqual(costs["2.29"],[13,14,1]);
  assert.deepEqual(costs["3.3"],[3,6,1]);
  assert.deepEqual(costs["3.6"],[5,6,1]);
  assert.deepEqual(costs["3.7"],[7,8,1]);
  assert.deepEqual(costs["3.8"],[6,6,0]);
  assert.deepEqual(costs["3.9"],[5,7,1]);
  assert.deepEqual(costs["3.54"],[7,10,1]);
  assert.deepEqual(costs["3.2"],[7,12,1]);
  assert.deepEqual(costs["4.31"],[4,4,0]);
  assert.deepEqual(costs["4.35"],[16,18,1]);
  assert.deepEqual(costs["4.34"],[21,29,1]);
  assert.deepEqual(costs["3.36"],[11,15,1]);
  assert.deepEqual(costs["3.45"],[20,27,1]);
  // Review changes to the inventory, including cases without any direct Ground.
  const sources = await page.evaluate(() => Object.fromEntries(texts.map(t => [t.id,t.audit.groundSources])));
  assert.deepEqual(Object.keys(sources).filter(id => sources[id].length > 1), [
    "3.29","3.32","3.33","3.34","3.35","3.39","3.42","3.43","3.44","3.45","3.47",
    "4.34","4.46","4.49"
  ]);
  assert.deepEqual(sources["3.36"],["h"]);
  assert.deepEqual(sources["3.53"],["h"]);
  assert.deepEqual(sources["3.58"],["c.ground"]);
  assert.deepEqual(costs["3.53"],[13,15,1]);
  assert.deepEqual(costs["3.58"],[13,15,0]);
  assert.deepEqual(sources["4.34"],["u.ground","h","v.ground"]);
  assert.deepEqual(sources["4.46"],["c.ground","receiver.ground"]);
  await search("IV.34");
  assert.match(await page.textContent("#audit .groundReview"),/Participants identifies/);
  await search("IV.46");
  assert.match(await page.textContent("#audit .groundReview"),/c\.ground, receiver\.ground/);
  for (const id of ["III.36","III.53","III.58"]) {
    await search(id);
    assert.equal(await page.locator("#audit .groundReview").count(),0);
  }
  const dependencies = await page.evaluate(() => Object.fromEntries(texts.map(t => [t.id,t.audit.inputs])));
  const [identity25, composed25, rank25] = await page.evaluate(() =>
    ["EssenceProduction.viaIdentity","EssenceProduction.composed","EssenceProductionTests.lower"]
      .map(name => calls["Ethica.Proofs.I."+name]));
  for (const name of ["p18","p20","EssenceProduction.crossesIff"]) {
    assert.ok(identity25.includes("Ethica.Proofs.I."+name),name);
  }
  assert.ok(!identity25.includes("Ethica.Proofs.I.p25"));
  assert.ok(composed25.includes("Ethica.Proofs.I.EssenceProduction.viaIdentity"));
  assert.ok(rank25.includes("Ethica.Proofs.I.EssenceProduction.ranked"));
  // Keep the historical citation distinct from the narrowed Lean argument.
  const [reportPaths,citations25,clear25,law25] = await page.evaluate(() => [
    Object.fromEntries(texts.map(t => [t.id,t.audit.reports])),
    ["5.22","5.24","5.36"].map(id=>statements.get(id).cites),
    signatures["Ethica.Proofs.II.Provenance.clear"],calls["Ethica.Proofs.V.sourceLaw"]]);
  assert.deepEqual(costs["2.1"],[6,9,1]);
  assert.deepEqual(costs["2.2"],[9,12,1]);
  assert.deepEqual(dependencies["2.1"],["1.10","1.15","1.16","1.25"]);
  assert.deepEqual(dependencies["2.2"],["2.1"]);
  assert.deepEqual(dependencies["2.5"],["1.10","1.15","1.16","1.18","2.1","2.3"]);
  assert.deepEqual(reportPaths["2.5"],[]);
  assert.deepEqual(costs["2.5"],[9,14,1]);
  assert.deepEqual(costs["2.6"],[6,9,1]);
  assert.deepEqual(dependencies["2.6"],["1.10","1.15","1.16","1.18","1.25"]);
  assert.deepEqual(reportPaths["2.6"],[]);
  const [five,six,thoughtRoute,modeRoute] = await page.evaluate(() =>
    ["p5","p6","throughThought","SourceRoles.isolate"].map(n => calls["Ethica.Proofs.II."+n]));
  assert.deepEqual(five.slice().sort(),["Ethica.Proofs.II.p3","Ethica.Proofs.II.throughThought"]);
  assert.ok(six.includes("Ethica.Proofs.I.p25"));
  assert.ok(six.includes("Ethica.Proofs.II.SourceRoles.coverageCost"));
  assert.ok(thoughtRoute.includes("Ethica.Proofs.II.p1"));
  for (const route of [six,thoughtRoute]) {
    assert.ok(route.includes("Ethica.Proofs.II.SourceRoles.isolate"));
    assert.ok(route.includes("Ethica.Proofs.II.ProductiveNames.identifies"));
  }
  assert.ok(modeRoute.includes("Ethica.Proofs.II.SourceRoles.channel"));
  const [one,two,shared,earlier] = await page.evaluate(() =>
    ["II.p1","II.p2","II.ProductiveNames.shared","II.byRecognition"].map(n => calls["Ethica.Proofs."+n]));
  for (const part of ["shared","identifies","exclusiveIff"]) assert.ok(one.includes("Ethica.Proofs.II.ProductiveNames."+part));
  assert.deepEqual(two,["Ethica.Proofs.II.p1"]);
  assert.ok(shared.includes("Ethica.Proofs.I.p25"));
  assert.ok(shared.includes("Ethica.Proofs.II.ProductiveNames.copy"));
  assert.ok(!earlier.includes("Ethica.Proofs.I.p25"));
  assert.deepEqual(costs["1.35"],[8,11,1]);
  assert.deepEqual(dependencies["1.35"],["1.34"]);
  assert.deepEqual(reportPaths["1.35"],[]);
  assert.deepEqual(costs["2.3"],[9,14,1]);
  assert.deepEqual(dependencies["2.3"],["1.16","1.18","1.34","1.35","2.1"]);
  assert.deepEqual(reportPaths["2.3"],[]);
  const [ideas3,selection3,live3] = await page.evaluate(() =>
    ["II.p3","II.Formation.select","II.Formation.live"].map(n => calls["Ethica.Proofs."+n]));
  for (const part of ["p1","Formation.select","Formation.live","Formation.range"])
    assert.ok(ideas3.includes("Ethica.Proofs.II."+part));
  for (const part of ["analyze","generate","valid","Unfolds.atSource"])
    assert.ok(selection3.includes("Ethica.Proofs.II.Formation."+part));
  assert.deepEqual(live3.slice().sort(),["Ethica.Proofs.I.p34","Ethica.Proofs.I.p35"]);
  const ideaType = await page.evaluate(() => signatures["Ethica.Proofs.II.p3"]);
  assert.doesNotMatch(ideaType,/CanThink|\bIdeas\b/);
  for (const part of ["FormationLaw","Unfolds","Necessary","Acting","AttributeOf"])
    assert.ok(ideaType.includes(part),part);
  assert.deepEqual(costs["2.4"],[12,19,1]);
  assert.deepEqual(dependencies["2.4"],["1.15","1.30","2.3"]);
  assert.deepEqual(reportPaths["2.4"],[]);
  const [unique4,account4,recover4,cost4] = await page.evaluate(() =>
    ["II.p4","II.sameAccount","II.Uniqueness.recovers","II.Uniqueness.cost"].map(n => calls["Ethica.Proofs."+n]));
  assert.deepEqual(unique4,["Ethica.Proofs.II.sameAccount"]);
  assert.deepEqual(account4.slice().sort(),["Uniqueness.fixes","Uniqueness.recovers","p3"].map(n => "Ethica.Proofs.II."+n));
  assert.ok(recover4.includes("Ethica.Proofs.I.p30"));
  assert.ok(recover4.includes("Ethica.Proofs.II.Uniqueness.recover"));
  assert.deepEqual(cost4,["Ethica.Proofs.I.recoverContent"]);
  const [numberType,accountType] = await page.evaluate(() =>
    ["p4","sameAccount"].map(n => signatures["Ethica.Proofs.II."+n]));
  assert.match(numberType,/Uniqueness.Separates/);
  assert.doesNotMatch(accountType,/Uniqueness.Separates|CanThink|ContentSuffices/);
  const historyUsers = ["4.53","4.56","4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12",
    "5.20","5.23","5.25","5.29","5.38","5.40","5.41","5.42"];
  assert.deepEqual(Object.keys(reportPaths).filter(k => reportPaths[k].includes("1.35h")),historyUsers);
  assert.deepEqual(costs["1.36"],[3,5,1]);
  assert.deepEqual(dependencies["1.36"],["1.16","1.25","1.34"]);
  assert.deepEqual(reportPaths["1.36"],[]);
  const profileUsers = ["2.20","2.21","2.23","2.24","2.26","2.30","2.39","2.47","3.3","3.10","4.36","4.45"];
  const probeUsers = [...profileUsers,"3.1","3.7",...historyUsers,"5.3"];
  assert.deepEqual(Object.keys(reportPaths).filter(k => reportPaths[k].includes("1.36o")).sort(),probeUsers.sort());
  for (const key of probeUsers) assert.ok(!dependencies[key].includes("1.36"),key);
  const [production36, probe36, cost36] = await page.evaluate(() =>
    ["I.p36","I.probeEffect","I.Contribution.uniformIff"].map(n => calls["Ethica.Proofs."+n]));
  assert.deepEqual(production36.slice().sort(),["Contribution.effect","Contribution.routesIff","p16","p25","p34"]
    .map(n => "Ethica.Proofs.I."+n));
  assert.ok(!probe36.includes("Ethica.Proofs.I.p36"));
  assert.ok(cost36.includes("Ethica.Proofs.I.p36"));
  for (const key of historyUsers) {
    assert.ok(reportPaths[key].includes("1.35a"),key);
    assert.ok(!dependencies[key].includes("1.35"),key);
  }
  const [force35, guarantee35, ability35, candidates3] = await page.evaluate(() =>
    ["I.p35","I.Conception.guaranteeIff","I.exerciseInHistories","II.fromCandidates"].map(n => calls["Ethica.Proofs."+n]));
  assert.deepEqual(force35.slice().sort(),["Ethica.Proofs.I.Conception.realize","Ethica.Proofs.I.p34"]);
  assert.ok(guarantee35.includes("Ethica.Proofs.I.p35"));
  for (const row of [ability35,candidates3]) {
    assert.ok(row.includes("Ethica.Proofs.I.fromAbility"));
    assert.ok(!row.includes("Ethica.Proofs.I.p35"));
  }
  assert.deepEqual(costs["1.26"],[3,5,1]);
  assert.deepEqual(dependencies["1.26"],["1.25"]);
  assert.deepEqual(dependencies["1.27"],[]);
  assert.deepEqual(costs["1.27"],[6,6,0]);
  assert.deepEqual(reportPaths["1.27"],["1.27c","1.27s"]);
  const [persist27,loss27,uniform27,stable33] = await page.evaluate(() =>
    ["p27","Cancellation.lossIff","Cancellation.uniformIff","stableHistories"].map(name => calls["Ethica.Proofs.I."+name]));
  for (const proof of ["Cancellation.stillActs","Cancellation.lossIff"]) assert.ok(persist27.includes("Ethica.Proofs.I."+proof));
  for (const proof of ["earlierActive","completeCause"]) assert.ok(loss27.includes("Ethica.Proofs.I."+proof));
  for (const proof of ["p18","p27","Unobserved.operation"]) assert.ok(uniform27.includes("Ethica.Proofs.I."+proof));
  assert.ok(stable33.includes("Ethica.Proofs.I.p27"));
  assert.deepEqual(dependencies["1.28"],["1.18","1.21","1.22","1.24","1.26"]);
  assert.deepEqual(dependencies["1.29"],["1.16","1.26","1.27"]);
  assert.deepEqual(costs["1.29"],[7,9,1]);
  assert.deepEqual(dependencies["1.30"],["1.15"]);
  assert.deepEqual(costs["1.30"],[5,9,1]);
  assert.deepEqual(reportPaths["1.30"],[]);
  assert.deepEqual(costs["1.31"],[8,11,1]);
  assert.deepEqual(dependencies["1.31"],["1.10","1.15","1.16","1.24"]);
  assert.deepEqual(reportPaths["1.31"],[]);
  for (const id of ["1.31c","1.32h"]) assert.deepEqual(Object.keys(reportPaths).filter(k => reportPaths[k].includes(id)),["2.48"]);
  assert.deepEqual(costs["1.32"],[10,14,1]);
  assert.deepEqual(reportPaths["1.32"],[]);
  assert.deepEqual(dependencies["1.32"],["1.21","1.22","1.23","1.28","1.29","1.31"]);
  const [dated32, live32, finite32, eternal32, cites32] = await page.evaluate(() => [
    ...["p32","Volition.active","Volition.finite","Volition.eternal"].map(k => calls["Ethica.Proofs.I."+k]),
    statements.get("1.32").cites]);
  assert.deepEqual(cites32,["1.23","1.28"]);
  for (const n of ["p31","Volition.active","Volition.finite","Volition.eternal"]) assert.ok(dated32.includes("Ethica.Proofs.I."+n),n);
  assert.ok(live32.includes("Ethica.Proofs.I.p29"));
  for (const n of ["p28","Volition.active","Volition.eventIff","ActingAt.determines"]) assert.ok(finite32.includes("Ethica.Proofs.I."+n),n);
  for (const n of ["p23","p22","Volition.expressed"]) assert.ok(eternal32.includes("Ethica.Proofs.I."+n),n);
  const [acts31, prior32, will32, particular, throughActs, text31] = await page.evaluate(() => [
    calls["Ethica.Proofs.I.p31"],calls["Ethica.Proofs.I.willInHistories"],calls["Ethica.Proofs.I.ThoughtForm.willUnder"],
    calls["Ethica.Proofs.II.particularsOfContrast"],calls["Ethica.Proofs.II.thoughtFromActs"],statements.get("1.31").cites]);
  assert.deepEqual(text31,["1.15","1.29"]);
  for (const n of ["ThoughtForm.requires","ThoughtForm.excludes","coverageOnly","p10","p24"]) {
    assert.ok(acts31.includes("Ethica.Proofs.I."+n),n);
  }
  assert.ok(!acts31.includes("Ethica.Proofs.I.modeOfRequirement"));
  assert.ok(prior32.includes("Ethica.Proofs.I.modeOfRequirement"));
  for (const n of ["p31","willInHistories"]) assert.ok(will32.includes("Ethica.Proofs.I."+n));
  for (const n of ["requires","excludes"]) assert.ok(particular.includes("Ethica.Proofs.I.ThoughtForm."+n));
  assert.ok(throughActs.includes("Ethica.Proofs.II.byRecognition"));
  assert.ok(!throughActs.includes("Ethica.Proofs.II.p1"));
  assert.ok(throughActs.includes("Ethica.Proofs.II.particularsOfContrast"));
  assert.deepEqual(Object.keys(dependencies).filter(k => dependencies[k].includes("1.29")),["1.32","1.33"]);
  assert.deepEqual(dependencies["1.33"],["1.16","1.29"]);
  assert.deepEqual(reportPaths["1.33"],[]);
  assert.deepEqual(costs["1.33"],[4,6,1]);
  const [whole33,source33,day33,uniform33,gap33,text33] = await page.evaluate(() => [
    ...["p33","DatedOrder.sourceDiff","DatedOrder.order","DatedOrder.exactness","DatedOrder.gapObstruction"]
      .map(n => calls["Ethica.Proofs.I."+n]),statements.get("1.33").cites]);
  assert.deepEqual(text33,["1.11","1.14","1.16","1.29"]);
  for (const n of ["DatedOrder.sourceDiff","DatedOrder.completeIff","DatedOrder.sufficient","p29"])
    assert.ok(whole33.includes("Ethica.Proofs.I."+n),n);
  assert.ok(!whole33.includes("Ethica.Proofs.I.stableHistories"));
  assert.ok(source33.includes("Ethica.Proofs.I.earlierActive"));
  assert.ok(day33.includes("Ethica.Proofs.I.p29"));
  for (const n of ["Unobserved.operation","DatedOrder.sufficient"]) assert.ok(uniform33.includes("Ethica.Proofs.I."+n),n);
  for (const n of ["p28","DatedOrder.exactness"]) assert.ok(gap33.includes("Ethica.Proofs.I."+n),n);
  const totalUsers = Object.keys(reportPaths).filter(k => reportPaths[k].includes("1.29t"));
  assert.equal(totalUsers.length,56);
  assert.ok(!totalUsers.includes("2.34") && !totalUsers.includes("2.36"));
  for (const key of totalUsers) {
    for (const lemma of ["1.26a","1.26e"]) assert.ok(reportPaths[key].includes(lemma),key);
    for (const cause of ["1.16","1.18"]) assert.ok(dependencies[key].includes(cause),key);
  }
  const [dated29, total29, copied29, selection29] = await page.evaluate(() =>
    ["p29","totalOperation","DatedNecessity.uniformIff","Chronicle.spliceIff"].map(name => calls["Ethica.Proofs.I."+name]));
  for (const proof of ["p16","p26","p27","DatedNecessity.meetsIff"]) assert.ok(dated29.includes("Ethica.Proofs.I."+proof));
  assert.ok(!dated29.includes("Ethica.Proofs.I.totalOperation"));
  for (const proof of ["actionsAvailable","eventCause"]) assert.ok(total29.includes("Ethica.Proofs.I."+proof));
  assert.ok(copied29.includes("Ethica.Proofs.I.p29"));
  assert.ok(selection29.includes("Ethica.Proofs.I.Chronicle.iffOperation"));
  assert.deepEqual(reportPaths["1.28"],["1.26e","1.27s","1.28o"]);
  assert.deepEqual(costs["1.28"],[9,11,1]);
  const [acting28,origin28,regress28] = await page.evaluate(() =>
    ["p28","Acting.origins","regressFromOrigin"].map(name => calls["Ethica.Proofs.I."+name]));
  for (const proof of ["p24","p26","Acting.origins","regressFromOrigin"]) assert.ok(acting28.includes("Ethica.Proofs.I."+proof));
  assert.ok(origin28.includes("Ethica.Proofs.I.Cancellation.stillActs"));
  for (const proof of ["p21","p22"]) assert.ok(regress28.includes("Ethica.Proofs.I."+proof));
  assert.deepEqual(Object.keys(reportPaths).filter(k => reportPaths[k].includes("1.28o")),
    ["1.28","2.30","2.31","2.48","3.4","3.5","3.10","4.1","5.6"]);
  assert.deepEqual(reportPaths["1.29"],[]);
  const [directed26,required26,persist26] = await page.evaluate(() =>
    ["p26","Determination.directsIff","directionPersists"].map(name => calls["Ethica.Proofs.I."+name]));
  for (const proof of ["p25","Determination.directsIff"]) assert.ok(directed26.includes("Ethica.Proofs.I."+proof));
  for (const proof of ["p26","completeCause"]) assert.ok(persist26.includes("Ethica.Proofs.I."+proof));
  assert.ok(!required26.includes("Ethica.Proofs.I.p26"));
  assert.deepEqual(costs["1.25"],[7,11,1]);
  assert.deepEqual(reportPaths["1.25"],["1.25c","1.25g"]);
  const [main25, generation25, converse25, text25] = await page.evaluate(() => [
    calls["Ethica.Proofs.I.p25"],calls["Ethica.Proofs.I.EssenceProduction.entry"],
    calls["Ethica.Proofs.I.EssenceProduction.bridgeIff"],statements.get("1.25").cites]);
  assert.deepEqual(text25,["1.15"]);
  for (const proof of ["entry","composed"]) assert.ok(main25.includes("Ethica.Proofs.I.EssenceProduction."+proof));
  assert.ok(generation25.includes("Ethica.Proofs.I.EssenceProduction.coverageIff"));
  assert.ok(!main25.includes("Ethica.Proofs.I.EssenceProduction.fromConception"));
  assert.ok(converse25.includes("Ethica.Proofs.I.EssenceProduction.fromConception"));
  for (const cited of citations25) assert.ok(cited.includes("1.25"));
  for (const key of ["2.41","2.42","2.44","2.49","4.27","5.24","5.26","5.31"]) {
    assert.ok(reportPaths[key].includes("1.25s"),key);
    assert.ok(!reportPaths[key].includes("1.25l") && !dependencies[key].includes("1.25"),key);
  }
  for (const key of ["5.22","5.25","5.32","5.33","5.35","5.36","5.37","5.39","5.42"]) {
    assert.ok(reportPaths[key].includes("1.25l"),key);
    assert.ok(dependencies[key].includes("1.18") && !dependencies[key].includes("1.25"),key);
  }
  // I.24 itself needs only A4 and the two facts about this production.
  // Its admission corollary uses a state. V.35 uses I.7 for the source.
  assert.deepEqual(costs["1.24"],[3,3,0]);
  assert.deepEqual(dependencies["1.24"],[]);
  assert.deepEqual(reportPaths["1.24"],[]);
  const product = await page.evaluate(() => signatures["Ethica.Proofs.I.p24"]);
  assert.match(product,/I\.A4 .*f[\s\S]*I\.Intrinsic[\s\S]*I\.Admissible/);
  assert.doesNotMatch(product,/Ground|Production|FromItself|SubstanceReasons/);
  assert.deepEqual(Object.keys(dependencies).filter(k => dependencies[k].includes("1.24")),
    ["1.28","1.31","2.45","2.48","4.4"]);
  assert.deepEqual(Object.keys(reportPaths).filter(k => reportPaths[k].includes("1.24d")),
    ["2.45","2.48","4.4"]);
  assert.deepEqual(dependencies["5.24"],[]);
  assert.deepEqual(costs["5.24"],[2,6,0]);
  assert.deepEqual(costs["5.21"],[3,5,0]);
  assert.deepEqual(costs["5.34"],[5,8,0]);
  for (const id of ["5.21","5.34"]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of ["Register","sound","required"]) assert.ok(sig.includes(term),id + " lacks " + term);
    assert.doesNotMatch(sig,/Memory|traceOf|embodied/);
  }
  assert.deepEqual(costs["5.39"],[9,19,0]);
  assert.deepEqual(costs["5.42"],[3,6,0]);
  assert.deepEqual(costs["5.23"],[1,4,0]);
  const parts = await page.evaluate(() => Object.fromEntries(
    ["p23","profileIff","formalSource","prescribedIff","samePower","sameAct","p42"]
      .map(name => [name, signatures["Ethica.Proofs.V."+name]])));
  assert.match(parts.p23,/Biography/);
  assert.match(parts.p23,/remembers/);
  assert.doesNotMatch(parts.p23,/Memory|Remember|traceReport/);
  for (const name of ["profileIff","formalSource","prescribedIff","samePower","sameAct","p42"]) {
    assert.ok(parts[name],name);
    assert.doesNotMatch(parts[name],/Biography|Memory|Register|traceReport/);
  }
  assert.match(parts.prescribedIff,/constituent/);
  assert.match(parts.prescribedIff,/fromSource/);
  assert.doesNotMatch(clear25,/Ground/);
  assert.deepEqual(law25,["Ethica.Proofs.I.p18"]);
  assert.deepEqual(dependencies["1.8"],["1.5","1.7"]);
  assert.deepEqual(dependencies["1.12"],["1.2","1.5","1.6","1.7","1.8"]);
  assert.deepEqual(dependencies["1.13"],["1.5","1.11"]);
  const [infinity,division,divine] = await page.evaluate(() =>
    ["1.8","1.12","1.13"].map(k=>signatures[statements.get(k).audit.primary]));
  assert.match(infinity,/NoIndependentLimit/);
  assert.match(division,/DivisibleUnder/);
  for (const word of ["ModeOf","FromPieces","Exhausts"]) assert.ok(divine.includes(word),word);
  assert.deepEqual(dependencies["3.19"],["1.15","2.12","2.16","2.17","3.7","3.8"]);
  for (const id of ["3.19","3.21","3.25"]) {
    assert.deepEqual(costs[id],[22,23,1]);
    const type = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    assert.doesNotMatch(type,/DetectsOmissions|FiniteAnalysis/);
    assert.match(type,/f.needs/);
  }
  const [commonStep, testCase] = await page.evaluate(() =>
    ["SupportForImages.supportAt","PreservingLoveTests.Direct.twoReports"]
      .map(n => signatures["Ethica.Proofs.III."+n]));
  assert.doesNotMatch(commonStep,/DetectsOmissions|FiniteAnalysis/);
  assert.match(commonStep,/pursuit/);
  for (const term of [/¬\s*(?:\w+\.)*DetectsOmissions/, /¬\s*(?:\w+\.)*FiniteAnalysis/,
      /¬\s*(?:\w+\.)*Path/, /decisive/]) assert.match(testCase, term);
  assert.deepEqual(dependencies["3.20"],["1.15","2.12","2.17","3.7","3.8"]);
  assert.deepEqual(costs["3.20"],[23,24,1]);
  const relief = await page.evaluate(() => signatures[statements.get("3.20").audit.primary]);
  assert.doesNotMatch(relief,/DetectsOmissions|FiniteAnalysis|\(only :/);
  assert.deepEqual(dependencies["3.21"], ["3.19"]);
  assert.deepEqual(dependencies["3.22"], ["3.21"]);
  assert.deepEqual(dependencies["3.23"], ["1.15","2.12"]);
  assert.deepEqual(dependencies["3.24"], ["3.23"]);
  assert.deepEqual(dependencies["3.25"], ["2.12","3.7","3.8","3.21"]);
  assert.deepEqual(dependencies["3.26"], ["1.15","2.12","3.7","3.8","3.23"]);
  for (const [id, props, total] of [["3.23",13,14],["3.24",16,20],["3.26",23,24],["3.47",16,20]]) {
    assert.deepEqual(costs[id],[props,total,1]);
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    assert.doesNotMatch(sig,/\((only|ready|restored) :|RecoveryTrial/);
    for (const term of ["retainedRules","outlet","joy"]) assert.ok(sig.includes(term),id + " lacks " + term);
    if (id === "3.26") assert.doesNotMatch(sig,/Capacity/);
  }
  const releaseSign = await page.evaluate(() => signatures["Ethica.Proofs.III.OpposedTransition.release"]);
  assert.doesNotMatch(releaseSign,/exerts/);
  assert.match(releaseSign,/event/);
  assert.deepEqual(dependencies["3.45"], ["1.15","2.10","3.21","3.27","3.40"]);
  assert.deepEqual(dependencies["3.46"], ["3.16"]);
  for (const k of ["3.35","5.20"]) assert.ok(!dependencies[k].includes("3.21"));
  assert.deepEqual(dependencies["3.31"],["1.15","2.10","3.27"]);
  assert.deepEqual(dependencies["3.35"],["1.15","2.10","2.12","3.12","3.27","3.28","3.31"]);
  assert.deepEqual(dependencies["5.20"],["1.8","1.15","1.16","1.18","1.19","1.34","2.10","2.16","5.15","5.18"]);
  const [constant,bond,company] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.III.renewedBacking"], signatures["Ethica.Proofs.III.bondRivalry"], ...["5.20"].map(k => signatures[statements.get(k).audit.primary])]);
  for (const term of ["firmer","divided","imagined","moves"]) assert.ok(constant.includes(term),term);
  for (const term of ["matched","valued","enviesRival","distinguishes"]) assert.ok(bond.includes(term),term);
  for (const term of ["sharesRecognition","resents","Nodup","endures"]) assert.ok(company.includes(term),term);
  for (const sig of [constant,bond,company]) assert.doesNotMatch(sig,/\bscale\b|frustration|\bbonus\b/);
  const responseTypes = await page.evaluate(() =>
    [...["outlookLove","outlookHate","outlookCredit","outlookBlame","outlookAffirm","outlookDeny"].map(k=>signatures["Ethica.Proofs.III."+k]),
      signatures["Ethica.Proofs.III.witnessOutlook"],signatures["Ethica.Proofs.III.residualJoy"]]);
  for (const t of responseTypes) {
    assert.match(t,/Outlook/);
    assert.doesNotMatch(t,/\bshare\b|\bscale\b/);
  }
  for (const t of responseTypes.slice(0,2)) {
    for (const key of ["Fits","follows","resolves","expands"]) assert.ok(t.includes(key),key);
  }
  for (const t of responseTypes.slice(2,4)) {
    for (const key of ["distinguishes","pictured","lost","omitted"]) assert.ok(t.includes(key),key);
  }
  assert.deepEqual(dependencies["3.34"],["1.15","2.10","3.11","3.27","3.30","3.33"]);
  assert.deepEqual(dependencies["3.36"],["2.12","2.18","3.7","3.8","3.15","3.28"]);
  const [reprise,legacy] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.III.recalledScene"],signatures["Ethica.Proofs.III.desireFromRecall"]]);
  for (const term of ["delighted","remembers","first","revives","affirms","usingCues","answers","exactly","noExtra","directed","finite","intends"]) assert.ok(reprise.includes(term),term);
  assert.doesNotMatch(reprise,/reinstate|wanted/);
  assert.match(legacy,/reinstate/);
  assert.deepEqual(dependencies["3.37"],["2.12","3.7","3.8"]);
  assert.deepEqual(dependencies["4.18"],["1.16","1.18","2.12","3.7","3.8"]);
  for (const key of ["3.56","3.57","4.18"]) assert.ok(!dependencies[key].includes("3.37"),key);
  assert.ok(dependencies["4.15"].includes("3.37"));
  const [strength,paired] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.III.recruitmentCount"],signatures["Ethica.Proofs.IV.pairedSteps"]]);
  for (const term of ["engaged","magnitude","fresh","Capacity"]) assert.ok(strength.includes(term),term);
  for (const term of ["engaged","span","separate","work"]) assert.ok(paired.includes(term),term);
  assert.deepEqual(dependencies["3.38"],["2.12","3.7","3.8","3.37"]);
  assert.deepEqual(dependencies["3.43"],["1.15","2.10","2.12","3.27","3.37","3.40","3.41"]);
  assert.deepEqual(dependencies["3.44"],["2.12","3.7","3.8","3.43"]);
  assert.deepEqual(dependencies["4.19"],["1.16","1.18","2.12","3.7","3.8","3.28","4.8"]);
  assert.deepEqual(costs["4.19"],[3,4,0]);
  assert.deepEqual(costs["4.46"].slice(0,2),[16,21]);
  const [imageSource, attribution, identification, tracedAt, thanksAt] = await page.evaluate(() => {
    const name = "Ethica.Proofs.IV.JudgingDesire.Appraisal.";
    return [signatures["Ethica.Proofs.III.ImaginedAffection.involving"],signatures[name+"traced"],
      calls[name+"identify"],calls[name+"traced"],calls["Ethica.Proofs.IV.MutualThanks.Reply.effort"]];
  });
  assert.match(imageSource,/detect : t < n → .*DetectsEarlier/);
  assert.deepEqual(identification,["Ethica.Proofs.III.ImaginedAffection.involving"]);
  assert.match(attribution,/FiniteAnalysis f fun (\w+) => \1 = c\.source a/);
  assert.match(attribution,/Path f\.cause x \(c\.source a\)/);
  assert.ok(tracedAt.includes("Ethica.Proofs.III.ImaginedAffection.recover"));
  assert.ok(thanksAt.includes("Ethica.Proofs.IV.JudgingDesire.Appraisal.traced"));
  assert.deepEqual(dependencies["4.46"],["1.16","1.18","2.12","3.7","3.8","4.37","4.41"]);
  assert.deepEqual(await page.evaluate(() => statements.get("4.46").audit.reports), ["1.26e","1.26a","1.29t","2.7a","3.6w"]);
  const [resentment,overcome,reconciled,generous] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.III.frustratedLove"], signatures["Ethica.Proofs.III.rehearsedReply"],signatures["Ethica.Proofs.III.winningContest"], signatures["Ethica.Proofs.IV.helpfulChoice"]]);
  for (const term of ["pursued","opposed","notices","depletion","outcome","difference","hatred","fresh"]) assert.ok(resentment.includes(term),term);
  assert.match(resentment,/r\.outcome r\.injury ∧\s+∀/);
  for (const term of ["properPart","prevails","reminder","erased","paired","fresh","admissible","usingCues","safe"]) assert.ok(overcome.includes(term),term);
  for (const term of ["directedChange","reaction","distinct","contributes","essential","substitute","relieves"]) assert.ok(reconciled.includes(term),term);
  for (const term of ["protects","reception"]) assert.ok(generous.includes(term),term);
  for (const type of [reconciled,generous]) assert.doesNotMatch(type,/III\.relief/);
  assert.deepEqual(dependencies["3.39"],["1.15","2.10","2.12","3.7","3.8","3.28","3.37"]);
  assert.deepEqual(dependencies["3.42"],["1.15","2.10","2.12","3.11","3.19","3.27","3.30"]);
  for (const id of ["4.71"]) {
    assert.ok(!dependencies[id].includes("3.39"),id);
    assert.ok((await page.evaluate(k=>statements.get(k).audit.reports,id)).includes("3.28m"),id);
    assert.ok(!dependencies[id].includes("3.15"),id);
  }
  const [contest,threat,oldContest] = await page.evaluate(() =>
    ["dilemmaRestraint","Peril.prevention","scaledConflict"].map(k=>signatures["Ethica.Proofs.III."+k]));
  for (const word of ["attitude","tries","alters","fresh","deter","motiveSize","prevails"]) assert.ok(contest.includes(word),word);
  for (const word of ["possible","instead","proceed","begins"]) assert.ok(threat.includes(word),word);
  assert.match(oldContest,/preventable/);
  assert.doesNotMatch(contest,/sensitive|scaledDesire/);
  const [preserved,esteem,gratitude] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.III.lovedOption"],signatures["Ethica.Proofs.III.forecastReturn"],signatures["Ethica.Proofs.III.expectedReward"]]);
  for (const name of ["attitude","EmbedsEvents","noReplacement"]) assert.ok(preserved.includes(name),name);
  for (const name of ["FromLove","comparable","esteem"]) assert.ok(esteem.includes(name),name);
  for (const name of ["motivated","lostTest","survives","sees","Reflects","available","personal"]) assert.ok(gratitude.includes(name),name);
  assert.doesNotMatch(gratitude,/disappointment|restrained|Receipt/);
  assert.deepEqual(dependencies["3.27"],["1.15","2.10","2.12","2.16","2.17"]);
  assert.deepEqual(costs["3.27"],[13,15,1]);
  assert.deepEqual(costs["3.30"],[20,26,1]);
  const [imitation27, credit30, carrier27, traced27, recall27, missed27, emulation27] =
    await page.evaluate(() => ["p27","p30","FellowFeeling.bothBodies","FellowFeeling.tracedBodies",
      "FellowFeelingTests.Recall.copied","FellowFeelingTests.Recall.missed","emulation"]
      .map(n => signatures["Ethica.Proofs.III."+n]));
  for (const sig of [imitation27,credit30,carrier27]) {
    assert.doesNotMatch(sig,/DetectsOmissions|FiniteAnalysis|Path f\.cause/);
    assert.match(sig,/detect : j < n → .*DetectsEarlier/);
  }
  for (const sig of [imitation27,credit30]) {
    assert.match(sig,/cover :\s+j < n →[\s\S]*covered[\s\S]*covered/);
    assert.match(sig,/identify : q = e ∧ f\.needs e x ∨ q = u ∧ d\.event j o\.subject u/);
    assert.doesNotMatch(sig,/partner :/);
    assert.match(sig,/neutral : .*tests k → .*shown f mark u k → ¬inhibit k/);
  }
  assert.match(imitation27,/onCarrier/);
  const [personal,mediated,credit] = await page.evaluate(() =>
    ["FellowFeeling.personIff","ApprovalEffortTests.Mediated.throughFeeling",
      "ApprovalEffortTests.Mediated.appraisal"].map(k=>signatures["Ethica.Proofs.III."+k]));
  assert.match(personal,/presents[\s\S]*↔[\s\S]*f\.needs q x[\s\S]*veto[\s\S]*covered/);
  assert.match(mediated,/Involves[\s\S]*¬.*presents[\s\S]*¬.*IdeaEvents\.input[\s\S]*onCarrier/);
  assert.match(credit,/credits[\s\S]*↔[\s\S]*extra = true[\s\S]*¬.*Path[\s\S]*¬.*knowsLink/);
  for (const [from,to] of [
    ["p27","FellowFeeling.personIff"],["p27","FellowFeeling.single"],["p30","p27"],
    ["ApprovalEffort.Audience.imitation","p27"],["ApprovalEffort.Audience.copy","ApprovalEffort.Audience.imitation"],
    ["ApprovalEffortTests.Mediated.throughFeeling","p27"],["ApprovalEffortTests.Mediated.appraisal","p30"],
    ["ApprovalEffortTests.Mediated.appraisal","SelfAppraisal.linkIff"]
  ]) {
    const used = await page.evaluate(k=>calls["Ethica.Proofs.III."+k],from);
    assert.ok(used.includes("Ethica.Proofs.III."+to),from+" uses "+to);
  }
  assert.match(traced27,/FiniteAnalysis[\s\S]*Path f\.cause/);
  for (const term of [/¬\s*(?:\w+\.)*DetectsOmissions/, /¬\s*(?:\w+\.)*FiniteAnalysis/,
      /¬\s*(?:\w+\.)*Path/, /echoes/, /responds/]) assert.match(recall27,term);
  assert.match(missed27,/¬\s*(?:\w+\.)*DetectsEarlier/);
  assert.match(missed27,/∀ \(stop : Bool → Prop\)/);
  assert.match(emulation27,/v\.subject\.tests a → \(v\.input a ↔ s\.input a\)/);
  assert.deepEqual(dependencies["3.30"],["1.15","2.10","2.12","3.27"]);
  assert.deepEqual(dependencies["3.40"],["1.15","2.10","3.27","3.30"]);
  assert.deepEqual(dependencies["3.41"],dependencies["3.40"]);
  assert.deepEqual(dependencies["3.47"],["1.15","2.10","3.23","3.27"]);
  const [imitation,hostility,warmth,mixed] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.III.imitationDisplay"], signatures["Ethica.Proofs.III.echoOfHatred"],signatures["Ethica.Proofs.III.echoOfLove"], signatures["Ethica.Proofs.III.residualJoy"]]);
  for (const word of ["similar","specific","inhibited"]) assert.ok(imitation.includes(word),word);
  for (const sig of [hostility,warmth]) {
    assert.match(sig,/Rehearsal/);
    assert.match(sig,/withCauses/);
    for (const term of ["unearned","presented","Testimony","alternative"]) assert.ok(sig.includes(term),term);
    assert.doesNotMatch(sig,/\becho\b|traced|between/);
  }
  const quarrel = await page.evaluate(() => signatures["Ethica.Proofs.IV.returnAttack"]);
  assert.match(quarrel,/withCauses/);
  assert.doesNotMatch(quarrel,/alternative|directed|soleSource/);
  for (const word of ["inhibited","onset","remaining","Recollection"]) assert.ok(mixed.includes(word),word);
  for (const word of ["Witnessing","visible","changes","unearned"]) assert.ok(responseTypes[6].includes(word),word);
  const named = await page.evaluate(() => signatures["Ethica.Proofs.III.classifiedSigns"]);
  for (const word of ["paired","masked","robust","CanDoubt"]) assert.ok(named.includes(word),word);
  assert.deepEqual(dependencies["3.48"],[]);
  // The applications use III.27 and III.17 without making their
  // model assumptions premises of the general withdrawal proofs.
  const [images48, redirect48, pain48, joy48, noReplacement48, realize2, focus2, trained2] =
    await page.evaluate(() => ["III.ChangeOfFocus.images","III.ChangeOfFocus.redirect",
      "III.ChangeOfFocusTests.pain","III.ChangeOfFocusTests.joy","III.ChangeOfFocusTests.noReplacement",
      "V.ChangeOfFocus.realization","V.ChangeOfFocus.separate","V.ChangeOfFocusTests.trained"]
      .map(name => calls["Ethica.Proofs."+name]));
  assert.ok(images48.includes("Ethica.Proofs.III.p27"));
  for (const name of ["replaced","ChangeOfFocus.credits","ChangeOfFocus.only"])
    assert.ok(redirect48.includes("Ethica.Proofs.III."+name),name);
  for (const proof of [pain48,joy48])
    assert.ok(proof.includes("Ethica.Proofs.III.ChangeOfFocus.redirect"));
  assert.ok(pain48.includes("Ethica.Proofs.IV.SharedBookingTests.exchange"));
  assert.ok(noReplacement48.includes("Ethica.Proofs.IV.SharedBookingTests.spurious"));
  assert.ok(realize2.includes("Ethica.Proofs.V.p2"));
  for (const name of ["V.ChangeOfFocus.other","V.ChangeOfFocus.realization",
    "III.JointAttachment.ordinaryHate","III.ResemblingAffect.incidentalAttachment"])
    assert.ok(focus2.includes("Ethica.Proofs."+name),name);
  assert.ok(trained2.includes("Ethica.Proofs.III.JointAttachmentTests.simultaneous"));
  assert.ok(trained2.includes("Ethica.Proofs.V.ChangeOfFocus.separate"));
  assert.deepEqual(dependencies["3.49"],["3.48"]);
  assert.deepEqual(dependencies["3.50"],["3.15","3.18"]);
  assert.deepEqual(dependencies["3.51"],["1.15","2.10","2.12","2.16","2.17"]);
  assert.deepEqual(dependencies["3.52"],["2.17","2.18"]);
  assert.deepEqual(dependencies["4.47"],["2.12"]);
  assert.deepEqual(dependencies["3.53"],["1.15","2.12","3.11"]);
  for (const id of ["3.53","3.58"]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    assert.equal((sig.match(/\bI\.Frame\b/g)||[]).length,1);
    assert.equal((sig.match(/\bI\.CausalAccount\b/g)||[]).length,1);
    assert.doesNotMatch(sig,/EnjoyingPower\.Panel|Regeneration\.|BodyEvidence|Interrupt/);
    if (id === "3.53") assert.doesNotMatch(sig,/CompleteAt|Form\.aware/);
  }
  for (const [from,to] of [
    ["II.p23","II.Form.atEvent"],["III.p53","III.ActiveJoy.selfOfContribution"],
    ["III.ActiveJoy.selfOfContribution","II.Certainty.reflectionIff"],
    ["III.p53","III.PowerVariation.helped"],["III.p58","III.p53"],
    ["III.p58","II.Form.awareAtSource"],["II.Form.awareAtSource","II.ReflectiveOrder.reflectAlong"],
    ["III.p58","III.ActiveJoy.consciousBoth"],
    ["III.EnjoyingPowerTests.Hidden.separation","III.ActiveJoy.selfOfContribution"],
    ["III.EnjoyingPowerTests.SameBody.responses","III.p53"],
    ["III.EnjoyingPowerTests.SameBody.alternative","III.p53"],
    ["III.Withdrawal.regress","III.Withdrawal.findSwitch"],
    ["III.Withdrawal.regress","III.EssentialInputs.indispensable"],
    ["III.Withdrawal.trace.boundary","III.crossing"],
    ["III.Withdrawal.withdrawal","III.Withdrawal.sufficesIff"],
    ["III.Withdrawal.traceWithdrawal","III.Withdrawal.regress"],
    ["III.Withdrawal.familiesByFailures","III.Withdrawal.retainedInput"],
    ["III.Withdrawal.twoSwitches","III.Withdrawal.findSwitch"],
    ["III.WithdrawalCausesTests.boundaryChoice","III.Withdrawal.trace.outside"],
    ["III.WithdrawalCausesTests.veto","III.Withdrawal.twoSwitches"],
    ["IV.EvilKnowledge.missed","III.Withdrawal.retainedInput"],
    ["III.Withdrawal.reversal","III.Withdrawal.sufficesIff"],
    ["III.WithdrawalTests.insufficient","III.WithdrawalTests.activeLoss"],
    ["III.WithdrawalTests.activeReturn","III.Withdrawal.reversal"],
    ["III.WithdrawalTests.jointGain","III.ActiveJoyTests.bothActive"],
    ["III.ActiveJoyTests.bothActive","III.p58"]
  ]) {
    const used = await page.evaluate(k => calls["Ethica.Proofs."+k],from);
    assert.ok(used.includes("Ethica.Proofs."+to),from+" uses "+to);
  }
  assert.deepEqual(dependencies["3.54"],["3.7","3.8","3.9"]);
  assert.deepEqual(dependencies["3.55"],["2.12","3.7","3.8"]);
  assert.deepEqual(dependencies["3.58"],["1.16","1.18","2.12","3.7","3.8","3.53"]);
  assert.deepEqual(dependencies["4.53"],["1.16","1.18","1.34"]);
  const [selfView,plan,impeded] = await page.evaluate(() =>
    ["reflectiveGain","plannedImage","lostDistinction"].map(k => signatures["Ethica.Proofs.III."+k]));
  for (const term of ["SelfKnowledge","occurs","moreLearned"]) assert.ok(selfView.includes(term), term);
  for (const term of ["affirms","needsPower","entails","Motivated"]) assert.ok(plan.includes(term),term);
  for (const term of ["mentions","entails","growth"]) assert.ok(impeded.includes(term),term);
  assert.doesNotMatch(impeded,/positive|Determines/);
  const span = await page.evaluate(() => signatures["Ethica.Proofs.III.immediateAttention"]);
  for (const term of ["companion","familiar","novel","dwell"]) assert.ok(span.includes(term), term);
  assert.deepEqual(dependencies["5.5"],["3.48"]);
  assert.deepEqual(dependencies["5.6"],["1.16","1.18","1.21","1.22","1.34","5.5"]);
  for (const id of ["4.37","5.26"]) assert.ok(!dependencies[id].includes("3.49"));
  assert.deepEqual(dependencies["4.55"],[]);
  assert.deepEqual(dependencies["4.56"],["1.16","1.18","1.34","4.55"]);
  assert.deepEqual(dependencies["4.57"],["1.15","2.10","2.16"]);
  assert.deepEqual(dependencies["4.2"], ["1.15","1.16","1.18"]);
  assert.deepEqual(dependencies["2.34"], ["2.32"]);
  assert.deepEqual(dependencies["2.35"], ["2.33"]);
  assert.deepEqual(dependencies["4.1"], ["1.18","1.21","1.22","2.32","2.33","3.4"]);
  assert.deepEqual(dependencies["2.40"],[]);
  assert.deepEqual(dependencies["2.41"],["1.16","1.18","2.10","2.32","2.33"]);
  assert.deepEqual(dependencies["2.42"],["1.16","1.18","2.10","2.32"]);
  assert.deepEqual(dependencies["2.43"],["1.16","1.18","2.10","2.21","2.32"]);
  assert.deepEqual(dependencies["2.44"],["1.16","1.18","2.10","2.32"]);
  assert.deepEqual(dependencies["2.48"],["1.7","1.15","1.16","1.18","1.21","1.22","1.23","1.24","2.10"]);
  assert.deepEqual(dependencies["2.49"],["1.15"]);
  assert.deepEqual(costs["2.49"],[5,7,1]);
  for (const lemma of ["2.10d","2.49a","2.49u"]) {
    assert.deepEqual(Object.keys(reportPaths).filter(k => reportPaths[k].includes(lemma)),["2.49"],lemma);
  }
  assert.deepEqual(reportPaths["2.48"],["1.24d","1.26e","1.26a","1.28o","1.29t","1.31c","1.31g","1.32h","2.11o","2.48a"]);
  assert.deepEqual(Object.keys(reportPaths).filter(k => reportPaths[k].includes("2.48a")),["2.48","2.49"]);
  const [will,act] = await page.evaluate(() => ["2.48","2.49"].map(k=>signatures[statements.get(k).audit.primary]));
  for (const word of ["First","FreeCause","ConstrainedBy","Link","Situated","OriginOn","ancestry","ActingAt","Determines","event"]) assert.ok(will.includes(word),word);
  for (const word of ["Deliberation","Constitutive","ParallelContent","Stages","tested","subjectIdeas","IndividuatesActs ↔"]) assert.ok(act.includes(word),word);
  assert.doesNotMatch(act,/Coherent|Extensional|Suspension/);
  const [answers,identityCost] = await page.evaluate(() =>
    ["ideaAnswers","identityCost"].map(k => signatures["Ethica.Proofs.II.Acts." + k]));
  assert.doesNotMatch(answers,/IndividuatesActs|Coherent|Stages|ParallelContent/);
  for (const lemma of [answers,identityCost]) {
    for (const name of ["DistinctPasts","FiniteAnalysis","tested","RequiresIdea","Decides"])
      assert.ok(lemma.includes(name),name);
  }
  assert.match(identityCost,/IndividuatesActs ↔/);
  const replay = await page.evaluate(() => signatures["Ethica.Proofs.II.VolitionKnowledge.reciprocalIff"]);
  for (const proof of [act,replay]) {
    assert.match(proof,/requiresSubject/);
    assert.doesNotMatch(proof,/Operation|DatedLaws|ActCauses|Situated|OriginOn|ActingAt/);
  }
  const [kinds,verdict] = await page.evaluate(() =>
    ["2.41","2.42"].map(k=>signatures[statements.get(k).audit.primary]));
  for (const word of ["Origin","excluded","decisive","mistaken","missing"]) assert.ok(kinds.includes(word),word);
  for (const word of ["Origin","mistaken","distinguishesAt"]) assert.ok(verdict.includes(word),word);
  assert.doesNotMatch(kinds + verdict,/Adequate|II\.Judgment|DecidableEq/);
  for (const [id, terms] of [
    ["2.40",["adequate","consequence","Nonempty","premises"]],
    ["2.43",["Display","aware","Certain","ModeWithGap","Dating"]],
    ["2.44",["Origin","required","Determines","Follows"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),term);
    assert.doesNotMatch(sig,/GroundedAt|Warrant/);
  }
  for (const k of ["2.38","5.3","5.28","5.42"]) {
    for (const pred of ["2.34","2.35"]) assert.ok(!dependencies[k].includes(pred),k + " uses the report lemma only");
  }
  const errorUsers = [
    "4.51","4.52","4.53","4.54","4.56","4.57","4.58","4.59",
    "4.60","4.61","4.62","4.63","4.64","4.65","4.67","4.68","4.71","4.72","5.3","5.4","5.6","5.10","5.12","5.14",
    "5.17","5.18","5.20","5.25","5.27","5.28","5.31","5.32","5.33","5.35","5.36","5.37","5.38",
    "5.39","5.40","5.41","5.42"
  ];
  const reportUsers = lemma => Object.keys(reportPaths).filter(key => reportPaths[key].includes(lemma));
  assert.deepEqual(reportUsers("5.21r"),[]);
  assert.deepEqual(costs["5.22"],[2,4,1]);
  assert.deepEqual(reportUsers("2.6r"),["2.45","3.2","4.29","4.30"]);
  assert.deepEqual(reportUsers("2.5r"),[]);
  assert.deepEqual(reportUsers("2.8e"),["2.9","2.11","2.13","2.14","2.15","2.19","2.20","2.24","2.28","2.29","2.45","3.2","3.3","5.23"]);
  assert.deepEqual(dependencies["2.8"],["1.15","1.19","2.3","2.6"]);
  assert.deepEqual(costs["2.8"],[11,16,1]);
  assert.deepEqual(reportPaths["2.8"],[]);
  assert.equal(layers["II.8"],"Unified Core");
  for (const key of reportUsers("2.8e")) assert.ok(!dependencies[key].includes("2.8"),key);
  assert.deepEqual(reportUsers("2.7a"),["2.32","2.49","3.28","3.38","4.9","4.17","4.45","4.46","4.58","4.71","5.1","5.17","5.20","5.41"]);
  assert.deepEqual(dependencies["2.7"],["1.6","1.15"]);
  assert.deepEqual(costs["2.7"],[4,6,1]);
  assert.deepEqual(reportPaths["2.7"],[]);
  assert.equal(layers["II.7"],"Epistemic/Signal Model");
  assert.equal(layers["II.7 (analysis)"],"Unified Core");
  for (const label of ["names","identity","converse","biconditional","acts"])
    assert.equal(layers["II.7 ("+label+")"],"Epistemic/Signal Model",label);
  const [modeCost,withA4,fullA4] = await page.evaluate(() =>
    ["ModeIdentity.cost","MutualA4.contents","MutualA4.acts"].map(n=>signatures["Ethica.Proofs.II."+n]));
  for (const word of ["Reading","Parallel","↔","CausalReading"]) assert.ok(modeCost.includes(word),word);
  for (const word of ["MutualA4","Parallel","FiniteAnalysis"]) assert.ok(withA4.includes(word),word);
  assert.doesNotMatch(withA4,/SameTests|Effective/);
  assert.match(fullA4,/SameTests/);
  assert.match(fullA4,/Effective/);
  for (const key of reportUsers("2.7a")) assert.ok(!dependencies[key].includes("2.7"),key);
  assert.deepEqual(reportUsers("2.3c"),["5.22","5.35"]);
  assert.deepEqual(reportUsers("5.22p"),["5.22"]);
  assert.deepEqual(reportUsers("1.33h"),["5.22"]);
  assert.deepEqual(reportPaths["5.22"],["1.25l","1.26e","1.26a","1.29t","1.33h","1.35a","2.3c","5.22p"]);
  const [prescription, bodyIdea] = await page.evaluate(() =>
    ["ideaPrescription","p22"].map(name => signatures["Ethica.Proofs.V."+name]));
  assert.doesNotMatch(prescription,/Dynamics|Embodiment|Mind/);
  assert.doesNotMatch(bodyIdea,/Embodiment|Mind/);
  assert.match(bodyIdea,/Exercise/);
  assert.deepEqual(reportUsers("5.23d"),["5.23","5.31","5.39"]);
  assert.deepEqual(reportUsers("5.23p"),["5.23","5.29"]);
  assert.deepEqual(reportUsers("5.23s"),["5.23","5.31","5.36","5.39","5.42"]);
  assert.deepEqual(dependencies["5.34"],["5.21"]);
  assert.deepEqual(reportPaths["5.34"],[]);
  for (const id of reportUsers("5.23d")) assert.ok(dependencies[id].includes("5.21"));
  for (const id of ["5.29","5.36","5.42"]) {
    assert.ok(!dependencies[id].includes("5.21") && !dependencies[id].includes("5.23"),id);
  }
  assert.deepEqual(reportUsers("2.40a"),["2.41","2.42","2.44","4.27"]);
  assert.deepEqual(reportPaths["2.40"],[]);
  assert.equal(await page.evaluate(()=>statements.get("2.40").audit.status),"derived");
  const priorAnswer = await page.evaluate(()=>signatures["Ethica.Proofs.II.answerFromPremises"]);
  for (const word of ["follows","covered","First","decisive"]) assert.ok(priorAnswer.includes(word),word);
  assert.deepEqual(reportPaths["4.45"],["1.26e","1.26a","1.29t","1.36o","2.7a","2.11o","2.13o","3.6w","3.6r"]);
  assert.deepEqual(reportUsers("4.45m"),[]);
  assert.deepEqual(reportPaths["4.46"],["1.26e","1.26a","1.29t","2.7a","3.6w"]);
  assert.deepEqual(reportUsers("4.46c"),["5.41"]);
  assert.deepEqual(reportPaths["4.47"],[]);
  assert.deepEqual(reportUsers("4.47a"),["5.38"]);
  assert.deepEqual(reportPaths["4.48"],["1.26e","1.26a","1.29t","2.39r","2.43r"]);
  assert.deepEqual(reportUsers("4.48e"),["4.54"]);
  assert.deepEqual(reportPaths["4.49"],["2.11o","2.12r","2.13r","2.14r","2.39r","2.43r","3.6w","3.6r","3.11p"]);
  assert.deepEqual(reportUsers("4.49t"),[]);
  assert.deepEqual(reportPaths["4.41"],[]);
  assert.deepEqual(reportUsers("4.41s"),["4.50","5.38","5.41"]);
  assert.deepEqual(reportPaths["4.42"],[]);
  assert.deepEqual(reportUsers("4.42m"),[]);
  assert.deepEqual(reportPaths["4.43"],["3.6w"]);
  assert.deepEqual(reportUsers("4.43d"),[]);
  assert.deepEqual(reportPaths["4.44"],["3.6w"]);
  assert.deepEqual(reportUsers("4.44m"),[]);
  assert.deepEqual(reportPaths["4.37"],[]);
  assert.deepEqual(reportUsers("4.37e"),["4.58","5.20","5.41"]);
  assert.deepEqual(reportPaths["4.38"],["2.14t"]);
  assert.deepEqual(reportUsers("4.38r"),["5.39"]);
  assert.deepEqual(reportPaths["4.39"],[]);
  assert.deepEqual(reportUsers("4.39s"),[]);
  assert.deepEqual(reportPaths["4.40"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.40j"),["4.73"]);
  assert.deepEqual(dependencies["4.31"],[]);
  assert.deepEqual(dependencies["4.35"],["2.41","4.31"]);
  const [agreement31,reason35] = await page.evaluate(() =>
    ["4.31","4.35"].map(id => signatures[statements.get(id).audit.primary]));
  assert.match(agreement31,/I\.A4/);
  assert.doesNotMatch(agreement31,/Ground/);
  assert.doesNotMatch(agreement31 + reason35,/Production|LiveAt/);
  assert.deepEqual(reportPaths["4.31"],["3.4r","3.6r"]);
  assert.deepEqual(reportUsers("4.31s"),[]);
  assert.deepEqual(reportPaths["4.32"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.32j"),["4.71"]);
  assert.deepEqual(reportPaths["4.33"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("4.33e"),[]);
  const [oneScene,roles,bothScenes] = await page.evaluate(() =>
    ["noPerspective","actionFrame","noActionParticipants"]
      .map(name => calls["Ethica.Proofs.IV.OpposedRivalsTests."+name]));
  assert.ok(oneScene.includes("Ethica.Proofs.III.ApprovalEffort.Audience.impactInputs"));
  assert.ok(oneScene.includes("Ethica.Proofs.III.ApprovalEffortTests.binary"));
  assert.ok(roles.includes("Ethica.Proofs.IV.OpposedRivalsTests.roles"));
  assert.ok(bothScenes.includes("Ethica.Proofs.IV.Participants.mutual"));
  assert.ok(bothScenes.includes("Ethica.Proofs.IV.OpposedRivalsTests.actionFrame"));
  const [example,exclusion,observers,booking] = await page.evaluate(() =>
    ["IV.OpposedRivalsTests.distinctTests","IV.OpposedRivalsTests.noIndirectReturn",
      "IV.OpposedRivalsTests.noIndirectObservers","III.ApprovalEffortTests.Mediated.noBooking"]
      .map(name=>calls["Ethica.Proofs."+name]));
  for (const used of ["IV.indirectOfContact","IV.encounterRequirements","III.ApprovalEffortTests.binary",
    "III.ApprovalEffortTests.Mediated.other","III.ApprovalEffortTests.Mediated.impact"])
    assert.ok(example.includes("Ethica.Proofs."+used),used);
  for (const test of ["actionIndirect","audienceIndirect"])
    assert.ok(exclusion.includes("Ethica.Proofs.IV.OpposedRivalsTests."+test));
  assert.ok(observers.includes("Ethica.Proofs.IV.OpposedRivalsTests.noIndirectReturn"));
  assert.ok(booking.includes("Ethica.Proofs.III.ApprovalEffortTests.Mediated.onlyContact"));
  const [fullExchange, settings34, lostInput, reciprocal34] = await page.evaluate(() =>
    ["exchange","opposedSettings","interrupted","reciprocal"]
      .map(name => calls["Ethica.Proofs.IV.SharedBookingTests."+name]));
  // The joint example must exercise the indexed proposition itself.
  assert.ok(fullExchange.includes("Ethica.Proofs.IV.p34"));
  const shared34 = "Ethica.Proofs.IV.SharedBookingTests.";
  const [rivals34, witness34, calibrated34, difference34] = await page.evaluate(() =>
    ["p34","OpposedRivals.Receipt.witnessIff","SharedBookingTests.calibrated","SharedBookingTests.difference"]
      .map(name => calls["Ethica.Proofs.IV."+name]));
  const receipt34 = "Ethica.Proofs.IV.OpposedRivals.Receipt.";
  for (const key of ["responseIff","witnessIff"])
    assert.ok(rivals34.includes(receipt34+key),key);
  assert.ok(rivals34.includes("Ethica.Proofs.IV.exchangeOfReports"));
  assert.ok(!rivals34.includes("Ethica.Proofs.IV.OpposedRivals.Message.loss"));
  assert.ok(witness34.includes("Ethica.Proofs.II.p16"));
  assert.ok(calibrated34.includes(shared34+"switchAt"));
  assert.ok(!calibrated34.includes(shared34+"sign"));
  assert.ok(difference34.includes(shared34+"detected"));
  assert.ok(difference34.includes(receipt34+"supplierIff"));
  const [stop34, tracking34] = await page.evaluate(() =>
    ["noContinuation","trackingWithoutPath"].map(name => calls["Ethica.Proofs.IV.SharedBookingTests."+name]));
  assert.ok(stop34.includes("Ethica.Proofs.II.byAnalysis"));
  assert.ok(tracking34.includes(shared34+"noContinuation"));
  assert.ok(tracking34.includes(receipt34+"responseIff"));
  const attribution34 = "Ethica.Proofs.IV.OpposedRivals.";
  const [hearing34, changed34, return34] = await page.evaluate(() =>
    ["OpposedRivals.hearing","SharedBookingTests.changedAttribution","OpposedRivals.returnIff"]
      .map(name => calls["Ethica.Proofs.IV."+name]));
  assert.ok(rivals34.includes(attribution34+"hearing"));
  for (const key of ["required","unearned"])
    assert.ok(hearing34.includes(attribution34+key),key);
  for (const key of ["exchange","heard","withoutPaul","spurious"])
    assert.ok(changed34.includes(shared34+key),key);
  for (const proof of [changed34,return34])
    assert.ok(proof.includes("Ethica.Proofs.III.ReciprocatedHatred.Reading.exactTest"));
  for (const key of ["people","calibrated","withoutPaul","priorSpared","compared","available"])
    assert.ok(fullExchange.includes(shared34+key),key);
  for (const key of ["exchange","interrupted"])
    assert.ok(settings34.includes(shared34+key),key);
  assert.ok(lostInput.includes("Ethica.Proofs.III.PowerVariation.isolate"));
  assert.ok(lostInput.includes("Ethica.Proofs.III.Withdrawal.replayIff"));
  assert.ok(reciprocal34.includes("Ethica.Proofs.IV.Participants.mutual"));
  const [limits34, split34, decline59] = await page.evaluate(() =>
    ["IV.SharedBookingTests.limits","IV.SharedBookingTests.separation","III.ActiveLimit.declined"]
      .map(name => calls["Ethica.Proofs."+name]));
  for (const key of ["exchange","limits"])
    assert.ok(split34.includes(shared34+key),key);
  for (const key of ["IV.OpposedRivals.passive","III.ActiveLimit.failedAnswer",
    "III.ActiveJoy.exactView","IV.CounteringAffect.excludes"])
    assert.ok(limits34.includes("Ethica.Proofs."+key),key);
  assert.ok(decline59.includes("Ethica.Proofs.III.ActiveLimit.failedAnswer"));
  assert.deepEqual(reportPaths["4.34"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("4.34a"),[]);
  assert.deepEqual(reportPaths["4.35"],[]);
  assert.deepEqual(reportUsers("4.35t"),["4.71"]);
  assert.deepEqual(reportPaths["4.36"],["1.36o","2.11o","2.13o"]);
  assert.deepEqual(reportUsers("4.36s"),["5.20"]);
  assert.deepEqual(reportPaths["4.25"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("4.25p"),["4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12","5.20","5.25","5.38","5.40","5.41","5.42"]);
  assert.deepEqual(reportPaths["4.26"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.26q"),["4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12","5.20","5.25","5.38","5.40","5.41","5.42"]);
  assert.deepEqual(reportPaths["4.27"],["1.25s","1.26e","1.26a","1.29t","2.11o","2.34j","2.38r","2.39r","2.40r","2.40a"]);
  assert.deepEqual(reportUsers("4.27c"),[]);
  assert.deepEqual(reportPaths["4.28"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.28p"),["5.20","5.25","5.41"]);
  assert.deepEqual(reportPaths["4.29"],["1.26e","1.26a","1.29t","2.6r","3.6w"]);
  assert.deepEqual(reportUsers("4.29c"),[]);
  assert.deepEqual(reportPaths["4.30"],["1.26e","1.26a","1.29t","2.6r","3.6w"]);
  assert.deepEqual(reportUsers("4.30l"),["5.10"]);
  assert.deepEqual(reportPaths["4.19"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.19d"),["4.58","5.20","5.41"]);
  assert.deepEqual(reportPaths["4.20"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.20m"),[]);
  assert.deepEqual(reportPaths["4.21"],["3.6w"]);
  assert.deepEqual(reportUsers("4.21p"),[]);
  assert.deepEqual(reportPaths["4.22"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.22p"),["4.56","4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12","5.20","5.25","5.38","5.40","5.41","5.42"]);
  assert.deepEqual(reportPaths["4.23"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.23e"),[]);
  assert.deepEqual(reportPaths["4.24"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.24r"),["4.56","4.59","5.41"]);
  assert.deepEqual(reportPaths["4.13"],[]);
  assert.deepEqual(reportUsers("4.13s"),[]);
  assert.deepEqual(reportPaths["4.14"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("4.14i"),["5.42"]);
  assert.deepEqual(reportPaths["4.15"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("4.15s"),[]);
  assert.deepEqual(reportPaths["4.16"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("4.16d"),[]);
  assert.deepEqual(reportPaths["4.17"],["1.26e","1.26a","1.29t","2.7a","3.6w"]);
  assert.deepEqual(reportUsers("4.17r"),[]);
  assert.deepEqual(reportPaths["4.18"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("4.18p"),[]);
  assert.deepEqual(reportPaths["4.7"],["3.6w"]);
  assert.deepEqual(reportUsers("4.7i"),["4.69","5.42"]);
  assert.deepEqual(reportPaths["4.8"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("4.8j"),["4.58","4.64","5.20","5.41"]);
  assert.deepEqual(reportPaths["4.9"],["2.7a","3.6w"]);
  assert.deepEqual(reportUsers("4.9s"),[]);
  assert.deepEqual(reportPaths["4.10"],["3.6w"]);
  assert.deepEqual(reportUsers("4.10s"),[]);
  assert.deepEqual(reportPaths["4.11"],[]);
  assert.deepEqual(reportUsers("4.11r"),["5.5","5.6"]);
  assert.deepEqual(reportPaths["4.12"],[]);
  assert.deepEqual(reportUsers("4.12r"),[]);
  assert.deepEqual(reportPaths["4.1"],["1.26e","1.28o","2.35j"]);
  assert.deepEqual(reportUsers("4.1e"),[]);
  assert.deepEqual(reportPaths["4.2"],["1.26e","1.26a","1.29t"]);
  assert.deepEqual(reportUsers("4.2i"),[]);
  assert.deepEqual(reportPaths["4.4"],["1.24d","1.26e","1.26a","1.29t","4.4e"]);
  assert.deepEqual(reportUsers("4.4e"),["4.4"]);
  assert.deepEqual(reportUsers("4.4r"),[]);
  assert.deepEqual(reportPaths["4.5"],["3.6w"]);
  assert.deepEqual(reportUsers("4.5c"),[]);
  assert.deepEqual(reportPaths["4.6"],[]);
  assert.deepEqual(reportUsers("4.6m"),[]);
  assert.deepEqual(reportPaths["3.54"],[]);
  assert.deepEqual(reportUsers("3.54i"),["4.53"]);
  assert.deepEqual(reportPaths["3.55"],["3.6w"]);
  assert.deepEqual(reportUsers("3.55d"),["4.53"]);
  assert.deepEqual(reportPaths["3.56"],[]);
  assert.deepEqual(reportUsers("3.56g"),[]);
  assert.deepEqual(reportPaths["3.57"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("3.57r"),[]);
  assert.deepEqual(reportPaths["3.58"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("3.58j"),[]);
  assert.deepEqual(reportPaths["3.59"],["1.26e","1.26a","1.29t","3.6w"]);
  assert.deepEqual(reportUsers("3.59d"),["4.53","4.63","5.18","5.42"]);
  assert.deepEqual(reportPaths["3.49"],[]);
  assert.deepEqual(reportUsers("3.49a"),["5.5"]);
  assert.deepEqual(reportPaths["3.50"],[]);
  assert.deepEqual(reportUsers("3.50f"),["5.38"]);
  assert.deepEqual(reportPaths["3.51"],["2.11o","2.12r","2.13r","2.14r","2.14t","3.11p"]);
  assert.deepEqual(reportUsers("3.51v"),[]);
  assert.deepEqual(reportPaths["3.52"],[]);
  assert.deepEqual(reportUsers("3.52i"),[]);
  assert.deepEqual(reportPaths["3.53"],[]);
  assert.deepEqual(reportUsers("3.53r"),["5.15","5.20"]);
  assert.deepEqual(reportPaths["3.43"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.43r"),["5.41"]);
  assert.deepEqual(reportPaths["3.44"],["3.6w"]);
  assert.deepEqual(reportUsers("3.44w"),["5.41"]);
  assert.deepEqual(reportPaths["3.45"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.45o"),[]);
  assert.deepEqual(reportPaths["3.46"],[]);
  assert.deepEqual(reportUsers("3.46c"),[]);
  assert.deepEqual(reportPaths["3.47"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.47o"),[]);
  assert.deepEqual(reportPaths["3.37"],["3.6w"]);
  assert.deepEqual(reportUsers("3.37r"),["5.41"]);
  assert.deepEqual(reportPaths["3.38"],["2.7a","3.6w"]);
  assert.deepEqual(reportUsers("3.38f"),[]);
  assert.deepEqual(reportPaths["3.39"],["2.11o","2.12r","2.13r","2.14r","3.6w","3.11p"]);
  assert.deepEqual(reportUsers("3.39d"),[]);
  assert.deepEqual(reportPaths["3.40"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.40e"),["5.41"]);
  assert.deepEqual(reportPaths["3.41"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.41e"),["4.71","5.41"]);
  assert.deepEqual(reportPaths["3.42"],["2.11o","2.12r","2.13r","2.14r","3.11p","3.34r"]);
  assert.deepEqual(reportUsers("3.42n"),[]);
  assert.deepEqual(reportPaths["3.35"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.35b"),[]);
  assert.deepEqual(reportPaths["3.36"],["3.6w"]);
  assert.deepEqual(reportUsers("3.36r"),[]);
  assert.deepEqual(reportPaths["3.31"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.31b"),["5.20"]);
  assert.deepEqual(reportPaths["3.32"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.32f"),[]);
  assert.deepEqual(reportPaths["3.33"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.33f"),[]);
  assert.deepEqual(reportPaths["3.34"],["2.11o","2.12r","2.13r","2.14r","3.11p","3.34r"]);
  assert.deepEqual(reportUsers("3.34f"),[]);
  assert.deepEqual(reportPaths["3.28"],["2.7a","2.11o","3.6w","3.6r"]);
  assert.deepEqual(reportUsers("3.28m"),["4.58","4.71","5.20","5.41"]);
  assert.deepEqual(reportPaths["3.29"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.29r"),["5.41"]);
  assert.deepEqual(reportPaths["3.30"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.30r"),["4.58","5.41"]);
  assert.deepEqual(reportPaths["3.25"],["3.6w","3.6r"]);
  assert.deepEqual(reportUsers("3.25o"),[]);
  assert.deepEqual(reportPaths["3.26"],["3.6w","3.6r","3.13q"]);
  assert.deepEqual(reportUsers("3.26o"),["5.41"]);
  assert.deepEqual(reportPaths["3.27"],["2.11o","2.12r","2.13r","2.14r","3.11p"]);
  assert.deepEqual(reportUsers("3.27d"),["4.58","4.71","5.20","5.41"]);
  assert.deepEqual(reportPaths["3.21"],[]);
  assert.deepEqual(reportUsers("3.21o"),[]);
  assert.deepEqual(reportPaths["3.22"],[]);
  assert.deepEqual(reportUsers("3.22o"),[]);
  assert.deepEqual(reportPaths["3.23"],["3.20r"]);
  assert.deepEqual(reportUsers("3.23o"),["5.41"]);
  assert.deepEqual(reportPaths["3.24"],[]);
  assert.deepEqual(reportUsers("3.24o"),[]);
  for (const [id, terms] of [
    ["3.43",["properPart","fresh","serves","attachment","wants"]],
    ["3.49",["attachment","compelled","properPart","strength"]],
    ["3.54",["First","affirms","striving","pursuit"]],
    ["4.45",["forecast","offered","question"]],
    ["4.46",["love","command","makesDifference","common"]],
    ["4.47",["Settled","withoutLoss","consider","available"]],
    ["4.48",["favours","wrong","Guided","signal"]],
    ["4.49",["credit","revise","resistance","lift"]],
    ["4.41",["improves","worsens","moreWays"]],
    ["4.42",["matchesAt","rise","excess","increase"]],
    ["4.43",["force","menu","readyFor","increase"]],
    ["4.44",["love","leavesOut","wants","striving"]],
    ["4.37",["Reason","Starts","command","teaches","reaches"]],
    ["4.38",["separates","receives","increase","moreWays"]],
    ["4.39",["Ratio","covers","repertoire","increase"]],
    ["4.40",["audible","Reach","matchOn","play","without","danger"]],
    ["4.31",["overlap","helps","attack"]],
    ["4.32",["passion","agree","supports","clear"]],
    ["4.33",["Interference","passive","event","initial"]],
    ["4.34",["Participants","Receipt","witnessed","encounter","omission","independent","fromContact","unearned","people.address","Response","Begins","joint","scarce","revenge","Compatible"]],
    ["4.35",["common","better","organized"]],
    ["4.36",["enjoy","matchOn","indispensable","greatest"]],
    ["4.25",["route","indefinite","decisive","striving","Readout"]],
    ["4.26",["verdict","indefinite","without","effort","Reason"]],
    ["4.27",["danger","stock","effort","value","verdict"]],
    ["4.28",["greatest","stock","useful","lost","blocked"]],
    ["4.29",["shares","express","inherits","reflected","control"]],
    ["4.30",["Compatible","budget","fits","load","exerts","felt"]],
    ["4.19",["Appraisal","reflected","Ready","Starts","command"]],
    ["4.20",["effort","controls","RecordsLife","Loss","returnsOn"]],
    ["4.21",["simultaneous","agrees","excellent","forecast","seeks"]],
    ["4.22",["Earlier","striving","same","controls","returnsOn"]],
    ["4.23",["covers","byNature","produces","visible","passion"]],
    ["4.24",["byNature","uniform","guides","indefinite","Reason"]],
    ["4.13",["Study","description","Pictured","contingent","tracks"]],
    ["4.14",["byTest","truth","checked","certain","thoughts"]],
    ["4.15",["freshInput","deploys","reflected","joint","extinguished","crowds"]],
    ["4.16",["easier","Pleasure","offset","responsive","blocks"]],
    ["4.17",["Cases","credited","contingent","conflict","demand"]],
    ["4.18",["restore","ready","keep","moreWays"]],
    ["4.7",["Contest","checked","stays","calls","thoughts"]],
    ["4.8",["control","certain","felt","CompleteAt","BodyEvidence"]],
    ["4.9",["credited","Reports","retained","appears","tracks"]],
    ["4.10",["Pair","reads","distance","exposed"]],
    ["4.11",["Study","fixedRule","necessary","openCase","separates"]],
    ["4.12",["possible","gone","evokes","quiet","contingent"]],
    ["4.1",["Fit","mistaken","Positive","removes","truth"]],
    ["4.2",["Covered","Enters","passion","First","Involves"]],
    ["4.3",["Ascent","Destructive"]],
    ["4.4",["Power","feeds","Loss","Link","alone"]],
    ["4.5",["force","mine","others","contrastAt","course"]],
    ["4.6",["Series","dominates","possible","pools"]],
    ["3.55",["inability","engaged","noNew","calls","moreWays"]],
    ["3.56",["Survey","Matching","change","nature","background"]],
    ["3.57",["Person","distance","directed","desire","initial"]],
    ["3.58",["joint","knowsAgain","freshInput","readable","conscious","CompleteAt","aware"]],
    ["3.59",["active","alternatives","family","refers"]],
    ["3.50",["Prospects","Incidental","decisiveSign","Settled"]],
    ["3.51",["Interference","Fits","standing","contact","reply"]],
    ["3.52",["familiar","priority","dwell","novel"]],
    ["3.53",["knowsSelf","knowsAgain","affirmed","reads","preserve","bypass","ready","moreWays","Path"]],
    ["3.44",["Experiment","credit","scale","love","hate"]],
    ["3.45",["ReplayEvidence","ExclusionEvidence","Graded","sadness","unearned","hate","love"]],
    ["3.46",["Learning","Accurate"]],
    ["3.47",["copied","start","finish","pain","Graded"]],
    ["3.37",["fresh","wants","calls","extendsPower"]],
    ["3.38",["wants","love","hate","scale","calls"]],
    ["3.39",["Starts","affects","unsettled","necessary","fresh","stands"]],
    ["3.40",["unearned","refines","covers","hate","avoids"]],
    ["3.41",["unearned","refines","covers","love","seeks"]],
    ["3.42",["Deed","glory","excludesJoy","decisive"]],
    ["3.35",["reinforcement","precedence","anger","crosses","depends","imaged"]],
    ["3.36",["Begins","wants","coupled","together","requires"]],
    ["3.31",["Audience","firmer","independent","attachment","identifies"]],
    ["3.32",["Comparison","joint","Begins","identifies"]],
    ["3.33",["Replayable","attends","seeksReturn"]],
    ["3.34",["comparable","pleased","glory","moreWays"]],
    ["3.28",["Occasion","aim","feels","Begins","Ready"]],
    ["3.29",["Audience","tracks","bypass","Begins"]],
    ["3.30",["owns","predicts","credits","omitAct"]],
    ["3.21",["pursuit","Graded","exercised","Comparisons"]],
    ["3.25",["Occasion","aim","feels","aligns","depicts"]],
    ["3.26",["supports","Graded","Request","Attempt","hate"]],
    ["3.27",["Constitution","presents","echoes","received","separate"]],
    ["3.22",["Graded","exercised","depicts","legible"]],
    ["3.23",["Attempt","hate","Inverts","Graded","sadness","exercised","exerts"]],
    ["3.24",["Graded","exercised","attachment","Settled"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),id + " lacks " + term);
  }
  assert.deepEqual(dependencies["3.17"],["2.12","3.11","3.16"]);
  assert.deepEqual(reportPaths["3.17"],[]);
  assert.deepEqual(reportUsers("3.17f"),[]);
  assert.deepEqual(dependencies["3.18"],["2.12","2.17","2.18"]);
  assert.deepEqual(reportPaths["3.18"],[]);
  assert.deepEqual(reportUsers("3.18d"),[]);
  assert.deepEqual(reportPaths["3.19"],["3.6w","3.6r","3.12s"]);
  assert.deepEqual(reportUsers("3.19o"),[]);
  assert.deepEqual(reportPaths["3.20"],["3.6w","3.6r","3.13q","3.20r"]);
  assert.deepEqual(reportUsers("3.20r"),["3.20","3.23"]);
  assert.deepEqual(reportUsers("3.20o"),["5.41"]);
  for (const [id, terms] of [
    ["3.17",["TrialsOfLoss","hate","Joint"]],
    ["3.18",["Occasion","isolated","thinking"]],
    ["3.19",["encounter","pursuit","conflicts","replacement","noNewSupply"]],
    ["3.20",["hate","Attempt","veto","joy","exerts","released","retainedRules","moreWays"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),id + " lacks " + term);
  }
  assert.deepEqual(dependencies["3.14"],["2.12","2.18","3.11"]);
  assert.deepEqual(reportPaths["3.14"],[]);
  assert.deepEqual(reportUsers("3.14p"),["4.71","5.16","5.38","5.41"]);
  assert.deepEqual(dependencies["3.15"],["2.12","2.17","2.18","3.11"]);
  assert.deepEqual(reportPaths["3.15"],[]);
  assert.deepEqual(reportUsers("3.15f"),["4.71","5.16","5.38","5.41"]);
  assert.deepEqual(dependencies["3.16"],["2.12","2.17","3.15"]);
  assert.deepEqual(reportPaths["3.16"],[]);
  assert.deepEqual(reportUsers("3.16f"),[]);
  for (const [id, terms] of [
    ["3.14",["Memory","Responsive","Felt","Source"]],
    ["3.15",["Controls","relay","Incidental","Image"]],
    ["3.16",["calibrated","notices","Incidental","attachment"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),id + " lacks " + term);
  }
  assert.deepEqual(dependencies["3.12"],["1.15","2.12","3.7","3.8"]);
  assert.deepEqual(costs["3.12"],[19,20,1]);
  const [help12, sustain25, trace12, untraced12, missed12] = await page.evaluate(() =>
    ["p12","FavouredBelief.sustain","SupportForImages.tracedGain",
     "PreservingLoveTests.Direct.pursuitWithoutAttribution","PreservingLoveTests.Direct.missedInput"]
      .map(n => signatures["Ethica.Proofs.III."+n]));
  for (const sig of [help12,sustain25]) {
    assert.match(sig,/DetectsEarlier/);
    assert.doesNotMatch(sig,/DetectsOmissions|FiniteAnalysis/);
  }
  assert.match(trace12,/FiniteAnalysis/);
  assert.match(trace12,/Gain/);
  for (const term of [/¬\s*(?:\w+\.)*DetectsOmissions/, /¬\s*(?:\w+\.)*FiniteAnalysis/,
      /¬\s*(?:\w+\.)*Path/, /¬\s*(?:\w+\.)*Gain/, /moreWays/, /pursuit/])
    assert.match(untraced12,term);
  assert.match(missed12,/¬\s*(?:\w+\.)*DetectsEarlier/);
  assert.match(missed12,/¬\s*(?:\w+\.)*Replay/);
  assert.ok(!dependencies["4.49"].includes("2.7"));
  assert.deepEqual(reportPaths["3.12"],["3.6w","3.6r","3.12s"]);
  assert.deepEqual(reportUsers("3.12s"),["3.12","3.19"]);
  assert.deepEqual(reportUsers("3.12o"),["4.57","4.58","4.60","4.71","5.20","5.41"]);
  assert.deepEqual(dependencies["3.13"],["1.15","2.12","2.17","3.7","3.8"]);
  assert.deepEqual(costs["3.13"],[22,23,1]);
  const [request13, withoutPath13, affordable13] = await page.evaluate(() =>
    ["p13","PreservingLoveTests.Direct.unattributed","RecallReliefTests.affordable"]
      .map(n => signatures["Ethica.Proofs.III."+n]));
  assert.doesNotMatch(request13,/DetectsOmissions|FiniteAnalysis/);
  for (const term of [/¬\s*(?:\w+\.)*DetectsOmissions/, /¬\s*(?:\w+\.)*FiniteAnalysis/,
      /¬\s*(?:\w+\.)*Path/, /¬\s*(?:\w+\.)*Constraint/, /Restraint/, /Attempt/])
    assert.match(withoutPath13,term);
  assert.match(affordable13,/¬\s*(?:\w+\.)*Request/);
  assert.deepEqual(reportPaths["3.13"],["3.6w","3.6r","3.13q"]);
  assert.deepEqual(reportUsers("3.13q"),["3.13","3.20","3.26"]);
  assert.deepEqual(reportUsers("3.13o"),["4.57","4.58","4.60","4.71","5.20","5.41"]);
  for (const [id, terms] of [
    ["3.12",["Replay","partners","conscious","pursuit","toward"]],
    ["3.13",["competesForMark","Restraint","UntilExcluded.keep","exerts","Request","imaged","Attempt"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),id + " lacks " + term);
    assert.doesNotMatch(sig,/Scene|restores|affirms/);
  }
  assert.deepEqual(dependencies["3.9"],["1.16","1.18","2.21","3.7","3.8"]);
  assert.deepEqual(reportPaths["3.9"],["1.26e","1.26a","1.29t","3.6w"]);
  const [effort,reflection,returning] = await page.evaluate(() =>
    ["p9","p9WithReflection","ReturningMindTests.awareBoth"].map(n => calls["Ethica.Proofs.III."+n]));
  for (const n of ["BodilyKnowledge.current","SelfAccess.fromBody"]) {
    assert.ok(effort.includes("Ethica.Proofs.II."+n),n);
  }
  assert.ok(!effort.includes("Ethica.Proofs.II.p22"));
  assert.ok(reflection.includes("Ethica.Proofs.II.p22"));
  assert.ok(reflection.includes("Ethica.Proofs.III.p9"));
  for (const n of ["p9","ParallelAnswersTests.joint","ReturningMindTests.noReflection"]) {
    assert.ok(returning.includes("Ethica.Proofs.III."+n),n);
  }
  for (const id of ["3.9","3.54"]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    assert.doesNotMatch(sig,/Trials\.Registered|CompleteAt|Form\.witness/);
  }
  assert.deepEqual(reportUsers("3.9m"),[]);
  assert.deepEqual(dependencies["3.10"],["1.16","1.18","1.21","1.22","1.34","2.10","2.12","3.5"]);
  assert.deepEqual(reportPaths["3.10"],["1.26e","1.28o","1.36o","2.11o","2.13o","3.4r"]);
  assert.deepEqual(reportUsers("3.10t"),[]);
  assert.deepEqual(dependencies["3.11"],["1.15","2.12"]);
  assert.deepEqual(reportPaths["3.11"],["2.14t"]);
  assert.deepEqual(reportUsers("3.11p"),["3.27","3.29","3.30","3.31","3.32","3.33","3.34","3.35","3.39","3.40","3.41","3.42","3.43","3.45","3.47","3.51","4.33","4.34","4.49","4.57","4.58","4.60","4.64","4.71","5.20","5.41"]);
  for (const [id, terms] of [
    ["3.9",["ReturnLaws","knowsSelf","enter","complete","conscious","indefinite","striving","clear","passion"]],
    ["3.10",["through","excludes","contrary","canDestroy"]],
    ["3.11",["control","decisive","thinking","moreWays","exerts"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),id + " lacks " + term);
    assert.doesNotMatch(sig,/Embodiment|DestructionLifts|Measures/);
    if (id === "3.9") assert.doesNotMatch(sig,/AwareEffort\.Laws|IdeaEvents\.agrees|PartIII\.World/);
  }
  assert.deepEqual(dependencies["3.1"],["1.16","1.18","1.34"]);
  assert.deepEqual(reportPaths["3.1"],["1.26e","1.26a","1.29t","1.36o"]);
  assert.deepEqual(reportUsers("3.1e"),["5.3"]);
  assert.deepEqual(dependencies["3.2"],["1.6","1.10","1.15","1.16","1.18","2.10","2.21"]);
  assert.deepEqual(reportPaths["3.2"],["2.6r","2.8e","2.11o","2.11t","3.2g"]);
  assert.deepEqual(reportUsers("3.2b"),[]);
  assert.deepEqual(reportPaths["3.3"],["1.26e","1.26a","1.29t","1.36o","2.8e","2.11o","2.13o","2.15r"]);
  assert.deepEqual(reportUsers("3.3e"),["5.3"]);
  assert.deepEqual(dependencies["3.4"],["1.18","1.21","1.22"]);
  assert.deepEqual(reportPaths["3.4"],["1.26e","1.28o","3.4r"]);
  assert.deepEqual(reportUsers("3.4r"),["3.4","3.6","3.8","3.10","4.31"]);
  assert.deepEqual(Object.keys(dependencies).filter(id => dependencies[id].includes("3.6")), ["4.4"]);
  assert.deepEqual(reportUsers("3.6w"),[
    "3.6","3.7","3.8","3.9","3.12","3.13","3.19","3.20","3.25","3.26","3.28","3.36",
    "3.37","3.38","3.39","3.44","3.55","3.57","3.58","3.59","4.5","4.7","4.8","4.9",
    "4.10","4.14","4.15","4.16","4.17","4.18","4.21","4.25","4.29","4.30","4.43","4.44",
    "4.45","4.46","4.49"
  ]);
  assert.deepEqual(reportUsers("3.6r"),[
    "3.12","3.13","3.19","3.20","3.25","3.26","3.28","4.31","4.45","4.49"
  ]);
  assert.deepEqual(reportUsers("3.4l"),[]);
  assert.deepEqual(dependencies["3.5"],["1.18","1.21","1.22","3.4"]);
  assert.deepEqual(reportPaths["3.5"],["1.26e","1.28o","3.5x"]);
  assert.deepEqual(reportUsers("3.5x"),["3.5","3.6"]);
  assert.deepEqual(reportUsers("3.5c"),[]);
  assert.deepEqual(dependencies["3.6"],["1.34"]);
  assert.deepEqual(reportPaths["3.6"],["3.4r","3.5x","3.6w"]);
  assert.deepEqual(reportUsers("3.6m"),["4.53","4.56","4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12","5.20","5.23","5.25","5.29","5.38","5.40","5.41","5.42"]);
  assert.deepEqual(dependencies["3.7"],["1.16","1.18","1.34"]);
  assert.deepEqual(reportPaths["3.7"],["1.26e","1.26a","1.29t","1.36o","3.6w"]);
  assert.deepEqual(reportUsers("3.7m"),["4.53","4.56","4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12","5.20","5.23","5.25","5.29","5.38","5.40","5.41","5.42"]);
  assert.deepEqual(dependencies["3.8"],[]);
  assert.deepEqual(reportPaths["3.8"],["3.4r","3.6w"]);
  assert.deepEqual(reportUsers("3.8m"),["4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12","5.20","5.25","5.38","5.40","5.41","5.42"]);
  for (const [id, terms] of [
    ["3.1",["Operation","produces","action","passion","rest"]],
    ["3.2",["BodyEvidence","Dating","Registers","ExplanationBy","executable","changes"]],
    ["3.3",["Formation","Composed","accounts","reaches","clear","passion","value"]],
    ["3.4",["LiveAt","Substance","renews","AccountsFor","intrinsic","cuts"]],
    ["3.5",["Exercise","E3P4","E3P5"]],
    ["3.6",["supplied","withdrawal","Link","canDestroy"]],
    ["3.7",["withdrawal","striving","marks","feeds","separates","recovers","Covers","decisive","reported"]],
    ["3.8",["renews","replacements","withdrawal"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),id + " lacks " + term);
    assert.doesNotMatch(sig,/Embodiment|PassNeeds|ActiveStriving/);
    if (["3.6","3.7","3.8"].includes(id)) assert.doesNotMatch(sig,/indispensable/);
    if (id === "3.3") assert.doesNotMatch(sig,/Assembly|Agreement|atWhole|IdeaEvents.agrees/);
    if (id === "3.6") assert.doesNotMatch(sig,/LiveAt/);
    if (id === "3.7" || id === "3.8") assert.doesNotMatch(sig,/LiveAt|ExternalDestruction.Exercise/);
    if (id === "3.8") assert.doesNotMatch(sig,/Ground|Production|ModeWithGap/);
  }
  assert.deepEqual(dependencies["2.45"],["1.10","1.15","1.16","1.18","1.19","1.24"]);
  assert.deepEqual(reportPaths["2.45"],["1.24d","2.6r","2.8e"]);
  assert.deepEqual(reportUsers("2.45r"),["5.14","5.16","5.20","5.25","5.30","5.31","5.41"]);
  assert.deepEqual(dependencies["2.46"],["2.45"]);
  assert.deepEqual(reportPaths["2.46"],[]);
  assert.deepEqual(reportUsers("2.46r"),["5.14","5.16","5.20","5.25","5.31","5.41"]);
  assert.deepEqual(dependencies["2.47"],["1.16","1.34","2.10","2.12","2.21","2.46"]);
  assert.deepEqual(reportPaths["2.47"],["1.36o","2.11o","2.13o"]);
  assert.deepEqual(reportUsers("2.47r"),["5.14","5.20"]);
  for (const [id, terms] of [
    ["2.45",["EternalAspect","Singular","ExplanationBy"]],
    ["2.46",["recover","graph","profile","Common"]],
    ["2.47",["BodyEvidence","understood","recover","sees"]]
  ]) {
    const sig = await page.evaluate(k => signatures[statements.get(k).audit.primary],id);
    for (const term of terms) assert.ok(sig.includes(term),term);
    assert.doesNotMatch(sig,/ConsciousCauses|essenceView/);
  }
  assert.deepEqual(dependencies["2.32"],["1.15"]);
  assert.deepEqual(reportPaths["2.32"],["2.7a"]);
  assert.deepEqual(reportUsers("2.32r"),["2.49","5.17"]);
  assert.deepEqual(dependencies["2.33"],["2.32"]);
  assert.deepEqual(reportPaths["2.33"],[]);
  for (const name of ["II.32 (representatives)","II.33 (retention)","II.33 (scope)"])
    assert.equal(layers[name],"Epistemic/Signal Model");
  const [names32,keep33,force33,price33,example33] = await page.evaluate(() =>
    ["Referral.someAccountIff","Referral.retainedAt","Referral.forceIff","Referral.costOfExclusion",
      "PositiveTruthTests.scope"].map(key => signatures["Ethica.Proofs.II."+key]));
  assert.match(names32,/Agreement.*↔.*CausalReading/s);
  assert.match(keep33,/A4.*Positive.*Exhibits/s);
  assert.doesNotMatch(keep33,/FiniteAnalysis|Ground|Agreement|MutualA4/);
  assert.match(force33,/ForcesError.*↔.*¬.*truth/s);
  assert.match(price33,/Positive.*ForcesError.*↔.*CausalReading/s);
  assert.match(example33,/MutualA4.*DistinctPasts.*A6.*Exhibits.*ForcesError/s);
  const used33 = await page.evaluate(() => calls["Ethica.Proofs.II.p33"]);
  assert.ok(used33.includes("Ethica.Proofs.II.Referral.retainedAt"));
  assert.ok(!used33.includes("Ethica.Proofs.II.Referral.transfer"));
  assert.deepEqual(reportUsers("2.33r"),["2.49"]);
  assert.deepEqual(reportPaths["2.34"],[]);
  const partners = await page.evaluate(() => ["obstruction","ambiguous","transitive"].map(name =>
    signatures["Ethica.Proofs.III.ReturningCauses." + name]));
  assert.match(partners[0], /DistinctPasts/);
  assert.match(partners[1], /Agreement/);
  assert.match(partners[2], /isolates/);
  assert.deepEqual(reportUsers("2.34b"),[]);
  assert.deepEqual(reportPaths["2.35"],[]);
  assert.deepEqual(reportUsers("2.35b"),["2.49"]);
  assert.deepEqual(dependencies["2.36"],["1.26","2.32"]);
  assert.deepEqual(reportPaths["2.36"],[]);
  assert.deepEqual(reportUsers("2.36r"),[]);
  assert.deepEqual(costs["2.36"],[4,5,1]);
  const [law36,total36,self36,both36] = await page.evaluate(() =>
    ["p36","byTotalOperation","EqualDirection.withoutSelf","EqualDirectionTests.together"].map(n=>signatures["Ethica.Proofs.II."+n]));
  for (const term of ["Agreement","DeterminesAction","AnotherIdea","Operation"]) assert.ok(total36.includes(term),term);
  for (const term of ["Supplied","Directs","Readout","Relative","Copies","changes"]) assert.ok(law36.includes(term),term);
  assert.doesNotMatch(law36,/Judgment|Access|Operation|Settled/);
  for (const term of ["other","Relative","↔","changes"]) assert.ok(self36.includes(term),term);
  for (const term of ["Directs","24","27","acts","none","changes"]) assert.ok(both36.includes(term),term);
  assert.deepEqual(dependencies["2.37"],["1.21","1.22"]);
  assert.deepEqual(reportPaths["2.37"],[]);
  assert.deepEqual(reportUsers("2.37r"),[]);
  assert.deepEqual(dependencies["2.38"],["2.12","2.16","2.17","2.26"]);
  assert.deepEqual(reportPaths["2.38"],[]);
  assert.deepEqual(reportUsers("2.38r"),["2.41","2.42","2.44","2.49","4.27","5.4","5.14","5.16","5.20","5.25","5.31","5.41"]);
  assert.deepEqual(dependencies["2.39"],["1.16","1.34","2.10","2.12","2.16","2.17"]);
  assert.deepEqual(reportPaths["2.39"],["1.36o","2.11o","2.13o"]);
  assert.deepEqual(reportUsers("2.39r"),["2.41","2.42","2.44","2.49","4.27","4.48","4.49","4.53","4.55","4.56","4.58","4.59","5.4","5.18","5.27","5.32","5.33","5.35","5.36","5.37","5.38","5.39","5.42"]);
  assert.deepEqual(reportUsers("2.40r"),["2.41","2.42","2.44","2.49","4.27","4.58","4.59","4.60","4.65","4.72","5.6","5.10","5.12","5.20","5.25","5.31","5.38","5.39","5.40","5.41","5.42"]);
  assert.deepEqual(reportUsers("2.41g"),["2.49"]);
  assert.deepEqual(reportUsers("2.42g"),[]);
  assert.deepEqual(reportUsers("2.43r"),["4.48","4.49","4.53","4.55","4.56","4.58","4.59","5.4","5.18","5.27","5.32","5.33","5.35","5.36","5.37","5.38","5.39","5.42"]);
  assert.deepEqual(reportUsers("2.44a"),[]);
  const epistemic = await page.evaluate(() => Array.from({length:8},(_,j) => {
    const audit = statements.get("2."+(32+j)).audit;
    return [audit.status,signatures[audit.primary]];
  }));
  for (const [index, terms] of [
    ["About","Agreement"],["ForcesError","Exhibits"],["Object","Agreement","Relative"],
    ["ForcesError","RuledOut","FiniteAt"],["Agreement","Governed","Directs"],
    ["separates","Manifest","Seeds","Necessary","Reciprocal"],["knows","diagonal","atLevel"],["identifies","Perceived"]
  ].entries()) {
    assert.equal(epistemic[index][0],"conditional");
    for (const term of terms) assert.ok(epistemic[index][1].includes(term),term);
  }
  assert.deepEqual(dependencies["2.24"],["1.15","1.16","1.18","1.34","2.10","2.12"]);
  assert.deepEqual(reportPaths["2.24"],["1.36o","2.8e","2.11o","2.13o","2.15r"]);
  assert.deepEqual(reportUsers("2.24r"),[]);
  assert.deepEqual(dependencies["2.25"],["1.15","2.12","2.16"]);
  assert.deepEqual(reportPaths["2.25"],[]);
  assert.deepEqual(reportUsers("2.25r"),[]);
  assert.deepEqual(dependencies["2.26"],["1.16","1.34","2.10","2.12","2.16","2.17"]);
  assert.deepEqual(reportPaths["2.26"],["1.36o","2.11o","2.13o"]);
  assert.deepEqual(reportUsers("2.26r"),[]);
  assert.deepEqual(dependencies["2.27"],["1.15","2.12","2.16"]);
  assert.deepEqual(reportPaths["2.27"],[]);
  assert.deepEqual(reportUsers("2.27r"),[]);
  assert.deepEqual(dependencies["2.28"],["1.16","1.18","1.26","2.13","2.16"]);
  assert.deepEqual(reportPaths["2.28"],["2.8e","2.12e","2.24c"]);
  assert.deepEqual(reportUsers("2.28r"),[]);
  assert.deepEqual(dependencies["2.29"],["1.16","1.18","1.26","2.13","2.16"]);
  assert.deepEqual(reportPaths["2.29"],["2.8e","2.12e","2.22h","2.27f"]);
  assert.deepEqual(reportUsers("2.29r"),[]);
  for (const name of ["II.30 (governed acts)","II.31 (fixed perceptions)"])
    assert.equal(layers[name],"Epistemic/Signal Model");
  const [cost30,history30,lives30,fixed31,open31] = await page.evaluate(() =>
    ["gapIff","TwoLives.error","lives","Tests.fixed","Tests.openDates"]
      .map(key => signatures["Ethica.Proofs.II.EmbodiedDates"+(key.startsWith("Tests.") ? "" : ".")+key]));
  assert.match(cost30,/TwoLives.*↔.*Unbounded/s);
  assert.match(history30,/forecast.*replay.*acts.*≠.*present/s);
  assert.match(lives30,/Exercises.*Initial.*KnowsDuration.*TwoLives.*Object.*TwoLives/s);
  assert.doesNotMatch(lives30,/renewal|canExpire|Observer|BodyEvidence/);
  assert.match(fixed31,/KnowsDuration.*KnowsDuration/s);
  assert.match(open31,/Object.*Perceived.*diverge.*diverge/s);
  const contrast = await page.evaluate(() => signatures["Ethica.Proofs.II.DurationKnowledge.divergeIff"]);
  assert.match(contrast, /diverge.*↔.*openAt/s);
  const scopeTest = await page.evaluate(() => signatures["Ethica.Proofs.II.DurationKnowledge.openCompletionIff"]);
  assert.match(scopeTest,/Completion/);
  assert.doesNotMatch(scopeTest,/renewal|canExpire|ThoughtSources/);
  assert.deepEqual(dependencies["2.30"],["1.16","1.18","1.21","1.22","1.34","2.10","2.12"]);
  assert.deepEqual(reportPaths["2.30"],["1.26e","1.28o","1.36o","2.11o","2.13o"]);
  assert.deepEqual(reportUsers("2.30r"),[]);
  assert.deepEqual(dependencies["2.31"],["1.18","1.21","1.22"]);
  assert.deepEqual(reportPaths["2.31"],["1.26e","1.28o"]);
  assert.deepEqual(reportUsers("2.31r"),[]);
  const limit = await page.evaluate(() => {
    const a = statements.get("4.4").audit;
    return [a.hypotheses, signatures[a.primary]];
  });
  assert.equal(limit[0], 8);
  assert.match(limit[1], /apartTrace/);
  assert.match(limit[1], /withdrawal/);
  assert.doesNotMatch(limit[1], /indispensable/);
  assert.doesNotMatch(limit[1], /LiveAt|partSources|Ascent|Output|striving/);
  const ascent = await page.evaluate(() => signatures["Ethica.Proofs.IV.p4WithAscent"]);
  for (const term of ["partSources","Ascent","striving","apartTrace"]) assert.ok(ascent.includes(term));
  assert.doesNotMatch(ascent, /LiveAt/);
  for (const name of ["HumanLimits.exposed","BornFree.mortality"]) {
    const sig = await page.evaluate(n => signatures["Ethica.Proofs.IV." + n],name);
    assert.match(sig, /supplied/);
    assert.doesNotMatch(sig, /LiveAt|partSources|Ascent/);
  }
  const profileTerms = await page.evaluate(() =>
    Array.from({length:8},(_,j)=>{
      const profiles = {28:"byMissingProfiles",29:"byRepeatedProfiles"}[24+j];
      return signatures[profiles ? "Ethica.Proofs.II."+profiles : statements.get("2."+(24+j)).audit.primary];
    }));
  for (const [index, words] of [
    ["Replaceable","ByForm","Loss"],["Variation","localizes","Partial"],
    ["Origin","contact","Test"],["Variation","localizes","Partial"],
    ["Confused","Replaceable","Settled"],["ideasOf","contributes","Represents"],
    ["canExpire","renewal","snapshot","diverge"],["canExpire","renewal","snapshot","diverge"]
  ].entries()) for (const word of words) assert.ok(profileTerms[index].includes(word), word);
  assert.deepEqual(dependencies["2.20"],["1.16","1.18","1.21","1.26","1.34","2.6","2.9","2.10","2.12"]);
  assert.deepEqual(reportPaths["2.20"],["1.36o","2.8e","2.11o","2.13o"]);
  assert.deepEqual(reportUsers("2.20r"),[]);
  assert.deepEqual(dependencies["2.21"],["1.16","1.34","2.10","2.12"]);
  assert.deepEqual(reportPaths["2.21"],["1.36o","2.11o","2.13o"]);
  assert.deepEqual(reportUsers("2.21b"),["4.58","4.64","5.14","5.15","5.20","5.39","5.41"]);
  for (const k of reportUsers("2.21b")) assert.ok(!dependencies[k].includes("2.21"),k);
  assert.deepEqual(dependencies["2.22"],["2.12","2.21"]);
  assert.deepEqual(reportPaths["2.22"],[]);
  assert.deepEqual(reportUsers("2.22r"),["4.58","4.64","5.14","5.15","5.20","5.41"]);
  for (const k of reportUsers("2.22r")) assert.ok(!dependencies[k].includes("2.22"),k);
  assert.deepEqual(dependencies["2.23"],["1.15","1.16","1.34","2.10","2.12","2.17","2.22"]);
  assert.deepEqual(reportPaths["2.23"],["1.36o","2.11o","2.13o","2.19v"]);
  assert.deepEqual(reportUsers("2.23r"),["5.15","5.20"]);
  for (const k of reportUsers("2.23r")) assert.ok(!dependencies[k].includes("2.23"),k);
  for (const label of ["II.21 (union)","II.22 (exercise)","II.22 (direct input)","II.23 (reflection)","II.23 (silence)"])
    assert.equal(layers[label],"Epistemic/Signal Model",label);
  const [repeatTerm,backTerm] = await page.evaluate(() =>
    ["self","back"].map(name=>signatures["Ethica.Proofs.II.RepeatedPerception."+name]));
  for (const word of ["Exercises","Interruption","Copies","ReflectsAt","Separates"])
    assert.ok(repeatTerm.includes(word),word);
  assert.doesNotMatch(repeatTerm,/Observer|Display|Trials|BodyEvidence/);
  assert.doesNotMatch(backTerm,/Interruption|Renewal|Copies/);
  const [pairedIdeas, unionTerm, reflectiveTerm, knowledgeTerm] = await page.evaluate(() =>
    ["2.20","2.21","2.22","2.23"].map(k=>signatures[statements.get(k).audit.primary]));
  assert.deepEqual(costs["2.20"],[11,17,1]);
  for (const label of ["source","suppliers","omission"])
    assert.equal(layers["II.20 ("+label+")"],"Epistemic/Signal Model",label);
  const [pairedTerm,stockTerm] = await page.evaluate(() =>
    ["atFirst","exactIff"].map(name=>signatures["Ethica.Proofs.II.ReflectedCauses."+name]));
  for (const word of ["Ground","Exercises","Renewal","Included","Copies","Correspond","Suffices"])
    assert.ok(pairedTerm.includes(word),word);
  assert.doesNotMatch(pairedTerm,/Observer|Interruption|BodyEvidence|Trials/);
  for (const word of ["Reflects","Copies","Correspond","↔","Suffices"])
    assert.ok(stockTerm.includes(word),word);
  assert.deepEqual(reportUsers("2.20c"),[]);
  const [separateIdeas, alignedCalls, commonCalls, blockedCalls] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    return [signatures[ns+"byTwoChoices"],calls[ns+"p20"],calls[ns+"IdeaInputs.aligned"],
      calls[ns+"SecondOrderTests.obstruction"]];
  });
  for (const word of ["First","BodyEvidence","FiniteAnalysis","Paired","SourceChoice"])
    assert.ok(separateIdeas.includes(word),word);
  for (const word of ["First","BodyEvidence","Included","IdeaInputs.Exercise","IdeaInputs.Reflects","SecondOrder.Chain","IdeaInputs.paired"])
    assert.ok(pairedIdeas.includes(word),word);
  for (const word of ["byResponseProfiles","focused","IdeaInputs.aligned","Apart.next"])
    assert.ok(alignedCalls.includes("Ethica.Proofs.II."+word),word);
  for (const word of ["II.p9","II.IdeaInputs.trimReflects","II.p6","I.p26"])
    assert.ok(commonCalls.includes("Ethica.Proofs."+word),word);
  assert.ok(blockedCalls.includes("Ethica.Proofs.II.IdeaInputs.lift"));
  assert.doesNotMatch(pairedIdeas, /ThoughtSources|SourceChoice|LiveAt|FiniteAnalysis|Realizes|Passage/);
  const certaintyTerm = await page.evaluate(() => signatures[statements.get("2.43").audit.primary]);
  assert.doesNotMatch(certaintyTerm, /ThoughtSources|SourceChoice|LiveAt|DatedLaws|ExplanationBy|Passage/);
  for (const word of ["Represents","bearer","expression","knowsAgain"]) assert.ok(unionTerm.includes(word),word);
  for (const word of ["CompleteAt","Path","sees","aware"]) assert.ok(reflectiveTerm.includes(word),word);
  for (const word of ["knowsSelf","witness","Interrupt","Access"]) assert.ok(knowledgeTerm.includes(word),word);
  assert.deepEqual(dependencies["2.17"],["2.12","2.16"]);
  assert.deepEqual(reportPaths["2.17"],[]);
  assert.deepEqual(reportUsers("2.17r"),["4.57","4.58","4.60","4.71","5.20","5.41"]);
  for (const k of reportUsers("2.17r")) assert.ok(!dependencies[k].includes("2.17"),k);
  assert.deepEqual(dependencies["2.18"],["2.17"]);
  assert.deepEqual(reportPaths["2.18"],[]);
  assert.deepEqual(reportUsers("2.18r"),["4.71","5.12","5.13","5.16","5.38","5.41"]);
  for (const k of reportUsers("2.18r")) assert.ok(!dependencies[k].includes("2.18"),k);
  assert.deepEqual(dependencies["2.19"],["1.16","1.18","1.26","2.13"]);
  assert.deepEqual(reportPaths["2.19"],["2.8e","2.12e"]);
  assert.deepEqual(reportUsers("2.19r"),["5.15","5.20"]);
  for (const k of reportUsers("2.19r")) assert.ok(!dependencies[k].includes("2.19"),k);
  const [imageTerm, recallTerm, ownTerm] = await page.evaluate(() =>
    ["2.17","2.18","2.19"].map(k=>signatures[statements.get(k).audit.primary]));
  for (const word of ["Registered","contact","presents","covered"]) assert.ok(imageTerm.includes(word),word);
  for (const word of ["Archive","recorded","coupled","presents"]) assert.ok(recallTerm.includes(word),word);
  for (const word of ["Renewal","Interruption","Copies","Relative","AffectionEvidence","Separates"])
    assert.ok(ownTerm.includes(word),word);
  assert.doesNotMatch(ownTerm,/Observer|Trials|BodyEvidence/);
  assert.deepEqual(reportUsers("2.19v"),["2.23"]);
  assert.deepEqual(costs["2.19"],[14,18,1]);
  for (const key of ["contributors","first act","changes","two reports","signals"])
    assert.equal(layers["II.19 ("+key+")"],"Epistemic/Signal Model",key);
  const signalTerm = await page.evaluate(() => signatures["Ethica.Proofs.II.byBodilySignals"]);
  for (const word of ["BodyEvidence","Interrupt","Access","knowsBody","through"])
    assert.ok(signalTerm.includes(word),word);
  assert.deepEqual(dependencies["2.10"],["1.7"]);
  assert.deepEqual(dependencies["2.12"],["1.15","2.10"]);
  assert.deepEqual(dependencies["2.13"],["1.16","1.18","1.26","1.36","2.10"]);
  const [firstAct,bodyObject] = await page.evaluate(() =>
    ["2.11","2.13"].map(k=>signatures[statements.get(k).audit.primary]));
  assert.match(firstAct,/ModeOf/);
  assert.match(bodyObject,/ModeOf/);
  assert.deepEqual(reportPaths["2.13"],["2.8e","2.12e"]);
  assert.deepEqual(dependencies["2.14"],["1.16","1.18","1.26","2.13"]);
  assert.deepEqual(dependencies["2.15"],["1.16","1.18","2.13"]);
  assert.deepEqual(reportPaths["2.14"],["2.8e","2.12e"]);
  assert.deepEqual(reportPaths["2.15"],["2.8e"]);
  assert.deepEqual(reportUsers("2.14r"),["3.27","3.29","3.30","3.31","3.32","3.33","3.34","3.35","3.39","3.40","3.41","3.42","3.43","3.45","3.47","3.51","4.33","4.34","4.49","4.57","4.58","4.60","4.64","4.71","5.20","5.39","5.41"]);
  assert.deepEqual(reportUsers("2.14r").filter(key=>reportPaths[key].includes("2.14t")),["3.51"]);
  // Reuse the encounter and law, without importing the old solution
  // or its proof that corresponding answers already agree.
  const parallelProof = await page.evaluate(() => {
    const prefix = "Ethica.Proofs.III.";
    const used = new Set([prefix + "ParallelAnswersTests.joint"]);
    for (const name of used) for (const child of calls[name] || []) used.add(child);
    return [...used].filter(n => n.startsWith(prefix)).map(n => n.slice(prefix.length));
  });
  for (const name of ["ParallelAnswers.mentalOrigins","ParallelAnswers.transfer","ParallelAnswers.drift",
      "EncounterOrigins.exercises","EncounterOrigins.contrast","EffortOrigins.pairedOrigins"]) {
    assert.ok(parallelProof.includes(name),name);
  }
  for (const name of ["FormalExerciseTests.matchesBoth","FormalExerciseTests.paired","FormalExerciseTests.different"]) {
    assert.ok(!parallelProof.includes(name),name);
  }
  const [capacity,composition] = await page.evaluate(() =>
    ["2.14","2.15"].map(k=>signatures[statements.get(k).audit.primary]));
  for (const word of ["Life","Exercises","Independent","Received","Perceived","Tracks","fresh","Controls"])
    assert.ok(capacity.includes(word),word);
  assert.doesNotMatch(capacity,/Trials|Observer|Registration/);
  assert.deepEqual(reportUsers("2.14t"),["3.11","3.51","4.38"]);
  assert.deepEqual(reportUsers("2.12e"),["2.13","2.14","2.19","2.28","2.29"]);
  const [path14,dates14,trial14] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    return [calls[ns+"p14"],calls[ns+"PerceptualRange.tracks"],signatures[ns+"byRegisteredTrials"]];
  });
  for (const name of ["p13","PerceptualRange.tracks","PerceptualRange.growth","PerceptualRange.living","PerceptualRange.outward"])
    assert.ok(path14.includes("Ethica.Proofs.II."+name),name);
  assert.ok(dates14.includes("Ethica.Proofs.II.InTheObject.contribution"));
  for (const word of ["Trials","Registered","receives","bodily","able"]) assert.ok(trial14.includes(word),word);
  for (const word of ["Physical","Copies","Components","Included","Path","Initial","Independent"])
    assert.ok(composition.includes(word),word);
  assert.doesNotMatch(composition,/BodyEvidence|Observer|Registration/);
  assert.deepEqual(reportUsers("2.15r"),["2.24","3.3"]);
  const [rules15,main15,parts15,negative15] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    return [signatures[ns+"byFormationRules"],calls[ns+"p15"],calls[ns+"AnswerParts.parts"],
      signatures[ns+"AnswerPartsTests.obstruction"]];
  });
  for (const key of ["II.15","II.15 (rules)","II.15 (necessity)","II.15 (sufficiency)","II.15 (constituents)","II.15 (extra input)"])
    assert.equal(layers[key],"Epistemic/Signal Model",key);
  for (const name of ["p13","byExpression","AnswerParts.border","AnswerParts.parts"])
    assert.ok(main15.includes("Ethica.Proofs.II."+name),name);
  for (const name of ["down","explains","multiple","joint"])
    assert.ok(parts15.includes("Ethica.Proofs.II.AnswerParts."+name),name);
  for (const word of ["Physical","Relative","Copies","Components"]) assert.ok(negative15.includes(word),word);
  for (const word of ["BodyEvidence","Formation","Composed","Included","Path"]) assert.ok(rules15.includes(word),word);
  for (const label of ["constitutive acts","additional inputs","two parts"])
    assert.equal(layers["II.24 ("+label+")"],"Epistemic/Signal Model",label);
  const [lack24,repair24,steps24] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.KnowingParts.";
    return [signatures[ns+"incomplete"],signatures[ns+"repair"],calls[ns+"incomplete"]];
  });
  for (const word of ["Physical","Exercises","Relative","supplied","Settled"])
    assert.ok(lack24.includes(word),word);
  assert.doesNotMatch(lack24,/Copies|Replaceable|ByForm|Observer/);
  assert.match(repair24,/Copies/);
  for (const name of ["p13","KnowingParts.required","KnowingParts.boundary"])
    assert.ok(steps24.includes("Ethica.Proofs.II."+name),name);

  for (const label of ["II.25 (separate exercise)","II.25 (input test)","II.26 (exercise)",
      "II.26 (correlated bodies)","II.27 (one encounter)"])
    assert.equal(layers[label],"Epistemic/Signal Model",label);
  const [sides25,change25,price25,one25,known26,iff26] = await page.evaluate(() =>
    ["participants","otherInputs","cost","oneSource","fromContact","access"]
      .map(k => signatures["Ethica.Proofs.II.EncounterLimits."+k]));
  for (const word of ["Tracks","Contact","Happens","sensitive","Relative"])
    assert.ok(sides25.includes(word),word);
  for (const term of [sides25,change25])
    assert.doesNotMatch(term,/Copies|Panel|Variation|supports/);
  assert.match(price25,/Copies/);
  assert.match(price25,/changes/);
  assert.doesNotMatch(price25,/supports/);
  assert.match(one25,/supports/);
  assert.doesNotMatch(known26,/Removal/);
  for (const word of ["Knows","sameReport","Removal","Contact","occurs"])
    assert.ok(iff26.includes(word),word);

  const [causal28,causal29,profiles29,step29] = await page.evaluate(() =>
    ["p28","p29","byRepeatedProfiles","ExplanatoryLimits.reflection"]
      .map(k => signatures["Ethica.Proofs.II."+k]));
  for (const term of [causal28,causal29]) {
    for (const word of ["Physical","Exercises","Perceived","Relative","Contact"])
      assert.ok(term.includes(word),word);
    assert.doesNotMatch(term,/Panel|Variation|Replaceable|Observer|ByForm|Copies/);
  }
  for (const word of ["Content","Happens","IncludesNature"]) assert.ok(causal28.includes(word),word);
  for (const word of ["level","expression","decode","answer"]) assert.ok(causal29.includes(word),word);
  assert.match(profiles29,/Profiles.Variation/);
  assert.match(step29,/ModeIdentity.Reading/);
  assert.doesNotMatch(step29,/Physical|Ideas |Extension/);
  for (const label of ["II.27 (formation)","II.28","II.28 (inputs)","II.28 (profiles)",
      "II.29","II.29 (identity)","II.29 (all orders)","II.29 (profiles)"])
    assert.equal(layers[label],"Epistemic/Signal Model",label);

  const [partsAtRisk,confusion,strictComposition] = await page.evaluate(() => [
    signatures[statements.get("2.24").audit.primary],
    signatures["Ethica.Proofs.II.byMissingProfiles"],
    signatures["Ethica.Proofs.II.p15Strict"]
  ]);
  for (const statement of [rules15,partsAtRisk,confusion]) {
    assert.match(statement,/Formation/);
    assert.doesNotMatch(statement,/Assembly|Agreement|atWhole|IdeaEvents.agrees/);
  }
  for (const word of ["Assembly","Agreement","Composite","atWhole","accounts"]) assert.ok(strictComposition.includes(word),word);
  // These proofs use II.12 and its narrower report on different paths.
  assert.deepEqual(reportUsers("2.12r").filter(key=>dependencies[key].includes("2.12")),["3.27","3.30","3.33","3.35","3.39","3.42","3.43","3.51","4.34","4.49"]);
  for (const key of reportUsers("2.13r")) assert.ok(!dependencies[key].includes("2.13"),key);
  assert.deepEqual(reportUsers("2.35r"),errorUsers);
  assert.deepEqual(reportUsers("2.34r"),["5.16",...errorUsers].sort((a,b)=>a.localeCompare(b,"en",{numeric:true})));
  assert.ok(reportPaths["5.28"].includes("4.2r"));
  assert.ok(reportPaths["5.42"].includes("5.3r"));
  assert.deepEqual(reportUsers("2.34j"),["2.41","2.42","2.43","2.44","4.27"]);
  const [consulted, certainty, necessary, order] = await page.evaluate(() =>
    ["byConsultedAnswers","certaintyAt","necessityAt","ModeIdentity.tokenByOrder"]
      .map(name => signatures["Ethica.Proofs.II." + name]));
  for (const local of [consulted, certainty, necessary]) {
    assert.match(local, /EncounterJudgment\.sound/);
    assert.doesNotMatch(local, /FullAccount\.Fit|MutualA4|CausalReading/);
  }
  assert.match(order, /Involves/);
  assert.doesNotMatch(order, /FiniteAnalysis|DistinctPasts|CausalReading/);
  assert.deepEqual(reportUsers("2.35j"),["2.41","4.1"]);
  assert.deepEqual(costs["2.34"],[8,8,1]);
  assert.deepEqual(costs["2.35"],[8,9,1]);
  const [adequate34,error35,equalActs35] = await page.evaluate(() =>
    [signatures[statements.get("2.34").audit.primary],signatures[statements.get("2.35").audit.primary],
      signatures["Ethica.Proofs.II.MentalAnswersTests.sameView"]]);
  for (const statement of [adequate34,error35]) {
    for (const term of ["Exercises","Perceived","Relative","Calibrated","Compatible","Agreement","answer"])
      assert.ok(statement.includes(term),term);
    assert.doesNotMatch(statement,/Observer|EvidenceBook|excluded|accepted/);
  }
  for (const term of ["RuledOut","FiniteAt","Happens","ForcesError"]) assert.ok(error35.includes(term),term);
  for (const term of ["Perceived","acts","nextState"]) assert.ok(equalActs35.includes(term),term);
  const [truth,mistake,loss] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.II.byAvailableAnswers"],signatures["Ethica.Proofs.II.byPromptedJudgment"],signatures["Ethica.Proofs.IV.correctionStock"]]);
  for (const word of ["Fit","First","excluded","readable","Settled","covered","decisive"]) assert.ok(truth.includes(word),word);
  assert.doesNotMatch(truth,/Judgment H|Adequate|supported|isolates/);
  for (const word of ["mistaken","missing","decisive","Agreement","ForcesError","feature"]) assert.ok(mistake.includes(word),word);
  for (const word of ["mistaken","removalBy","OpenDuration"]) assert.ok(loss.includes(word),word);
  assert.doesNotMatch(loss,/canDestroy|internalTo/);
  for (const key of ["4.4","4.5","5.28"]) assert.ok(!dependencies[key].includes("4.2"));
  const [outside,coverage] = await page.evaluate(() =>
    [signatures["Ethica.Proofs.IV.isolatedResponse"],signatures["Ethica.Proofs.I.coverageIff"]]);
  for (const term of ["Access","Operation","suffers","AnotherIdea","record"]) assert.ok(outside.includes(term),term);
  assert.doesNotMatch(outside,/WithOthers/);
  for (const term of ["Covers","Operation","record","acts","↔"]) assert.ok(coverage.includes(term),term);
  assert.deepEqual(dependencies["3.3"], ["1.16","1.18","1.34","2.10","2.12"]);
  for (const key of ["4.24","5.6","5.40","5.42"]) {
    for (const old of ["3.1","3.3","4.23","5.3"]) assert.ok(!dependencies[key].includes(old),key + " only uses the report argument");
  }
  const [clarity, ...reports] = await page.evaluate(() =>
    ["5.3","2.21","2.22","2.47","4.8","4.15","4.19","5.14"].map(id =>
      signatures[statements.get(id).audit.primary]));
  for (const name of ["separatesForm","clearAbout","Determines","suffers","acts","ReadsPower"]) assert.ok(clarity.includes(name));
  assert.doesNotMatch(clarity, /Adequate/);
  for (const report of reports) assert.doesNotMatch(report, /Correspondence/);
  const [separation, ...local] = await page.evaluate(() =>
    ["5.2","3.16","3.17","3.46","4.34"].map(id => {
      const audit = statements.get(id).audit;
      return [audit.inputs, signatures[audit.primary]];
    }));
  assert.deepEqual(separation[0], ["3.48"]);
  assert.match(separation[1], /fluctuation/);
  assert.doesNotMatch(separation[1], /DecidableEq|seeks|avoids/);
  for (const [,sig] of local) assert.doesNotMatch(sig, /assigns/);
  const affection = await page.evaluate(() => {
    const audit = statements.get("2.16").audit;
    return [audit.status, audit.inputs, signatures[audit.primary]];
  });
  assert.equal(affection[0], "derived");
  assert.deepEqual(affection[1], []);
  for (const term of ["A4", "PhysicalAxiom", "IncludesNature", "IdeaOrder"]) assert.ok(affection[2].includes(term));
  assert.doesNotMatch(affection[2], /Ground|Mind/);
  for (const key of ["II.16 (contact)","II.16 (three inputs)","II.17 (absence)","II.17 (distinctions)","II.17 (exchange)","II.17 (history)","II.17 (causal chain)","II.17 (every visitor)"])
    assert.equal(layers[key],"Epistemic/Signal Model",key);
  const [contact,recurrence,exchange] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    return [signatures[ns+"JointContact.encounter"],signatures[ns+"LastingImage.recurrence"],
      signatures[ns+"LastingImageTests.replacement"]];
  });
  for (const term of ["Ground","Contact","Perceived","IncludesNature","Relative"])
    assert.ok(contact.includes(term),term);
  assert.doesNotMatch(contact,/Tracks|PhysicalAxiom|Observer|Copies/);
  for (const term of ["Matches","Perceived","Relative","occurs"]) assert.ok(recurrence.includes(term),term);
  assert.doesNotMatch(recurrence,/Trials|Observer|Copies/);
  for (const term of ["Matches","Relative","29","30","31","32"]) assert.ok(exchange.includes(term),term);
  const [chain17,history17] = await page.evaluate(() => ["boundary","transmitted"].map(
    name => signatures["Ethica.Proofs.II.TraceBoundary."+name]));
  for (const term of ["FiniteAnalysis","Perceived","IdeaOrder","cause","uses"]) assert.ok(chain17.includes(term),term);
  assert.doesNotMatch(chain17,/Effective|SameTests|Ground/);
  for (const term of ["A4","Contact","Path","Perceived","Content"]) assert.ok(history17.includes(term),term);
  assert.doesNotMatch(history17,/FiniteAnalysis|Effective|SameTests/);
  for (const key of ["companions","cue test","immediate","selection","ambiguity"])
    assert.equal(layers["II.18 ("+key+")"],"Epistemic/Signal Model",key);
  const [immediate,dependence,chain18,ambiguous,missed] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    const cue = ns+"CueDependence.";
    return [signatures[cue+"immediate"],calls[cue+"companions"],calls[cue+"together"],
      signatures[ns+"CueComparison.ambiguous"],signatures[ns+"CueComparison.missed"]];
  });
  for (const term of ["CueTest","DetectedRole","Perceived","Relative","Joint","Contact","Content"])
    assert.ok(immediate.includes(term),term);
  assert.doesNotMatch(immediate,/Archive|Trials|Observer|Gates/);
  for (const term of ["exactRoles","atContact","sensitivePair","detected"])
    assert.ok(dependence.includes("Ethica.Proofs.II.CueDependence."+term),term);
  assert.ok(chain18.includes("Ethica.Proofs.II.TraceBoundary.transmitted"));
  for (const term of ["CueTest","exchange","id","Gates"]) assert.ok(ambiguous.includes(term),term);
  for (const term of ["Contact","CueTest","DetectedRole"]) assert.ok(missed.includes(term),term);
  const orderTerms = await page.evaluate(() => Object.fromEntries(
    ["2.7","2.8","2.32","2.33","3.28","4.19","5.1","5.10","5.39"].map(id =>
      [id,signatures[statements.get(id).audit.primary]])));
  for (const sig of Object.values(orderTerms)) assert.doesNotMatch(sig, /CausalReading/);
  for (const term of ["Ground","Mechanism","Effective","SameTests","cause","Path","IdeaOrder"])
    assert.ok(orderTerms["2.7"].includes(term),term);
  assert.doesNotMatch(orderTerms["2.7"], /FiniteAnalysis|ClosedCopy/);
  for (const key of ["2.32","2.33","5.1","5.10"]) assert.match(orderTerms[key], /FiniteAnalysis/);
  assert.match(orderTerms["4.19"], /command/);
  assert.match(await page.evaluate(()=>signatures["Ethica.Proofs.IV.directionByImage"]),/analyzed/);
  assert.match(await page.evaluate(()=>signatures["Ethica.Proofs.III.representedMeans"]),/analyzed/);
  for (const key of ["2.8","5.39"]) assert.doesNotMatch(orderTerms[key], /FiniteAnalysis/);
  for (const term of ["FormationLaw","NeedsSome","FiniteGrowth","Reciprocal","ManyWays","Under","Comprehended"])
    assert.ok(orderTerms["2.8"].includes(term),term);
  assert.doesNotMatch(orderTerms["2.8"], /AccurateDates|SameTests|Shared|\.Ideas /);
  assert.match(await page.evaluate(() => signatures["Ethica.Proofs.II.byExpression"]), /AccurateDates/);
  assert.match(orderTerms["5.10"], /ordered/);
  assert.deepEqual(reportUsers("2.9r"),[]);
  assert.deepEqual(dependencies["2.9"],["1.16","1.18","1.21","1.26","1.28","2.6"]);
  assert.deepEqual(reportPaths["2.9"],["1.26e","2.8e"]);
  assert.deepEqual(costs["2.9"],[11,14,1]);
  assert.equal(layers["II.9"],"Epistemic/Signal Model");
  const [actual9,choose9,paired9,step9] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    return [signatures[ns+"p9"],signatures[ns+"byChoice"],calls[ns+"p9"],calls[ns+"IdeaInputs.lift"]];
  });
  for (const term of ["IdeaInputs.Reflects","IdeaInputs.Exercise","SourceRoles.Alone","IdeaInputs.paired"])
    assert.ok(actual9.includes(term),term);
  assert.doesNotMatch(actual9,/Passage|SourceChoice|LiveAt|SameTests|Effective/);
  for (const term of ["Passage","SourceChoice","LiveAt"]) assert.ok(choose9.includes(term),term);
  for (const term of ["p6","p7Edge","IdeaInputs.lift","IdeaInputs.overlap"])
    assert.ok(paired9.includes("Ethica.Proofs.II."+term),term);
  for (const term of ["I.p26","I.p28","II.Apart.next","II.IdeaInputs.Exercise.trimmed"])
    assert.ok(step9.includes("Ethica.Proofs."+term),term);
  const [human10,price10,essence10,collision10] = await page.evaluate(() =>
    ["p10","NatureOfMan.price","NatureOfMan.constituent","NatureOfManTests.collision"]
      .map(n => calls["Ethica.Proofs.II."+n]));
  assert.deepEqual(human10,["Ethica.Proofs.I.p7"]);
  for (const step of ["I.p10","I.ThoughtForm.bearerIff","II.ProductiveNames.identifies","II.NatureOfMan.extend"])
    assert.ok(price10.includes("Ethica.Proofs."+step),step);
  for (const step of ["p10","HumanEssence.modifications","NatureOfMan.price"])
    assert.ok(essence10.includes("Ethica.Proofs.II."+step),step);
  for (const step of ["p8","p10","NatureOfMan.price"])
    assert.ok(collision10.includes("Ethica.Proofs.II."+step),step);
  assert.deepEqual(dependencies["2.11"],["1.16","1.18","1.21","1.22","2.10"]);
  assert.deepEqual(reportPaths["2.11"],["2.8e"]);
  assert.deepEqual(costs["2.11"],[12,14,1]);
  assert.equal(layers["II.11"],"Unified Core");
  assert.deepEqual(reportUsers("2.11o"),["2.12","2.20","2.21","2.23","2.24","2.26","2.30","2.39","2.41","2.42","2.43","2.44","2.47","2.48","3.2","3.3","3.10","3.27","3.28","3.29","3.30","3.31","3.32","3.33","3.34","3.35","3.39","3.40","3.41","3.42","3.43","3.45","3.47","3.51","4.27","4.33","4.34","4.36","4.45","4.49","4.57","4.58","4.60","4.64","4.71","5.4","5.14","5.15","5.20","5.23","5.29","5.30","5.31","5.36","5.39","5.41","5.42"]);
  for (const key of reportUsers("2.11o")) {
    assert.ok(dependencies[key].includes("2.10"),key);
    assert.ok(!dependencies[key].includes("2.11"),key);
  }
  const [first11,uses11,prior11] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    return [signatures[ns+"p11"],calls[ns+"p11"],signatures[ns+"byPriority"]];
  });
  for (const term of ["Clock","Thinking","Dependence","FiniteState","Reduce","Distinguish","RecordsLimits","Seeds","Limited"])
    assert.ok(first11.includes(term),term);
  for (const term of ["identified","notFromNature","limited"])
    assert.ok(uses11.includes("Ethica.Proofs.II.ConstitutiveActs."+term),term);
  assert.doesNotMatch(first11,/Activity|FirstThought|Focus/);
  assert.match(prior11,/Activity/);
  for (const reading of ["input","mind","exercise","contrast"])
    assert.equal(layers["II.12 ("+reading+")"],"Epistemic/Signal Model");
  const [inMind,steps12,proof12] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.InTheObject.";
    return [signatures[ns+"inMind"], calls[ns+"inMind"], calls[ns+"contribution"]];
  });
  assert.match(inMind,/IdeaInputs.Reflects/);
  assert.doesNotMatch(inMind,/Registration|Observer|Focus/);
  for (const term of ["ConstitutiveActs.identified","InTheObject.contribution"])
    assert.ok(steps12.includes("Ethica.Proofs.II."+term),term);
  for (const term of ["I.p26","II.InTheObject.reflection","II.Apart.next","III.EssentialInputs.necessary"])
    assert.ok(proof12.includes("Ethica.Proofs."+term),term);
  assert.deepEqual(costs["2.14"],[12,14,1]);
  assert.deepEqual(costs["2.13"],[11,12,1]);
  assert.deepEqual(reportUsers("2.13o"),profileUsers);
  for (const key of profileUsers) assert.ok(!dependencies[key].includes("2.13"),key);
  const [body13,bodySteps,effectSteps,profile13] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.II.";
    return [signatures[ns+"p13"],calls[ns+"p13"],calls[ns+"ConstituentBody.perceived"],
      signatures[ns+"byResponseProfiles"]];
  });
  for (const key of ["II.13","II.13 (profiles)","II.13 (kinds)","II.13 (presence)","II.13 (tied)"])
    assert.equal(layers[key],"Epistemic/Signal Model",key);
  for (const term of ["Irredundant","Reads","Exercises","Life","Typed","TwoKinds","Sensation","Independent"])
    assert.ok(body13.includes(term),term);
  assert.doesNotMatch(body13,/Observer|Probe|Additive|Distinguish/);
  assert.match(profile13,/ReadsPower/);
  for (const term of ["ConstituentBody.unique","ConstituentBody.excludesOptional","ConstituentBody.allowed","ConstitutiveActs.identified"])
    assert.ok(bodySteps.includes("Ethica.Proofs.II."+term),term);
  for (const term of ["I.p36","II.ConstituentBody.localOfReads","II.InTheObject.contribution"])
    assert.ok(effectSteps.includes("Ethica.Proofs."+term),term);
  const aspectTerms = await page.evaluate(() => ["2.1","2.2","2.5","2.6","2.9","3.2"]
    .map(id => signatures[statements.get(id).audit.primary]));
  for (const signature of aspectTerms.slice(5)) {
    assert.match(signature, /Passage/);
    assert.doesNotMatch(signature, /Transfer/);
  }
  for (const i of [0, 1]) {
    for (const term of [/EssenceProduction.Account/,/ProductiveNames.Coherent/,/ProductiveNames.Separated/,/AttributeOf/])
      assert.match(aspectTerms[i],term);
    assert.doesNotMatch(aspectTerms[i], /Passage|Recognizes|Transfer/);
  }
  for (const signature of aspectTerms.slice(2,5)) {
    for (const part of ["EssenceProduction.Account","ProductiveNames.Coherent","SourceRoles.Alone"])
      assert.ok(signature.includes(part),part);
    assert.doesNotMatch(signature,/Passage|Recognizes|Transfer/);
  }
  assert.match(aspectTerms[2],/FormationLaw/);
  assert.doesNotMatch(aspectTerms[2],/NeedsSome|ExplanationBy|total :/);
  assert.match(aspectTerms[3],/NeedsSome/);
  const earlierTerms = await page.evaluate(() => ["byRecognition","twoByRecognition"].map(n =>
    signatures["Ethica.Proofs.II."+n]));
  for (const signature of earlierTerms) {
    assert.match(signature,/Passage/);
    assert.doesNotMatch(signature,/Production|Efficacy|Transfer/);
  }
  for (const i of [2, 3]) assert.match(aspectTerms[i], /I\.Production f/);
  const suppliedRoles = await page.evaluate(() => ["fromRepresentations","fromRoles"].map(n =>
    signatures["Ethica.Proofs.II."+n]));
  for (const signature of suppliedRoles) {
    for (const term of [/Efficacy/,/Passage/,/ExplanationBy/]) assert.match(signature,term);
  }
  assert.match(aspectTerms[4], /IdeaInputs.Reflects/);
  assert.doesNotMatch(choose9, /ThoughtSources/);
  assert.doesNotMatch(aspectTerms[5], /AspectCause|PassNeeds|mindGap/);
  // Uniform recovery belongs to the all-topics test. The last two
  // applications construct their own separated binary inquiry.
  const premises = await page.evaluate(() => {
    const using = term => texts.filter(t => signatures[t.audit.primary].includes(term)).map(t => t.id);
    return [using("III.Distinguishes"), using("V.separatesActual"),
      signatures["Ethica.Proofs.III.identityOfDistinction"], signatures["Ethica.Proofs.III.p8"],
      signatures["Ethica.Proofs.V.p24"],using("V.separatesOn"),using("V.responseContrast")];
  });
  assert.deepEqual(premises[0], []);
  assert.deepEqual(premises[1], []);
  assert.deepEqual(premises[5], ["5.24","5.25","5.26","5.27","5.31","5.32","5.33","5.36","5.37"]);
  assert.deepEqual(premises[6], ["5.39","5.42"]);
  assert.deepEqual(reportUsers("5.36a"),["5.36","5.42"]);
  assert.ok(!dependencies["5.42"].includes("5.36"));
  assert.match(premises[2], /III\.Distinguishes/);
  assert.doesNotMatch(premises[3], /III\.Embodiment/);
  assert.doesNotMatch(premises[4], /Embodiment|Ground|Production|separatesActual/);
  assert.match(premises[4], /V\.separatesOn/);
  assert.match(premises[4], /I\.Divine/);
  await search("V.42");
  await page.locator("#audit").evaluate(el => el.open = true);
  const reportLink = page.locator("#audit").getByRole("button",{name:"II.35 (report)",exact:true});
  assert.equal(await reportLink.getAttribute("title"),"Ethica.Proofs.II.reportError");
  await reportLink.click();
  assert.equal(await page.textContent("#place"),"Part II · Proposition 35");
  assert.equal(await page.isChecked("#primaryOnly"),false);
  assert.match(await page.textContent("#analysis"),/Ethica.Proofs.II.reportError/);
  await page.locator("#audit").evaluate(el => el.open = false);
  for (const [key, expected] of [
    ["II.40",[]],
    ["I.14 (independence)", ["I.7","I.14"]],
    ["II.40 (act)",["I.29 (total)","II.11 (focus)","II.30 (prior ideas)","II.34 (judgment)","II.40"]],
    ["II.43 (occurrence)",["II.7 (analysis)","II.11 (focus)","II.15 (rules)","II.21","II.22 (conditions)","II.22","II.22 (exact test)","II.30 (prior ideas)","II.30","II.34 (local)","II.34 (judgment)","II.43 (certainty)","II.43"]],
    ["II.43 (path)",["I.7","II.12","II.20 (dates)","II.21","II.22 (conditions)","II.22","II.30 (prior ideas)","II.30","II.34 (judgment)","II.40","II.40 (act)","II.43 (occurrence)"]],
    ["V.3 (responses)",["II.21","III.1","III.12 (replay)","III.59"]],
    ["IV.67 (meditation)",["II.21","II.30 (prior ideas)","II.30 (renewal)","II.31","II.31 (corollary)","II.40 (common)","III.9","III.50 (outcomes)","IV.24","IV.26","IV.63 (flight)"]],
    ["IV.68 (birth)",["II.30 (prior ideas)","III.1","III.12 (replay)","III.56 (changes)","III.58 (contributor)","III.59","IV.3 (outsiders)","IV.4 (personal loss)","IV.4","IV.8","IV.24","IV.37","IV.64 (causes)"]],
    ["IV.69 (courage)",["III.11","III.12 (replay)","III.37 (monitor)","III.37","III.58 (contributor)","IV.5","IV.7","IV.65 (comparison)"]],
    ["IV.70 (gifts)",["III.12 (replay)","III.28","III.34","III.42 (attribution)","III.42","IV.8","IV.19","IV.24 (sources)","IV.31","IV.37"]],
    ["IV.71 (thanks)",["II.14 (trials)","II.40 (common)","III.6 (return)","III.11","III.28","IV.8","IV.24 (sources)","IV.31","IV.35","IV.37","IV.46"]],
    ["IV.72 (pact)",["II.38 (mark)","III.1","III.12 (replay)","III.12","III.37 (monitor)","III.59","IV.23","IV.24","IV.31","IV.51 (favor)","IV.59 (movement)"]],
    ["IV.73 (decree)",["IV.37"]],
    ["I.24",[]],
    ["I.24 (production)",["I.24"]],
    ["I.24 (converse)",["I.7","I.18","I.24 (production)"]],
    ["I.24 (accounts)",["I.18","I.24"]],
    ["I.24 (exclusion)",[]],
    ["II.40 (inference)",[]],
    ["III.51 (joint)",["II.14 (trials)","II.17","III.51"]],
    ["IV.33 (joint)",["II.17","III.51","IV.33"]],
    ["IV.50 (aid)",["II.30 (prior ideas)","II.31 (corollary)","III.11","III.12 (replay)","III.27","III.28","III.29 (spectator)","III.29","III.36 (recall)","III.37 (monitor)","IV.8","IV.19","IV.24 (sources)","IV.26","IV.27","IV.37","IV.41","IV.45"]],
    ["IV.51 (favor)",["II.38 (mark)","III.12 (replay)","III.28","III.37 (monitor)","III.58 (contributor)","III.59","IV.8","IV.19","IV.24","IV.37"]],
    ["IV.52 (contentment)",["II.38 (mark)","II.40 (common)","II.43 (certainty)","III.11 (scales)","III.11","III.12 (replay)","III.36 (recall)","III.37 (monitor)","III.53","III.53 (degree)","III.58 (contributor)","IV.24 (sources)","IV.37"]],
    ["IV.53 (passion)",["II.40 (common)","III.1","III.7","III.9 (profile)","III.12 (replay)","III.55","III.56 (changes)","III.59","IV.23","IV.24","IV.26"]],
    ["IV.54 (remorse)",["I.29 (total)","II.35 (freedom)","III.1","III.12 (replay)","III.58 (contributor)","III.59","IV.23","IV.24","IV.53 (passion)"]],
    ["IV.55 (steps)",["IV.48","IV.55"]],
    ["IV.56 (panel)",["II.30 (prior ideas)","II.31 (corollary)","II.40 (common)","II.43 (certainty)","III.1","III.9","IV.20 (credit)","IV.22","IV.23","IV.24","IV.55","IV.55 (steps)"]],
    ["IV.57 (visitors)",["II.14 (trials)","II.16","III.11","III.12 (replay)","III.12 (support)","III.21 (outlook)","III.21 (grades)","III.25 (aim)","III.26 (judgment)","III.36 (recall)","III.37 (monitor)","III.37","III.55","IV.49","IV.55"]],
    ["IV.58 (glory)",["II.12","II.38 (mark)","III.11","III.12 (replay)","III.37 (monitor)","III.53","III.53 (degree)","III.58 (contributor)","IV.37","IV.52 (contentment)"]],
    ["IV.59 (movement)",["II.12","II.21","II.38 (mark)","II.44","III.1","III.9","III.12 (replay)","III.37 (monitor)","III.59","IV.19","IV.23","IV.24"]],
    ["IV.60 (parts)",["II.14 (trials)","II.47 (names)","III.11","III.12 (replay)","III.28","III.37 (monitor)","III.37","IV.5","IV.6","IV.7 (competition)","IV.24 (sources)","IV.38","IV.41","IV.43"]],
    ["IV.61 (breadth)",["III.1","III.28","III.37","III.58 (contributor)","III.59"]],
    ["IV.62 (dates)",["II.21","II.30 (prior ideas)","II.34 (local)","II.34 (judgment)","II.41 (answer)","II.43 (certainty)","II.44","II.44 (eternity)","III.11 (scales)","III.19 (options)"]],
    ["IV.63 (flight)",["III.11 (scales)","III.13 (options)","III.19 (options)","III.28 (means)","III.50 (outcomes)","III.53 (reflection)","III.58 (judgment)","III.59 (diagnosis)","IV.47 (value)","IV.47 (turn)","IV.63"]],
    ["IV.64 (causes)",["II.21","II.29 (profiles)","III.1","III.3 (sensitivity)","III.11","III.12 (replay)","III.37 (monitor)","III.56 (changes)","III.58 (contributor)","III.59","III.59 (withdrawal)","III.59 (failures)","III.59 (interventions)","IV.8"]],
    ["IV.65 (comparison)",["III.11","III.36 (recall)","III.37 (monitor)","III.37","III.56 (changes)","III.58 (contributor)","III.59","IV.8"]],
    ["IV.66 (delay)",["II.34 (report)","III.3 (report)","IV.62","IV.65"]],
    ["V.21",["II.7 (forward)","II.16","II.17","III.12 (replay)","V.21 (duration)"]],
    ["V.34",["II.7 (forward)","II.16","III.1","III.11","III.59","V.21"]],
    ["V.34 (report)",["V.21 (report)"]],
    ["V.23 (constituents)",["II.11 (focus)","II.13 (report)","III.7 (moves)"]],
    ["V.22 (prescription)",["I.16","II.3 (candidates)"]],
    ["V.22",["I.25 (source)","V.22 (prescription)"]],
    ["V.23 (source)",["II.13 (report)","V.22"]],
    ["V.23 (absence)",["I.6","V.21"]],
    ["V.23",["II.8 (dates)","V.23 (source)","V.23 (constituents)","V.23 (absence)"]],
    ["V.23 (lives)",["II.18 (report)","III.8 (dates)","V.21","V.23","V.23 (absence)"]],
    ["V.29",["V.23 (constituents)"]],
    ["V.31",["V.23 (source)","V.23 (absence)","V.29","V.30"]],
    ["V.36 (acts)",["V.23 (source)"]],
    ["V.39",["V.23 (source)"]],
    ["V.21 (duration)",["II.11 (focus)","II.14 (trials)","II.17 (report)","II.17","II.18 (report)","II.18","III.12 (carrier)"]],
    ["IV.45 (mixed)", ["IV.34 (attack)","IV.37 (exchange)","IV.41 (signed)"]],
    ["IV.45", ["II.13 (profiles)","III.11","III.12 (replay)","III.12 (support)","III.28 (body)","III.28","III.29 (spectator)","III.37","III.39 (prospect)","III.39","IV.8","IV.19","IV.37","IV.41"]],
    ["IV.46 (choice)", ["III.43 (addition)","IV.34 (attack)","IV.37 (exchange)","IV.41 (signed)","IV.46 (reception)"]],
    ["IV.46", ["II.14 (trials)","III.11 (counts)","III.12 (carrier)","III.28","III.37 (monitor)","III.37","III.43","III.44","IV.8","IV.19","IV.24 (sources)","IV.37","IV.41","IV.45"]],
    ["IV.47 (affect)", ["III.15 (features)","III.50 (forecast)","IV.47 (value)"]],
    ["IV.47", ["III.11","III.12 (replay)","III.14 (images)","III.15","III.18","III.18 (rules)","III.37 (monitor)","III.50","III.50 (reversal)","IV.5","IV.24 (sources)","IV.41","IV.43"]],
    ["IV.48 (error)", ["IV.52"]],
    ["IV.48", ["II.30 (prior ideas)","II.31 (corollary)","II.34 (judgment)","II.43","III.26 (judgment)","IV.24","IV.24 (sources)","IV.27","IV.55"]],
    ["IV.49 (trust)", ["IV.48 (error)"]],
    ["IV.49", ["II.14 (trials)","II.17","III.12 (replay)","III.12","III.25 (aim)","III.27 (display)","III.29 (spectator)","III.30","III.40 (omission)","IV.55"]],
    ["IV.41 (signed)", []],
    ["IV.41", ["II.14 (trials)","II.47 (names)","III.11","III.12 (replay)","III.12 (support)","III.37 (monitor)","IV.8","IV.24 (sources)","IV.38"]],
    ["IV.42 (minimum)", []],
    ["IV.42", ["II.14 (trials)","III.11","III.12 (replay)","III.12 (support)","III.36 (recall)","III.37 (monitor)","IV.39","IV.41"]],
    ["IV.43 (diversion)", []],
    ["IV.43", ["II.14 (trials)","III.37 (monitor)","IV.3","IV.5","IV.6","IV.7 (calls)","IV.7 (competition)","IV.38","IV.41"]],
    ["IV.44 (magnitude)", []],
    ["IV.44", ["II.14 (trials)","II.16","III.11","III.36 (recall)","III.37 (monitor)","III.37","IV.5","IV.6","IV.7 (competition)","IV.43"]],
    ["IV.37", ["II.14 (trials)","II.30 (prior ideas)","II.38 (mark)","II.46","II.47","II.47 (names)","III.12 (replay)","III.28","III.37 (monitor)","III.37","IV.8","IV.19","IV.24 (sources)","IV.35","IV.36"]],
    ["IV.38", ["II.13 (sensation)","II.14 (trials)","II.14 (responses)","II.14 (settings)","II.34 (local)","II.38 (mark)","III.1","III.12 (replay)","III.12","III.37 (monitor)","IV.23","IV.24","IV.24 (sources)","IV.27"]],
    ["IV.39", ["II.12","II.13 (sensation)","II.14 (trials)","II.14 (settings)","II.19 (supplies)","II.24 (exchange)","II.24","IV.24 (sources)","IV.38"]],
    ["IV.40 (lines)", ["I.29 (total)","II.30 (prior ideas)","III.1","IV.23","IV.24","IV.32 (trials)"]],
    ["IV.40", ["II.30 (prior ideas)","II.31 (corollary)","III.9","IV.24","IV.24 (sources)","IV.26","IV.27","IV.32 (trials)","IV.35","IV.40 (lines)"]],
    ["IV.31 (safeguard)", ["III.6 (moves)","IV.30 (loss)"]],
    ["IV.31", ["II.30 (prior ideas)","II.43 (certainty)","II.43","III.4 (renewal)","III.6 (return)","IV.7 (competition)","IV.30"]],
    ["IV.32 (judgments)", ["II.34 (report)","II.35 (report)","III.3 (report)"]],
    ["IV.32", ["III.1","III.9","III.12 (replay)","III.12","III.37 (monitor)","IV.20 (credit)","IV.23","IV.31"]],
    ["IV.32 (trials)", ["III.12 (replay)","III.37 (monitor)","IV.32"]],
    ["IV.33 (exposure)", ["III.51 (histories)","III.56 (cue)","III.56 (grouping)","III.57 (roles)"]],
    ["IV.33", ["II.17","III.51","IV.32"]],
    ["IV.34 (attack)", ["III.16 (features)","III.27 (display)","III.39 (scale)","III.40 (echo)","III.40 (sources)","III.41 (echo)","III.59 (diagnosis)","IV.30 (loss)"]],
    ["IV.34", ["II.7 (analysis)","II.16","III.5 (transfer)","III.11","III.12 (replay)","III.12","III.27 (display)","III.27","III.28","III.29 (joint)","III.29 (spectator)","III.29","III.31 (attachment)","III.32 (joint)","III.32","III.37 (monitor)","III.39 (prospect)","III.39","III.40 (omission)","III.40","III.48","III.56 (changes)","III.58 (contributor)","III.59","III.59 (withdrawal)"]],
    ["IV.35 (task)", ["II.34 (report)","III.1 (report)","III.3 (report)","IV.32 (judgments)"]],
    ["IV.35", ["II.12","II.14 (responses)","II.16","II.26","II.30 (prior ideas)","II.31 (corollary)","II.34 (local)","II.34 (judgment)","II.40 (common)","II.41","II.43","III.1","III.28","IV.8","IV.19","IV.24","IV.24 (sources)","IV.31","IV.32"]],
    ["IV.36 (student)", ["IV.28 (profile)"]],
    ["IV.36", ["II.30 (prior ideas)","II.30 (warning)","II.47","IV.28","IV.28 (priority)"]],
    ["IV.25", ["II.30 (prior ideas)","II.31 (corollary)","II.44","III.1","III.7","III.9","III.12 (replay)","III.28","III.37 (monitor)","III.37","IV.20 (credit)","IV.21 (act)","IV.21","IV.22"]],
    ["IV.26", ["I.29 (total)","II.24 (local test)","II.30 (prior ideas)","II.31 (corollary)","II.40 (answer)","II.40 (common)","III.1","III.9","IV.23","IV.24","IV.24 (sources)","IV.25"]],
    ["IV.27", ["I.29 (total)","II.30 (prior ideas)","II.31 (corollary)","II.34 (judgment)","II.40 (common)","II.41 (answer)","II.43 (certainty)","II.43","III.1","III.9","IV.24","IV.24 (sources)","IV.26"]],
    ["IV.28", ["II.30 (prior ideas)","II.31 (corollary)","II.40 (common)","II.47","III.9","IV.24","IV.24 (sources)","IV.26","IV.27"]],
    ["IV.28 (priority)", ["II.13 (profiles)","II.30 (prior ideas)","II.47","IV.28"]],
    ["IV.29", ["I.28 (origins)","II.1 (names)","II.6 (roles)","II.10","II.12","II.21","III.1","III.6","III.11","III.12 (replay)","III.37 (monitor)","IV.8","IV.20 (credit)"]],
    ["IV.30", ["III.11","III.12 (replay)","III.36 (recall)","III.37 (monitor)","IV.7 (calls)","IV.7 (competition)","IV.8","IV.29"]],
    ["IV.19 (direction)", ["III.11 (scales)","III.12 (options)","III.13 (options)","III.28 (means)","IV.8 (judgment)"]],
    ["IV.19", ["II.19 (signals)","II.21","II.44","III.1","III.9","III.12 (replay)","III.12","III.13","III.28 (body)","III.28","IV.8"]],
    ["IV.20 (credit)", ["II.30 (prior ideas)","II.31 (corollary)","III.6","III.7","IV.20"]],
    ["IV.20", ["II.30 (prior ideas)","II.31 (corollary)","II.44","III.1","III.4","III.7","III.7 (recovery)","III.36 (recall)","IV.20 (credit)"]],
    ["IV.20 (duration)", ["II.30 (prior ideas)","II.31 (corollary)","III.8","IV.20 (credit)","IV.20"]],
    ["IV.21 (act)", ["II.19 (signals)","II.21","II.31 (corollary)","III.7","III.9","III.37 (monitor)","III.37","IV.20 (credit)","IV.21"]],
    ["IV.21", ["III.11","III.28","III.37 (monitor)","III.58","IV.21 (act)"]],
    ["IV.22 (priority)", ["III.7 (moves)"]],
    ["IV.22", ["II.30 (prior ideas)","II.31 (corollary)","III.7","III.7 (recovery)","IV.20 (credit)","IV.20","IV.21 (act)"]],
    ["IV.23", ["I.29 (total)","II.30 (prior ideas)","II.31 (corollary)","III.1","III.1 (joint)","III.3","IV.20 (credit)"]],
    ["IV.24 (report)", ["III.3 (report)"]],
    ["IV.24", ["II.24 (local test)","II.30 (prior ideas)","II.31 (corollary)","II.40 (common)","III.1","III.9","IV.20 (credit)","IV.22","IV.23"]],
    ["IV.24 (sources)", ["II.30 (prior ideas)","II.31 (corollary)","II.40 (common)","IV.23","IV.24"]],
    ["IV.13", ["II.14 (responses)","II.17","III.12 (carrier)","III.12 (replay)","III.14 (images)","III.18","III.37 (monitor)","III.50","IV.5","IV.9"]],
    ["IV.14", ["II.11 (focus)","III.11","III.12 (replay)","III.36 (recall)","III.37 (monitor)","IV.1","IV.5","IV.7 (calls)","IV.7 (competition)","IV.8"]],
    ["IV.15", ["III.11","III.12 (replay)","III.37 (monitor)","III.37","III.58 (contributor)","III.58","IV.3","IV.5","IV.7 (calls)","IV.7 (competition)","IV.8","IV.14"]],
    ["IV.15 (rivals)", ["III.37 (monitor)","III.37","III.58 (contributor)","III.59","IV.5","IV.7 (calls)","IV.7 (competition)","IV.14","IV.15"]],
    ["IV.16", ["III.11","III.12 (carrier)","III.12 (replay)","III.12 (support)","III.37 (monitor)","III.37","IV.5","IV.7 (competition)","IV.8","IV.9","IV.15"]],
    ["IV.16 (extinction)", ["III.12 (replay)","III.37 (monitor)","III.37","IV.12","IV.16"]],
    ["IV.17", ["III.12 (replay)","III.37 (monitor)","III.37","IV.5","IV.9","IV.12","IV.12 (noon)","IV.14","IV.15","IV.16"]],
    ["IV.18", ["II.44","III.1","III.11","III.12 (support)","III.36 (recall)","III.37 (monitor)","III.37","IV.5","IV.8"]],
    ["IV.7 (calls)", ["III.12 (support)","III.36 (recall)","III.37 (monitor)","IV.5","IV.7 (competition)"]],
    ["IV.7 (competition)", ["II.1 (names)","II.6 (roles)","II.14 (trials)","III.5 (transfer)","III.12 (replay)","III.37 (monitor)","IV.5","IV.7 (calls)"]],
    ["IV.7", ["II.14 (trials)","III.37 (monitor)","IV.5","IV.7 (calls)","IV.7 (competition)"]],
    ["IV.8", ["II.21 (individual)","II.21","II.22","III.1","III.11","III.12 (replay)","III.13 (loss)","III.37 (monitor)","III.53"]],
    ["IV.9", ["II.17","III.11","III.12 (carrier)","III.19","III.36 (recall)","III.37 (monitor)","IV.5"]],
    ["IV.10", ["II.17","III.11","III.19","III.37 (monitor)","IV.5","IV.9"]],
    ["IV.11 (question)", ["III.50"]],
    ["IV.11", ["II.17","III.37 (monitor)","IV.9","IV.11 (question)"]],
    ["IV.12", ["II.17","III.12 (support)","III.15","III.18","III.36 (recall)","III.50","III.56 (changes)","IV.11 (question)"]],
    ["IV.12 (noon)", ["II.17","II.18 (archive)","III.12 (replay)","III.14 (images)","III.18","III.18 (rules)","III.37 (monitor)","III.56 (changes)","IV.5","IV.12"]],
    ["IV.1", ["I.28 (origins)","II.30 (prior ideas)","II.32","II.33","II.34 (local)","II.34 (judgment)","II.35 (judgment)","III.4","III.4 (withdrawal)"]],
    ["IV.1 (forecast)", ["II.14 (trials)","II.14 (responses)","II.17"]],
    ["IV.2 (variation)", ["I.29 (total)","II.30 (prior ideas)","III.1"]],
    ["IV.2", ["I.2","II.11 (focus)","II.30 (prior ideas)","III.1","IV.2 (variation)"]],
    ["IV.2 (loop)", ["III.12 (replay)","III.12","III.21 (outlook)","III.59","IV.2 (variation)"]],
    ["IV.3 (outsiders)", ["II.30 (prior ideas)","III.4","III.4 (withdrawal)","III.5","III.6","IV.3"]],
    ["IV.4 (personal loss)", ["I.29 (total)","III.6 (return)","III.6"]],
    ["IV.4", ["I.16","I.24 (production)","I.34","II.30 (prior ideas)","II.31 (corollary)","III.4 (loss)","III.4","III.4 (withdrawal)","IV.4 (personal loss)","IV.3","IV.3 (outsiders)"]],
    ["IV.4 (ascent)", ["I.28 (origins)","I.29 (total)","II.13 (profiles)","III.4 (renewal)","III.7","IV.3","IV.4"]],
    ["IV.5", ["II.14 (responses)","II.16","III.37 (monitor)","III.37","III.56 (changes)","III.59","III.59 (withdrawal)"]],
    ["IV.6", ["II.14 (trials)","II.14 (responses)","II.16","III.11","III.37 (monitor)","III.59","IV.5"]],
    ["IV.6 (forever)", ["III.37 (monitor)","IV.5","IV.6"]],
    ["IV.6 (passion)", ["III.11","III.59","IV.5","IV.6","IV.6 (forever)"]],
    ["IV.6 (ascent)", ["IV.3","IV.6"]],
    ["III.54", ["II.30 (prior ideas)","III.7","III.9","III.12 (bound)"]],
    ["III.54 (answer)", ["III.7","III.9","III.11","III.12 (replay)","III.12 (support)","III.37 (monitor)","III.54"]],
    ["III.55", ["III.11","III.11 (counts)","III.12 (replay)","III.36 (recall)","III.37 (monitor)","III.54 (answer)"]],
    ["III.55 (censure)", ["III.11","III.11 (counts)","III.30","III.36 (recall)","III.36 (plans)","III.37 (monitor)","III.55"]],
    ["III.56 (changes)", ["III.11","III.12 (replay)","III.37 (monitor)","III.37"]],
    ["III.56", ["II.14 (trials)","II.14 (responses)","II.16","III.15","III.16 (attribution)","III.56 (changes)"]],
    ["III.56 (demands)", ["III.37 (monitor)","III.56 (changes)"]],
    ["III.57", ["III.1","III.37 (monitor)","III.56 (changes)"]],
    ["III.57 (bodies)", ["II.17","III.51","III.51 (uniform)"]],
    ["III.58 (contributor)", ["II.21","II.44","III.1","III.1 (joint)","III.37 (monitor)"]],
    ["III.58", ["II.22","III.11","III.12 (replay)","III.37 (monitor)","III.53","III.58 (contributor)"]],
    ["III.59", ["II.12","II.14 (trials)","II.21","III.1","III.11","III.12 (replay)","III.37 (monitor)","III.56 (changes)","III.58 (contributor)"]],
    ["III.59 (trace)", ["II.30 (prior ideas)","III.1","III.3 (sensitivity)","III.4 (path)","III.12 (replay)","III.12","III.37 (monitor)","III.56 (changes)","III.59 (mental replay)"]],
    ["III.59 (failures)", ["I.29 (total)","III.1","III.3 (sensitivity)","III.11","III.12 (replay)","III.37 (monitor)","III.56 (changes)","III.58 (contributor)","III.59","III.59 (mental replay)","III.59 (trace)"]],
    ["III.59 (interventions)", ["III.1","III.3 (sensitivity)","III.12 (replay)","III.58 (contributor)","III.59","III.59 (trace)","III.59 (failures)"]],
    ["III.59 (mental replay)", ["III.12 (replay)","III.37 (monitor)","III.56 (changes)","III.58 (contributor)","III.58","III.59 (withdrawal)"]],
    ["III.59 (withdrawal)", ["III.11","III.13 (loss)","III.37 (monitor)","III.56 (changes)","III.59"]],
    ["III.49 (portrait)", ["II.35 (freedom)"]],
    ["III.49", ["III.21 (grades)","III.48","III.48 (description)","III.48 (budget)","III.49 (portrait)"]],
    ["III.50", ["II.24 (local test)","III.15","III.18"]],
    ["III.50 (reversal)", ["III.15","III.15 (net)","III.18","III.50"]],
    ["III.51", ["II.12","II.14 (trials)","II.14 (responses)","II.14 (settings)","II.16","II.17","III.27 (display)","III.36 (recall)"]],
    ["III.51 (uniform)", ["II.17","III.51"]],
    ["III.52 (recall)", ["II.17","II.18 (archive)","III.14 (images)","III.15","III.52 (immediate)"]],
    ["III.52", ["II.18 (archive)","III.15","III.52 (recall)"]],
    ["III.52 (delay)", ["III.15","III.52 (recall)"]],
    ["III.53", ["II.14 (trials)","II.21","II.22 (conditions)","II.22","II.22 (removal)","II.43 (certainty)","III.11","III.12 (replay)","III.12 (support)","III.13 (loss)","III.36 (recall)","III.37 (monitor)"]],
    ["III.53 (degree)", ["III.11","III.12 (replay)","III.36 (recall)","III.37 (monitor)","III.53"]],
    ["III.53 (routes)", ["III.11","III.12 (replay)","III.12 (support)","III.36 (recall)","III.37 (monitor)","III.53","III.53 (degree)"]],
    ["III.42 (venues)", ["II.11 (focus)","III.9","III.11","III.12 (replay)","III.12","III.28","III.29 (spectator)","III.42 (attribution)","III.42","III.42 (beginning)"]],
    ["III.43 (reply)", ["III.29","III.30","III.34","III.37","III.40 (omission)","III.40","III.41"]],
    ["III.43", ["III.11","III.11 (counts)","III.27 (display)","III.27","III.34","III.36 (recall)","III.37 (monitor)","III.37","III.40 (omission)","III.40","III.43 (reply)"]],
    ["III.44", ["III.11","III.11 (counts)","III.34","III.36 (recall)","III.37 (monitor)","III.37","III.38","III.43 (reply)","III.43"]],
    ["III.44 (overlap)", ["III.37 (monitor)","III.44"]],
    ["III.45 (target)", ["III.27 (display)","III.27","III.34","III.40 (omission)","III.40"]],
    ["III.45", ["II.21","III.12 (replay)","III.12","III.13 (loss)","III.13","III.19","III.21 (outlook)","III.21 (grades)","III.21","III.22","III.40 (omission)","III.40","III.45 (target)"]],
    ["III.46", ["III.14 (images)","III.15","III.16 (similarity)","III.16","III.48"]],
    ["III.47 (inhibition)", ["I.2","II.17","III.27 (display)","III.27","III.36 (recall)"]],
    ["III.47", ["III.12 (replay)","III.20","III.21 (outlook)","III.23 (outlook)","III.23","III.27 (display)","III.47 (inhibition)"]],
    ["III.48 (description)", ["III.21 (grades)","III.22 (role)","III.22","III.48"]],
    ["III.48 (budget)", ["III.48","III.48 (description)","III.49 (shares)"]],
    ["III.37 (monitor)", ["II.14 (trials)","II.16","II.21","III.5","III.9","III.11","III.12 (replay)","III.12","III.34"]],
    ["III.37", ["III.11 (scales)","III.28","III.36 (recall)","III.37 (monitor)"]],
    ["III.38 (blockage)", ["III.11","III.12 (carrier)","III.12 (replay)","III.13 (loss)","III.36 (recall)","III.37 (monitor)","III.37"]],
    ["III.38", ["III.13 (loss)","III.21 (outlook)","III.33","III.36 (recall)","III.37 (monitor)","III.37","III.38 (blockage)"]],
    ["III.39 (prospect)", ["III.12 (replay)","III.12 (support)","III.28","III.29 (spectator)","III.33","III.37"]],
    ["III.39", ["II.17","III.11","III.11 (counts)","III.12 (replay)","III.12 (support)","III.14 (images)","III.28","III.29 (spectator)","III.30","III.37 (monitor)","III.37","III.39 (prospect)"]],
    ["III.40 (omission)", ["II.17","III.27 (display)","III.27","III.29 (joint)","III.30","III.34","III.48"]],
    ["III.40", ["III.40 (omission)"]],
    ["III.41 (stranger)", ["II.17","III.15","III.16 (attribution)","III.16","III.27 (display)","III.27","III.34","III.36 (recall)"]],
    ["III.41", ["III.40 (omission)","III.40","III.41 (stranger)"]],
    ["III.42 (attribution)", ["II.14 (trials)","III.11","III.12 (replay)","III.12","III.13 (loss)","III.19","III.27 (display)","III.29 (spectator)","III.33","III.34 (report)","III.34"]],
    ["III.42", ["III.11","III.12 (replay)","III.19","III.33","III.36 (recall)","III.42 (attribution)"]],
    ["III.42 (beginning)", ["III.11","III.12 (replay)","III.12","III.28","III.29 (spectator)","III.34","III.42 (attribution)"]],
    ["III.42 (message)", ["III.12 (replay)","III.42 (attribution)","III.42","III.42 (beginning)"]],
    ["III.5 (network)", ["II.30 (prior ideas)","III.4","III.4 (withdrawal)"]],
    ["III.35 (tie)", ["III.11","III.12 (replay)","III.12","III.19","III.32 (joint)","III.32"]],
    ["III.35", ["II.18 (archive)","III.12 (replay)","III.21 (outlook)","III.23 (outlook)","III.23","III.27 (display)","III.28","III.29 (joint)","III.29 (spectator)","III.31 (attachment)","III.31","III.35 (tie)"]],
    ["III.35 (loss)", ["III.21 (outlook)","III.21 (grades)","III.27 (display)","III.34","III.35"]],
    ["III.36 (wish)", ["II.21","III.9","III.11","III.12 (support)","III.15","III.15 (desire)"]],
    ["III.36", ["III.14 (images)","III.15","III.28","III.36 (wish)"]],
    ["III.36 (absence)", ["II.17","III.11","III.15","III.15 (net)","III.19"]],
    ["III.31 (attachment)", ["III.27 (display)","III.29 (joint)","III.48"]],
    ["III.31", ["II.18 (archive)","III.29 (spectator)","III.31 (attachment)"]],
    ["III.31 (linked)", ["III.29 (spectator)","III.31 (attachment)","III.31"]],
    ["III.31 (emulation)", ["III.27 (emulation)","III.31"]],
    ["III.32 (joint)", ["III.27 (emulation)","III.28 (body)"]],
    ["III.32", ["III.12 (replay)","III.12","III.25","III.28","III.29 (spectator)","III.29","III.31 (attachment)","III.32 (joint)"]],
    ["III.33", ["III.12 (replay)","III.12","III.19","III.28","III.29 (spectator)","III.29","III.30"]],
    ["III.34 (report)", ["III.28","III.30","III.33"]],
    ["III.34", ["III.11 (scales)","III.11","III.12 (replay)","III.12","III.19","III.21 (outlook)","III.27 (display)","III.27","III.28","III.29 (spectator)","III.33","III.34 (report)","III.34 (comparison)"]],
    ["III.34 (intervals)", ["III.11 (scales)","III.28","III.34 (report)","III.34"]],
    ["I.30 (direct)", ["I.30"]],
    ["I.30 (finite)", ["I.30"]],
    ["I.30 (growth)", ["I.9","I.30"]],
    ["I.30 (natures)", ["I.19"]],
    ["I.31 (act)", ["I.30 (direct)"]],
    ["I.31 (gap)", ["I.7","I.31 (requirement)"]],
    ["I.31 (bearer)", ["I.10"]],
    ["I.31", ["I.10","I.16 (coverage)","I.24","I.31 (contrast)","I.31 (bearer)"]],
    ["I.32 (exercise)", ["I.29"]],
    ["I.32 (suppliers)", ["I.28","I.32 (exercise)","I.32 (event)"]],
    ["I.32 (eternal)", ["I.21","I.22","I.23"]],
    ["I.32", ["I.31","I.32 (exercise)","I.32 (suppliers)","I.32 (eternal)"]],
    ["I.32 (histories)", ["I.31 (requirement)","I.29 (total)","I.28 (origins)"]],
    ["I.32 (operation)", ["I.31","I.32 (histories)"]],
    ["II.1 (acts)", ["I.31 (contrast)","I.31 (bearer)","II.1 (names)"]],
    ["II.1 (common)", ["I.10","I.25","I.25 (generation)","II.1 (rules)"]],
    ["II.1", ["II.1 (common)","II.1 (rules)"]],
    ["II.1 (regress)", ["II.1 (common)","II.1 (growth)"]],
    ["II.2", ["II.1"]],
    ["II.2 (names)", ["II.1 (names)"]],
    ["II.3 (analysis)", ["I.25 (generation)"]],
    ["II.3 (formation)", ["II.3 (analysis)","I.25 (generation)"]],
    ["II.3 (obstruction)", ["I.35 (concept)"]],
    ["II.3", ["I.16","I.18","I.34","I.35","II.1","II.3 (formation)"]],
    ["II.3 (candidates)", ["I.16","I.18","I.35 (ability)"]],
    ["II.4 (candidates)", ["I.4","II.3 (candidates)"]],
    ["II.4 (profiles)", ["I.9"]],
    ["II.4 (content)", ["I.30","II.3","II.4 (profiles)"]],
    ["II.4", ["II.4 (content)"]],
    ["II.5 (roles)", ["II.1 (names)","II.6 (roles)"]],
    ["II.5 (thought)", ["II.1","II.6 (mode)"]],
    ["II.5", ["II.3","II.5 (thought)"]],
    ["II.6 (roles)", ["I.18","II.6 (exclusion)"]],
    ["II.6 (source)", ["I.25 (generation)"]],
    ["II.6 (mode)", ["I.18","II.6 (source)"]],
    ["II.6 (contrast)", ["I.31 (contrast)"]],
    ["II.6 (survival)", ["II.6 (source)"]],
    ["II.6", ["I.25","II.6 (assignment)","II.6 (mode)"]],
    ["III.28 (body)", ["II.7 (analysis)","II.11 (focus)","II.14 (trials)","III.11","III.12 (replay)","III.13 (loss)","III.25 (aim)"]],
    ["III.28", ["III.12 (replay)","III.25","III.28 (body)"]],
    ["III.28 (remedy)", ["III.12 (support)","III.20","III.28"]],
    ["III.29 (joint)", ["III.27"]],
    ["III.29 (spectator)", ["III.12","III.27 (display)","III.27","III.29 (joint)"]],
    ["III.29", ["III.12 (replay)","III.28","III.29 (joint)","III.29 (spectator)"]],
    ["III.30 (agency)", ["II.19 (signals)","II.21","II.23 (transfer)"]],
    ["III.30", ["II.14 (trials)","II.17","III.27 (display)","III.27","III.30 (agency)"]],
    ["III.25 (aim)", ["II.18 (archive)","III.6 (return)","III.9","III.12 (support)","III.12 (replay)","III.12"]],
    ["III.25", ["II.21","III.11","III.12 (replay)","III.12","III.13 (loss)","III.13","III.19","III.21 (grades)","III.21","III.22 (role)","III.25 (aim)"]],
    ["III.26", ["II.14 (trials)","III.6 (return)","III.9","III.11","III.12 (support)","III.13 (request)","III.13","III.21 (outlook)","III.23","III.25 (aim)"]],
    ["III.26 (judgment)", ["III.21 (outlook)","III.21 (grades)","III.26"]],
    ["III.27 (marks)", ["II.14 (responses)","II.16","III.12 (carrier)","III.12"]],
    ["III.27", ["II.14 (trials)","II.14 (responses)","II.16","II.17","III.12 (carrier)","III.27 (display)","III.27 (marks)"]],
    ["III.27 (emulation)", ["II.19 (signals)","II.21","II.23 (transfer)","III.12 (support)","III.15 (desire)"]],
    ["III.21 (grades)", ["III.11","III.19","III.21 (outlook)","III.23 (outlook)"]],
    ["III.21", ["II.21","III.11","III.12","III.13","III.19","III.21 (grades)","III.21 (uniform)"]],
    ["III.21 (uniform)", ["III.21 (grades)","III.21"]],
    ["III.22 (role)", ["III.21 (outlook)","III.21 (grades)","III.22","III.48"]],
    ["III.22", ["II.21","III.11","III.12","III.13","III.15","III.16","III.19","III.21 (outlook)","III.21 (grades)","III.21","III.22 (role)","III.48"]],
    ["III.23", ["II.17","II.18 (archive)","III.11","III.12 (carrier)","III.12 (replay)","III.13 (loss)","III.13","III.20 (release)","III.20","III.21 (outlook)","III.21 (grades)"]],
    ["III.23 (uniform)", ["III.21 (outlook)","III.21 (grades)","III.21 (uniform)","III.23"]],
    ["III.23 (imitation)", ["III.21 (outlook)","III.21 (grades)","III.27 (display)"]],
    ["III.24 (levels)", ["III.21 (grades)","III.22 (role)","III.23"]],
    ["III.24", ["III.12 (replay)","III.20","III.21 (outlook)","III.21 (grades)","III.22 (role)","III.22","III.23","III.24 (levels)","III.48"]],
    ["III.17", ["II.12","II.14 (trials)","II.17","III.11","III.15","III.16"]],
    ["III.17 (weights)", ["III.17"]],
    ["III.18", ["II.17","III.15","III.16"]],
    ["III.18 (rules)", ["III.11","III.14","III.18"]],
    ["III.19", ["II.14 (trials)","II.16","II.17","II.21","III.6 (return)","III.11","III.12 (support)","III.12","III.13"]],
    ["III.19 (baseline)", ["III.11","III.19","III.36 (recall)"]],
    ["III.20 (release)", ["II.14 (trials)","III.11","III.12 (support)","III.13 (loss)","III.19"]],
    ["III.20", ["II.14 (trials)","II.17","II.21","III.11","III.12","III.13 (request)","III.13","III.20 (release)"]],
    ["III.14 (images)", ["II.17","II.18 (archive)","II.18"]],
    ["III.14", ["II.12","II.17","III.11","III.14 (images)"]],
    ["III.15", ["II.12","II.14 (trials)","II.17","II.18 (archive)","III.11","III.14 (images)","III.14"]],
    ["III.15 (net)", ["III.15","III.36 (recall)"]],
    ["III.15 (desire)", ["II.21","III.9","III.12 (support)","III.15"]],
    ["III.16 (similarity)", ["II.17"]],
    ["III.16 (attribution)", ["II.14 (trials)","II.17","III.15","III.48"]],
    ["III.16", ["II.14 (trials)","III.15","III.16 (similarity)","III.16 (attribution)"]],
    ["III.12 (carrier)", ["II.7 (analysis)","II.12","II.14 (trials)","II.16","II.17","II.18"]],
    ["III.12 (replay)", ["II.12","II.14 (trials)","II.16","III.11","III.12 (carrier)"]],
    ["III.12 (support)", ["II.14 (responses)","II.16","II.19 (signals)","II.21","II.23 (transfer)","III.6 (return)","III.9","III.11","III.12 (carrier)","III.12 (replay)"]],
    ["III.12", ["II.16","II.17","II.21","III.11","III.12 (carrier)","III.12 (replay)","III.12 (support)"]],
    ["III.12 (bound)", ["II.12","II.17","III.6 (return)","III.9","III.12 (support)"]],
    ["III.12 (duration)", ["II.17","III.6 (return)","III.9","III.12 (bound)"]],
    ["III.13 (fade)", ["II.14 (trials)","II.17"]],
    ["III.13 (memory)", ["II.17","II.18 (archive)","II.18"]],
    ["III.13 (loss)", ["II.14 (trials)","II.17","III.11","III.12 (carrier)","III.12 (replay)","III.13 (fade)","III.36 (recall)"]],
    ["III.13 (recovery)", ["II.14 (trials)","II.17","III.11","III.12 (replay)","III.13 (fade)","III.13 (loss)"]],
    ["III.13 (request)", ["II.18 (archive)","III.6 (return)","III.9","III.12 (support)"]],
    ["III.13", ["II.17","II.18 (archive)","II.21","III.11","III.12 (replay)","III.12","III.13 (loss)","III.13 (recovery)","III.13 (request)"]],
    ["III.9", ["II.19 (signals)","II.21","II.23 (transfer)","III.1","III.6 (withdrawal)","III.7","III.8"]],
    ["III.9 (access)", ["II.22","II.23","III.9"]],
    ["III.9 (profile)", ["II.21","III.1","III.9"]],
    ["III.9 (origins)", ["II.21","II.22 (exact test)","III.1","III.3 (body)","III.3","III.3 (parallel)","III.9"]],
    ["III.10", ["II.11 (focus)","II.13 (profiles)","III.4","III.5"]],
    ["III.10 (affirmation)", ["II.11 (focus)","II.12","II.13 (profiles)","III.7","III.10"]],
    ["III.10 (judgment)", ["II.12"]],
    ["III.10 (variation)", ["II.9 (events)","II.11 (focus)","II.13 (profiles)","III.4","III.5","III.10"]],
    ["III.11", ["II.7 (analysis)","II.9 (events)","II.12","II.14 (trials)"]],
    ["III.1", ["I.29 (total)","I.36 (observations)","II.12","II.44"]],
    ["III.1 (joint)", ["II.34 (judgment)","II.35 (judgment)","II.44","III.1"]],
    ["III.1 (counts)", ["III.1"]],
    ["III.2 (classes)", ["I.6","II.6 (roles)","II.43"]],
    ["II.8 (calendar)", ["II.20 (chains)"]],
    ["II.8 (expression)", ["I.16","I.18","II.7 (forward)"]],
    ["II.8 (dates)", ["II.8 (expression)"]],
    ["II.8 (mode)", ["II.6","II.6 (source)"]],
    ["II.8 (transfer)", ["I.19","II.7 (forward)","II.8 (mode)"]],
    ["II.8", ["II.3","II.8 (mode)","II.8 (transfer)"]],
    ["II.8 (dates compared)", ["II.3","II.7","II.8 (transfer)"]],
    ["II.11 (mode)", ["II.8 (dates)","II.8 (calendar)","II.11 (focus)"]],
    ["III.2", ["II.11 (mode)","II.21","II.43","III.2 (classes)"]],
    ["III.2 (gap)", ["I.31 (gap)","II.21","III.2 (classes)"]],
    ["III.2 (calculation)", ["II.6 (roles)","II.43","III.2 (classes)"]],
    ["III.2 (chains)", ["I.33 (observations)","III.2 (classes)"]],
    ["III.2 (motion)", ["I.28 (origins)","II.43","III.2 (classes)"]],
    ["III.2 (decree)", ["II.7 (analysis)","II.49 (verdict)","II.49 (pairs)","III.2 (dates)"]],
    ["III.3", ["I.29 (total)","I.33 (observations)","II.7 (forward)","II.15 (rules)","III.1"]],
    ["III.3 (strict)", ["II.15 (strict)","II.24","III.3"]],
    ["III.3 (body)", ["III.3","III.7 (parts)","IV.23"]],
    ["III.3 (parallel)", ["I.33 (observations)","II.7 (forward)","II.21 (individual)","III.1","III.3 (encounter)","III.3 (thought)","III.7 (parts)","III.9 (origins)"]],
    ["III.3 (thought)", ["II.24 (local test)","III.1","III.3 (encounter)","III.7 (parts)","III.9 (origins)"]],
    ["III.3 (encounter)", ["II.21 (reflection)","II.26","II.29 (profiles)","II.38","III.1","III.3 (body)","III.3","III.7 (parts)"]],
    ["III.3 (hidden)", ["I.29 (total)","III.1"]],
    ["III.3 (sensitivity)", ["I.16","III.1","III.2"]],
    ["III.4", ["I.28 (origins)","III.4 (renewal)"]],
    ["III.4 (withdrawal)", ["I.28 (origins)","II.31","III.4"]],
    ["III.5", ["III.4","III.5 (parts)"]],
    ["III.6 (actions)", ["I.33 (observations)","III.6 (withdrawal)","III.6"]],
    ["III.6 (partners)", ["II.7 (analysis)","II.32","II.34 (local)","II.34 (judgment)","III.6 (withdrawal)","III.6"]],
    ["III.6 (challenge)", ["I.34","III.4 (renewal)","III.5 (parts)"]],
    ["III.6 (exchange)", ["I.28 (origins)","III.6 (challenge)"]],
    ["III.6", ["III.6 (withdrawal)","III.6 (challenge)"]],
    ["III.6 (bypass)", ["I.28 (origins)","I.36 (observations)","III.5","III.6"]],
    ["III.7", ["I.29 (total)","I.33 (observations)","I.36 (observations)","III.6","III.6 (withdrawal)"]],
    ["III.7 (constitution)", ["I.29 (total)","I.33 (observations)","III.7"]],
    ["III.7 (parts)", ["I.29 (total)","I.33 (total)","II.7 (forward)","II.15 (rules)","II.15 (strict)","II.24","III.6","III.7","III.7 (constitution)"]],
    ["III.7 (recovery)", ["I.27 (complete cause)","I.29 (total)","III.6","III.7"]],
    ["III.8", ["III.4 (renewal)","III.6 (withdrawal)","III.6"]],
    ["III.8 (unimpeded)", ["I.28 (origins)","II.30","III.4","III.8"]],
    ["III.8 (limit)", ["II.13 (profiles)","II.30","II.31","III.8 (unimpeded)"]],
    ["II.45", ["I.18","I.19","I.24 (production)","II.6 (roles)","II.7 (forward)","II.8 (expression)"]],
    ["II.45 (duration)", ["I.28 (origins)","II.45"]],
    ["II.46", ["II.45"]],
    ["II.46 (queries)", ["II.46"]],
    ["II.46 (contact)", ["II.38","II.46"]],
    ["II.47", ["II.13 (profiles)","II.21","II.46"]],
    ["II.47 (encounter)", ["II.22","II.23 (transfer)","II.47"]],
    ["II.47 (names)", ["II.41 (answer)","II.46"]],
    ["II.49 (replay)", ["II.41 (answer)","II.48 (absence)"]],
    ["II.49 (certainty)", ["II.41","II.43"]],
    ["II.49 (evening)", ["II.44 (evening)"]],
    ["II.40 (answer)", ["II.34 (judgment)","II.40 (common)"]],
    ["II.40 (common)", ["II.38","II.39"]],
    ["II.41", ["II.35 (judgment)","II.41 (answer)"]],
    ["II.41 (answer)", ["II.40 (answer)","II.40 (common)"]],
    ["II.42", ["II.34 (local)","II.41"]],
    ["II.43", ["I.29 (total)","II.20 (dates)","II.21","II.34 (judgment)","II.43 (certainty)"]],
    ["II.44", ["I.16","I.29 (total)","II.41 (answer)"]],
    ["II.44 (eternity)", ["I.19","II.44"]],
    ["II.44 (evening)", ["II.17","II.18"]],
    ["II.32", ["II.7 (analysis)"]],
    ["II.32 (representatives)", ["II.7 (analysis)"]],
    ["II.33 (retention)", ["II.7 (forward)"]],
    ["II.33 (scope)", ["II.32 (representatives)","II.33 (retention)"]],
    ["II.33", ["II.32","II.33 (retention)"]],
    ["II.34 (tests)", ["II.8 (calendar)","II.9 (occurrence)","II.15 (necessity)"]],
    ["II.34", ["II.11 (first act)","II.32","II.34 (tests)"]],
    ["II.34 (scale)", ["II.7 (analysis)","II.14 (replacement)","II.15 (extra input)","II.22 (direct input)","II.34 (tests)","II.34"]],
    ["II.35", ["II.12 (input)","II.33","II.34 (tests)"]],
    ["II.35 (correction)", ["II.12 (input)","II.14 (replacement)","II.22 (direct input)","II.34 (scale)","II.35","III.3 (sensitivity)"]],
    ["II.34 (judgment)", ["II.7 (analysis)","I.29 (total)","II.11 (focus)","II.30 (prior ideas)","II.34 (local)"]],
    ["II.35 (judgment)", ["II.33","II.34 (local)"]],
    ["II.35 (encounter)", ["II.28 (profiles)","II.35 (judgment)"]],
    ["II.35 (freedom)", ["I.29 (total)"]],
    ["II.36", ["I.26","II.32","II.36 (self)"]],
    ["II.36 (self)", ["II.15 (sufficiency)"]],
    ["II.36 (two perceptions)", ["II.14 (replacement)","II.15 (extra input)","II.34 (scale)","II.35 (correction)","II.36"]],
    ["II.36 (total)", ["I.27 (complete cause)","I.29 (total)","II.6 (roles)","II.32","II.36 (other ideas)"]],
    ["II.37", ["II.11 (object)"]],
    ["II.37 (inseparable)", ["II.37 (separation)","II.37"]],
    ["II.38", ["II.26","II.38 (mark)"]],
    ["II.39", ["II.13 (profiles)","II.38 (mark)","II.38"]],
    ["II.39 (aptitude)", ["II.14 (trials)","II.39"]],
    ["II.10",["I.7"]],
    ["II.10 (price)",["I.10","I.31 (bearer)","II.1"]],
    ["II.10 (essence)",["II.10","II.10 (modes)","II.10 (price)"]],
    ["II.10 (comparison)",["II.8","II.10","II.10 (price)","II.10 (essence)"]],
    ["II.11 (priority)",["II.10"]],
    ["II.11 (focus)",["II.11 (priority)"]],
    ["II.11 (first act)",["II.11 (omissions)"]],
    ["II.11 (object)",["II.10 (modes)","II.11 (first act)","II.11 (mode)","II.20 (chains)"]],
    ["II.11",["I.21","I.22","II.11 (object)"]],
    ["II.11 (limits)",["II.8","II.11 (object)","II.11"]],
    ["II.12 (input)",["I.26","II.9 (occurrence)","II.11 (mode)","III.3 (sensitivity)"]],
    ["II.12 (mind)",["II.11 (object)","II.12 (input)"]],
    ["II.12 (exercise)",["II.9 (occurrence)"]],
    ["II.12 (contrast)",["II.8","II.9 (test)","II.9 (limits)","II.12 (mind)"]],
    ["II.12",["II.9 (events)","II.9 (sufficiency)","II.11 (focus)"]],
    ["II.13 (production)",["I.18","III.3 (sensitivity)"]],
    ["II.13 (kinds)",["I.36","II.11 (object)","II.12 (input)","II.13 (production)"]],
    ["II.13 (presence)",["II.9 (occurrence)","II.12 (input)"]],
    ["II.13",["II.11 (first act)","II.11 (object)","II.13 (kinds)","II.13 (presence)"]],
    ["II.13 (profiles)",["I.34","II.12","II.13 (sensation)","II.13 (effects)"]],
    ["II.13 (joint)",["II.12","II.13 (variation)"]],
    ["II.13 (report)",["II.11 (focus)","II.12 (report)"]],
    ["II.14 (report)",["II.12 (report)","II.13 (report)"]],
    ["II.14",["II.13","II.14 (dates)"]],
    ["II.14 (dates)",["II.12 (input)"]],
    ["II.14 (replacement)",["II.13","II.14"]],
    ["II.14 (trials)",["II.12","II.13 (sensation)"]],
    ["II.14 (responses)",["II.14 (trials)"]],
    ["II.14 (settings)",["II.14 (trials)","II.14 (responses)"]],
    ["II.14 (reversal)",["II.14 (trials)","III.11 (trials)"]],
    ["II.14 (extension)",["II.14 (trials)","II.14 (reversal)"]],
    ["II.15",["II.13","II.8 (expression)","II.15 (necessity)","II.15 (sufficiency)","II.15 (constituents)"]],
    ["II.15 (constituents)",["II.15 (necessity)"]],
    ["II.15 (sufficiency)",["II.15 (necessity)"]],
    ["II.15 (extra input)",["II.13","II.15","II.15 (necessity)","II.15 (sufficiency)"]],
    ["II.15 (rules)",["II.7 (forward)","II.8 (expression)","II.13 (profiles)","II.15 (formation)"]],
    ["II.15 (strict)",["II.15 (rules)","II.15 (components)","II.15 (last step)"]],
    ["II.24 (strict)",["II.15 (strict)","II.24"]],
    ["II.24 (constitutive acts)",["II.13","II.15 (necessity)","II.15 (constituents)"]],
    ["II.24 (additional inputs)",["II.24 (constitutive acts)","II.15 (sufficiency)"]],
    ["II.24 (two parts)",["II.24 (constitutive acts)","II.24 (additional inputs)","II.15 (extra input)"]],
    ["II.15 (components)",["II.7 (forward)","II.8 (expression)"]],
    ["II.15 (ancestry)",["II.7 (analysis)","II.15 (last step)"]],
    ["III.11 (scales)",["II.14 (report)"]],
    ["II.16 (contact)",["II.12 (input)","II.14","II.15 (necessity)","II.16"]],
    ["II.16 (three inputs)",["II.14 (replacement)","II.16 (contact)","II.17 (absence)"]],
    ["II.17 (absence)",["II.8 (calendar)","II.9 (occurrence)","II.16 (contact)"]],
    ["II.17 (exchange)",["II.14","II.16 (contact)","II.16 (three inputs)","II.17 (absence)","II.17 (distinctions)"]],
    ["II.17 (history)", ["II.7 (forward)","II.16","II.16 (contact)"]],
    ["II.17 (causal chain)", ["II.7 (analysis)","II.8 (calendar)"]],
    ["II.17 (every visitor)", ["II.17 (history)","II.17 (causal chain)","II.17 (exchange)"]],
    ["II.17", ["II.12","II.16"]],
    ["II.17 (duration)", ["II.17"]],
    ["II.17 (return)", ["II.17","II.17 (motion)"]],
    ["II.18 (appearance)", ["II.17 (report)","II.18 (report)"]],
    ["II.18 (companions)",["III.3 (sensitivity)"]],
    ["II.18 (cue test)",["II.17 (distinctions)"]],
    ["II.18 (immediate)",["II.17 (history)","II.18 (cue test)","II.16 (contact)","II.18 (companions)","II.15 (necessity)"]],
    ["II.18 (selection)",["II.17 (exchange)","II.18 (companions)","II.18 (immediate)"]],
    ["II.18 (ambiguity)",["II.18 (cue test)","II.18 (selection)","II.16 (contact)"]],
    ["II.18", ["II.17","II.18 (archive)"]],
    ["II.19 (supplies)", ["II.9 (events)"]],
    ["II.19 (contributors)", ["II.12 (input)","II.15 (necessity)","II.16 (contact)","III.3 (sensitivity)"]],
    ["II.19 (first act)", ["II.11 (object)","II.14 (dates)"]],
    ["II.19 (changes)", ["II.8 (calendar)","II.9 (occurrence)","II.12 (input)","II.16","II.17 (causal chain)"]],
    ["II.19", ["II.13","II.19 (contributors)","II.19 (first act)","II.19 (changes)"]],
    ["II.19 (two reports)", ["II.13","II.15 (extra input)","II.19 (first act)","II.19"]],
    ["II.19 (signals)", ["II.13 (profiles)","II.17","II.19 (interruption)"]],
    ["II.19 (positive evidence)", ["II.19 (signals)"]],
    ["II.7 (names)", []],
    ["II.7 (identity)", ["II.7 (converse)","II.19 (two reports)","II.14 (replacement)"]],
    ["II.7 (converse)", ["II.7 (analysis)","II.7 (forward)"]],
    ["II.7 (biconditional)", ["II.7 (converse)","II.7 (analysis)"]],
    ["II.7 (acts)", ["II.7 (biconditional)","II.7"]],
    ["II.7", ["I.6","II.7 (forward)","II.7 (inputs)","III.3 (sensitivity)"]],
    ["II.7 (analysis)", ["II.7 (forward)"]],
    ["II.7 (source)", ["I.18"]],
    ["II.7 (contents)", ["II.7","II.7 (analysis)"]],
    ["II.7 (models)", ["II.5","II.7","II.7 (analysis)","II.7 (contents)"]],
    ["II.9 (shared inputs)", ["III.3 (sensitivity)"]],
    ["II.9 (paired chains)", ["I.21","I.26","I.28","II.9 (occurrence)"]],
    ["II.9", ["II.6","II.7 (forward)","II.9 (shared inputs)","II.9 (paired chains)"]],
    ["II.9 (limits)", ["II.6","II.9 (paths)","II.9 (shared inputs)","II.9 (paired chains)"]],
    ["II.9 (choice)", ["I.21","I.28 (origins)","II.6 (roles)","II.7 (forward)","II.8 (dates)"]],
    ["II.9 (all sources)", ["II.9 (choice)"]],
    ["II.9 (comparison)", ["II.8 (calendar)","II.9 (choice)","II.11 (mode)"]],
    ["II.9 (selection)", ["II.9 (comparison)"]],
    ["II.9 (paths)", ["I.28 (origins)","II.6 (roles)","II.7 (analysis)","II.9 (selection)"]],
    ["II.20 (chains)", ["II.7 (analysis)","II.9 (choice)"]],
    ["II.20 (comparison)", ["II.9 (comparison)","II.20 (chains)"]],
    ["II.20 (dates)", ["II.9 (occurrence)"]],
    ["II.30 (ideas)", ["II.9 (all sources)","II.30 (one date)"]],
    ["II.30 (one date)", ["II.9 (choice)","II.13 (report)"]],
    ["II.30 (past)", ["II.30 (prior ideas)"]],
    ["II.30 (governed acts)", ["II.13","II.30 (prior ideas)"]],
    ["II.31 (fixed perceptions)", ["II.13","II.28 (inputs)","II.30 (governed acts)","II.30 (prior ideas)"]],
    ["II.30 (calendars)", ["II.13 (profiles)","II.30 (past)"]],
    ["I.29 (selection)", ["I.29 (total)"]],
    ["II.31 (two dates)", ["I.29 (selection)","II.30 (prior ideas)","II.31 (corollary)","II.31 (comparison)","II.43"]],
    ["II.31 (same rule)", ["I.29 (total)","II.30 (prior ideas)","II.30","II.30 (calendars)","II.31 (corollary)","II.31 (comparison)","II.31 (two dates)","II.43"]],
    ["II.30 (access)", ["II.11 (focus)","II.31 (comparison)","II.31 (same rule)","II.40"]],
    ["II.31 (explanation)", ["II.30 (prior ideas)","II.31 (comparison)","II.31 (two dates)","II.31 (same rule)","II.40","II.40 (act)","II.30 (access)"]],
    ["II.30 (sources)", ["II.9 (events)","II.12","II.24 (local test)","II.30 (open dates)"]],
    ["II.30 (joint inputs)", ["II.24 (local test)","II.30 (prior ideas)","II.30 (open dates)","II.30 (warning)","II.30 (sources)"]],
    ["II.31 (contributors)", ["I.29 (selection)","II.13 (profiles)","II.20 (choices)","II.30 (prior ideas)","II.30 (open dates)","II.30 (sources)","II.30 (joint inputs)","II.31 (corollary)"]],
    ["II.31 (comparison)", ["II.9 (all sources)","II.30 (calendars)"]],
    ["II.20 (source)", ["II.15 (necessity)","II.15 (sufficiency)"]],
    ["II.20 (suppliers)", ["I.26","II.8 (calendar)","II.12 (input)","II.13","II.19 (contributors)","II.20 (source)"]],
    ["II.20 (omission)", ["II.15 (extra input)","II.19 (two reports)","II.20 (source)","II.20 (suppliers)"]],
    ["II.20 (aligned)", ["I.26","II.6","II.9","II.9 (shared inputs)"]],
    ["II.20", ["II.11 (focus)","II.13 (profiles)","II.20 (aligned)"]],
    ["II.20 (obstruction)", ["II.9 (paired chains)","II.9 (shared inputs)"]],
    ["II.20 (choices)", ["II.3 (candidates)","II.11 (focus)","II.13 (profiles)","II.20 (chains)"]],
    ["II.21 (union)", ["II.8 (calendar)","II.11 (object)","II.21 (individual)"]],
    ["II.22 (exercise)", ["II.8 (calendar)","II.12 (input)","II.21 (union)"]],
    ["II.22 (direct input)", ["II.15 (sufficiency)","II.19 (changes)","II.22 (exercise)"]],
    ["II.23 (reflection)", ["II.12 (input)","II.13","II.19","II.22 (exercise)"]],
    ["II.23 (silence)", ["II.19 (two reports)","II.22 (direct input)","II.23 (reflection)"]],
    ["II.21", ["II.13 (profiles)","II.21 (individual)","II.21 (reflection)"]],
    ["II.22", ["II.12","II.21","II.22 (conditions)"]],
    ["II.22 (exact test)", ["II.19 (signals)","II.22","II.22 (conditions)"]],
    ["II.23 (report)", ["II.19 (report)","II.21 (presence)","II.22 (report)"]],
    ["II.23", ["II.19 (signals)","II.22","II.23 (transfer)"]],
    ["II.23 (calendar)", ["II.20 (choices)","II.22","II.23"]],
    ["II.24", ["II.9 (events)","II.15 (rules)","II.24 (exchange)"]],
    ["II.25", ["II.16","II.25 (responses)"]],
    ["II.25 (separate exercise)",["II.12 (input)","II.15 (necessity)","II.16 (contact)"]],
    ["II.25 (input test)",["II.15 (necessity)","II.15 (sufficiency)","III.3 (sensitivity)"]],
    ["II.26 (exercise)",["II.12 (input)","II.16 (contact)"]],
    ["II.26 (correlated bodies)",["II.13","II.14 (dates)","II.26 (exercise)"]],
    ["II.27 (one encounter)",["II.16 (three inputs)","II.25 (separate exercise)"]],
    ["II.26", ["II.13 (profiles)","II.16","II.17","II.26 (removal)"]],
    ["II.26 (corollary)", ["II.25","II.26"]],
    ["II.27", ["II.16","II.25 (responses)"]],
    ["II.27 (formation)",["II.15 (necessity)","II.21 (individual)"]],
    ["II.28",["II.13","II.14 (dates)","II.16 (contact)","II.24 (constitutive acts)"]],
    ["II.28 (profiles)",["II.16","II.24","II.25"]],
    ["II.28 (inputs)",["II.16 (contact)","II.23 (silence)","II.28"]],
    ["II.29",["II.13","II.16 (contact)","II.22 (exercise)","II.27 (formation)"]],
    ["II.29 (profiles)",["II.21","II.27"]],
    ["II.29 (identity)",["II.7 (identity)"]],
    ["II.29 (all orders)",["II.28 (inputs)","II.29"]],
    ["II.29 (joint test)", ["II.25","II.25 (transmission)","II.27","II.28 (profiles)","II.29 (profiles)"]],
    ["II.29 (comparison)", ["II.40 (report)"]],
    ["II.30 (prior ideas)", ["I.28 (origins)","II.7 (forward)","II.9 (occurrence)"]],
    ["II.30", ["II.13 (profiles)","II.30 (open dates)"]],
    ["II.31", ["II.30 (open dates)"]],
    ["II.31 (corollary)", ["I.27 (complete cause)","I.29 (total)","I.33 (total)"]],
    ["III.11 (trials)",["II.14 (trials)","III.11 (counts)"]],
    ["IV.38 (repertoire)",["II.14 (report)"]],
    ["II.14 (family)",["II.12","II.13 (sensation)"]],
    ["I.8",["I.7","I.8 (independent)"]],
    ["I.8 (independent)",["I.2","I.5"]],
    ["I.8 (one world)",["I.7","I.8 (possibility)"]],
    ["I.8 (scholium 1)",["I.7","I.8 (degrees)"]],
    ["I.8 (expression)",["I.8","I.8 (kind)","I.21"]],
    ["I.12 (survival)",["I.2","I.5","I.6","I.8"]],
    ["I.12",["I.12 (pieces)","I.12 (survival)"]],
    ["I.12 (joint)",["I.10","I.12 (conception)"]],
    ["I.12 (cover)",["I.12","I.13 (partition)"]],
    ["I.13",["I.5","I.11","I.12 (pieces)"]],
    ["I.13 (modes)",["I.12","I.13"]],
    ["I.13 (scholium)",["I.8","I.13 (partition)"]],
    ["III.19 (options)", ["III.11 (scales)","III.12 (options)"]],
    ["III.20 (options)", ["III.13 (options)"]],
    ["III.21 (outlook)", ["III.11 (scales)","III.19 (options)"]],
    ["III.22 (outlook)", ["III.21 (outlook)"]],
    ["III.23 (outlook)", ["III.11 (scales)","III.20 (options)"]],
    ["III.24 (outlook)", ["III.22 (outlook)","III.23 (outlook)"]],
    ["III.25 (outlook)", ["III.21 (outlook)"]],
    ["III.26 (outlook)", ["III.23 (outlook)"]],
    ["III.45 (outlook)", ["III.21 (outlook)","III.22 (outlook)","III.27 (display)","III.40 (echo)"]],
    ["III.45 (thresholds)", ["III.21 (outlook)","III.45 (outlook)"]],
    ["III.46 (classification)", ["III.15 (features)","III.16 (features)","III.16 (background)"]],
    ["III.46 (ambiguity)", ["II.43 (report)","III.46 (classification)"]],
    ["III.46 (hostility)", ["III.45 (outlook)","III.45 (thresholds)","III.46 (classification)"]],
    ["III.47 (memory)", ["II.17 (report)","III.15 (features)","III.23 (outlook)"]],
    ["III.47 (comparison)", ["III.47 (outlook)","III.47 (memory)"]],
    ["III.49 (shares)", ["III.48","III.49 (allocation)"]],
    ["III.53 (capacity)", ["III.11 (scales)","III.53 (reflection)"]],
    ["III.54 (intention)", ["III.7 (moves)"]],
    ["III.55 (lost act)", ["III.54 (intention)"]],
    ["III.55 (distinction)", ["III.55 (lost act)"]],
    ["III.55 (balance)", ["III.11 (scales)"]],
    ["III.55 (movement)", ["III.55 (lost act)","III.55 (balance)"]],
    ["III.55 (report)", ["III.55 (movement)"]],
    ["III.58 (judgment)", ["III.9 (moves)","III.53 (first)"]],
    ["III.58 (effect)", ["II.22 (report)","III.1 (isolated)","III.6 (moves)","III.58 (judgment)"]],
    ["III.59 (active)", ["III.59 (effects)"]],
    ["III.59 (origin)", ["III.3 (isolated)","III.59 (effects)"]],
    ["III.59 (task)", ["III.55 (distinction)"]],
    ["IV.53", ["III.55 (distinction)","III.59 (diagnosis)"]],
    ["IV.53 (humility)", ["IV.53"]],
    ["III.50 (forecast)", ["III.15 (features)"]],
    ["III.50 (outcomes)", ["III.15 (features)"]],
    ["III.50 (evidence)", ["II.43 (report)","III.50 (outcomes)"]],
    ["III.51 (movement)", ["II.16","III.27 (display)"]],
    ["III.52 (immediate)", ["II.18 (report)","III.52 (features)"]],
    ["III.52 (release)", ["III.52 (immediate)"]],
    ["IV.55", ["II.43 (report)","IV.55 (rank)"]],
    ["IV.55 (gaps)", ["IV.55","IV.55 (levels)"]],
    ["IV.55 (privation)", ["II.35 (stocks)","IV.55 (gaps)"]],
    ["IV.56 (activity)", ["II.43 (report)","III.7 (moves)","IV.22 (priority)","IV.24 (report)"]],
    ["IV.56", ["IV.55","IV.56 (activity)","IV.56 (minimum)"]],
    ["IV.56 (interval)", ["IV.55 (gaps)","IV.56 (minimum)"]],
    ["IV.56 (middle)", ["IV.55 (ceiling)","IV.56","IV.56 (interval)"]],
    ["IV.57 (selection)", ["III.11 (scales)","III.12 (options)","IV.57 (choice)"]],
    ["IV.57 (backing)", ["III.19 (options)","III.21 (outlook)"]],
    ["IV.57", ["III.12 (options)","III.13 (options)","IV.57 (selection)","IV.57 (backing)"]],
    ["IV.47 (value)", ["IV.41 (signed)"]],
    ["IV.47 (turn)", ["III.19 (options)","III.20 (options)"]],
    ["IV.47 (image)", ["III.50 (forecast)","IV.47 (affect)","IV.47 (turn)"]],
    ["IV.47 (prospect)", ["III.50 (outcomes)","IV.47 (turn)","IV.47 (value)"]],
    ["III.21 (finite)", ["III.21 (outlook)"]],
    ["III.23 (finite)", ["III.21 (finite)","III.23 (outlook)"]],
    ["III.23 (precision)", ["III.21 (outlook)"]],
    ["III.34 (forecast)", ["III.30 (rehearsal)","III.33 (forecast)"]],
    ["III.36 (memory)", ["III.15 (features)"]],
    ["III.36 (recall)", ["III.12 (options)","III.36 (memory)","III.36 (once)","III.36 (cues)","III.36 (dates)","III.36 (plans)"]],
    ["III.36 (plans)", ["III.28 (means)"]],
    ["III.36 (assumption)", ["III.14 (pair)"]],
    ["III.37 (recruitment)", ["III.7 (moves)","III.11 (scales)","III.13 (options)","III.36 (recall)"]],
    ["III.37 (acts)", ["III.37 (recruitment)"]],
    ["III.37 (steps)", ["III.37 (recruitment)","III.37 (acts)"]],
    ["IV.18 (paired)", ["III.11 (scales)","III.37 (acts)"]],
    ["IV.18 (final)", ["III.37 (steps)"]],
    ["IV.18 (stimulus)", ["III.37 (scale)"]],
    ["IV.15 (sources)", ["III.37 (scale)"]],
    ["III.51 (variation)", ["III.51 (histories)"]],
    ["III.56 (grouping)", ["III.56 (cue)"]],
    ["III.56 (joy)", ["III.56 (grouping)","III.56 (cue)"]],
    ["III.56 (joint)", ["II.25 (report)","III.1 (isolated)","III.3 (isolated)","III.56 (effect)"]],
    ["III.56 (desire)", ["III.7 (moves)","III.56 (grouping)"]],
    ["III.56 (awareness)", ["III.9 (moves)"]],
    ["III.56 (intensity)", ["III.37 (scale)"]],
    ["III.57 (roles)", ["III.56 (cue)"]],
    ["III.57 (pooled)", ["III.56 (grouping)","III.57 (roles)"]],
    ["III.57 (ideas)", ["II.12 (report)","II.13 (report)","III.55 (balance)"]],
    ["III.57 (amount)", ["III.11 (scales)"]],
    ["III.57 (degree)", ["III.57 (roles)","III.56 (cue)"]],
    ["IV.33 (exposure)", ["III.51 (histories)","III.56 (grouping)","III.57 (roles)"]],
    ["IV.33 (cue)", ["IV.33 (exposure)","III.56 (cue)"]],
    ["IV.33 (intensity)", ["III.51 (variation)","III.56 (intensity)","III.57 (intensity)"]],
    ["III.38 (endpoint)", ["III.19 (options)","III.28 (means)","III.37 (recruitment)"]],
    ["III.38 (aims)", ["III.13 (options)","III.21 (outlook)","III.23 (outlook)","III.27 (display)","III.28 (means)","III.34 (forecast)"]],
    ["III.38 (survival)", ["III.11 (scales)","III.36 (recall)","III.38 (aims)"]],
    ["III.38 (blame)", ["III.38 (aims)","III.38 (survival)","III.38 (endpoint)"]],
    ["III.38 (frustration)", ["III.38 (endpoint)","III.38 (survival)","III.38 (blame)"]],
    ["III.38 (comparison)", ["III.38 (frustration)"]],
    ["III.43 (projects)", ["III.26 (outlook)","III.29 (rehearsal)","III.40 (echo)","III.41 (echo)"]],
    ["III.43 (rehearsal)", ["III.14 (pair)","III.15 (features)","III.30 (rehearsal)","III.37 (recruitment)","III.37 (acts)","III.43 (projects)"]],
    ["III.43 (possibility)", ["III.43 (rehearsal)"]],
    ["III.43 (scale)", ["III.37 (scale)","III.43 (projects)"]],
    ["III.43 (memory)", ["III.14 (pair)","III.43 (scale)"]],
    ["III.43 (erasure)", ["III.43 (rehearsal)"]],
    ["III.44 (recovery)", ["III.20 (options)","III.38 (endpoint)","III.43 (rehearsal)"]],
    ["III.44 (winning)", ["III.40 (signs)","III.43 (erasure)","III.44 (recovery)"]],
    ["III.44 (relief)", ["III.43 (rehearsal)","III.43 (erasure)","III.44 (winning)"]],
    ["III.44 (necessity)", ["III.43 (erasure)","III.44 (winning)"]],
    ["III.44 (credit)", ["III.43 (scale)","III.44 (recovery)"]],
    ["IV.46 (reception)", ["III.43 (rehearsal)","III.44 (winning)"]],
    ["III.39 (aim)", ["III.27 (display)","III.28 (means)"]],
    ["III.39 (fear)", ["II.7 (analysis)","III.11 (scales)","III.15 (features)","III.28 (means)"]],
    ["III.39 (dilemma)", ["III.37 (recruitment)","III.37 (acts)","III.39 (aim)","III.39 (fear)"]],
    ["III.39 (units)", ["III.39 (dilemma)"]],
    ["III.39 (scale)", ["III.19 (scale)","III.20 (scale)","III.37 (scale)","III.39 (fear)"]],
    ["III.42 (effort)", ["III.11 (scales)","III.28 (means)","III.39 (aim)","III.40 (signs)"]],
    ["III.42 (evidence)", ["II.43 (report)"]],
    ["III.42 (notice)", ["III.19 (cost)","III.19 (options)","III.30 (rehearsal)","III.34 (forecast)","III.41 (echo)","III.42 (effort)","III.42 (evidence)"]],
    ["III.42 (refinement)", ["III.42 (notice)","III.42 (evidence)"]],
    ["III.42 (motive)", ["III.42 (notice)","III.42 (effort)"]],
    ["III.42 (intention)", ["III.42 (notice)","III.42 (motive)"]],
    ["III.42 (praise)", ["III.42 (notice)","III.42 (intention)","III.42 (refinement)"]],
    ["III.42 (silence)", ["III.39 (dilemma)","III.42 (effort)","III.42 (evidence)"]],
    ["III.42 (credit)", ["III.19 (options)","III.28 (means)","III.39 (scale)"]],
    ["IV.18 (help)", ["III.39 (dilemma)","III.39 (units)","IV.18 (paired)"]],
    ["IV.34 (attack)", ["III.39 (scale)","III.40 (echo)"]],
    ["III.42 (love)", ["III.42 (credit)"]],
    ["III.42 (honor)", ["III.42 (credit)"]],
    ["III.27 (display)", ["II.16","II.17 (report)","III.11 (scales)"]],
    ["III.40 (signs)", ["III.15 (features)","III.27 (display)"]],
    ["III.40 (split)", ["III.40 (signs)"]],
    ["III.40 (echo)", ["III.27 (display)","III.40 (signs)"]],
    ["III.41 (echo)", ["III.40 (echo)"]],
    ["III.41 (meeting)", ["III.16 (features)","III.40 (echo)","III.41 (echo)"]],
    ["III.40 (sources)", ["III.27 (display)"]],
    ["III.41 (sources)", ["III.40 (sources)","III.27 (display)"]],
    ["III.47 (outlook)", ["III.23 (outlook)","III.27 (display)"]],
    ["IV.71", ["III.41 (echo)"]],
    ["III.48", ["III.27 (display)","III.27","III.29 (joint)"]],
    ["V.2", ["II.14 (trials)","III.16 (attribution)","III.17","III.48"]],
    ["III.49 (allocation)", ["III.48"]],
    ["V.5", ["III.49 (allocation)","IV.11 (ranking)"]],
    ["V.6", ["V.5"]],
    ["V.2 (recall)", ["III.17 (features)", "V.2"]],
    ["II.11 (joint)", ["I.29 (total)","I.33 (observations)", "II.11 (focus)"]],
    ["II.11 (intellect)", ["I.19","II.8 (expression)","II.11 (focus)"]],
    ["II.34 (record)", ["II.11 (alone)", "II.34 (grounds)"]],
    ["II.35 (stocks)", ["II.33 (report)","II.34 (grounds)"]],
    ["I.25", ["I.25 (generation)","I.25 (composition)"]],
    ["I.25 (generation)", ["I.16"]],
    ["I.25 (demonstration)", ["I.18"]],
    ["I.26", ["I.25"]],
    ["I.26 (event)", ["I.18"]],
    ["I.26 (suppliers)", ["I.16"]],
    ["I.27", ["I.27 (complete cause)"]],
    ["I.27 (sharpness)", ["I.18","I.27","I.33 (observations)"]],
    ["I.27 (alternatives)", ["I.26","I.27 (complete cause)"]],
    ["I.35 (histories)", ["I.34","I.35 (ability)"]],
    ["I.35 (exercise)", ["I.35 (concept)"]],
    ["I.35 (range)", ["I.34 (source)","I.34"]],
    ["I.35", ["I.34","I.35 (exercise)"]],
    ["I.35 (closure)", ["I.34","I.35","I.35 (exercise)"]],
    ["I.36 (events)", ["I.35 (histories)"]],
    ["I.36 (observations)", ["I.16","I.34"]],
    ["I.36 (deletion)", ["I.25 (generation)","I.36 (routes)"]],
    ["I.36", ["I.16","I.25","I.34","I.36 (routes)"]],
    ["I.36 (reductions)", ["I.7","I.36","I.36 (routes)"]],
    ["II.13 (effects)", ["I.36 (observations)"]],
    ["I.34 (effects)", ["I.17"]],
    ["I.34 (profiles)", ["I.20","I.34 (effects)"]],
    ["I.34 (loop)", ["I.34 (source)"]],
    ["I.34", ["I.20","I.34 (effects)","I.34 (source)"]],
    ["I.34 (action)", ["I.26","I.34"]],
    ["I.33 (total)", ["I.27","I.29 (total)"]],
    ["I.33 (local)", ["I.33 (total)","I.33 (observations)"]],
    ["I.33 (complete)", ["I.16"]],
    ["I.33 (dates)", ["I.29"]],
    ["I.33 (suppliers)", ["I.33 (dates)","I.33 (observations)"]],
    ["I.33 (gap)", ["I.28","I.33 (suppliers)"]],
    ["I.33", ["I.29","I.33 (source)","I.33 (complete)","I.33 (dates)"]],
    ["I.28 (origins)", ["I.21","I.22","I.26 (event)"]],
    ["I.28", ["I.24","I.26","I.27 (silence)","I.28 (origins)"]],
    ["I.29 (total)", ["I.26 (event)","I.26 (suppliers)"]],
    ["I.29", ["I.16","I.26","I.27"]],
    ["I.29 (boundary)", ["I.29"]],
    ["I.29 (comparisons)", ["I.21","I.29"]],
    ["I.29 (lives)", ["I.29 (total)"]],
    ["I.29 (dates)", ["I.29 (lives)","I.29 (selection)"]],
    ["I.25 (source)", ["I.18"]],
    ["II.10 (modes)", ["I.18","II.10"]],
    ["V.24", ["I.25 (response)"]],
    ["V.24 (exercise)", ["I.29 (total)","V.24"]],
    ["V.24 (all topics)", ["V.24"]],
    ["I.25 (mediation)", ["I.18","I.20"]],
    ["I.25 (composition)", ["I.25 (mediation)"]],
    ["II.41 (global)", ["I.25 (response)","II.34 (grounds)","II.35 (stocks)","II.38 (report)","II.39 (report)","II.40 (report)"]],
    ["II.41 (report)", ["II.34 (report)", "II.35 (report)"]],
    ["II.42 (global)", ["II.41 (global)","II.42 (verdict)","II.42 (explanation)","II.42 (merchant)"]],
    ["II.42 (merchant)", ["II.18 (report)","II.34 (grounds)","II.42 (verdict)"]],
    ["II.48", ["I.31 (requirement)","I.31 (gap)","I.32 (histories)","II.11 (focus)","II.48 (absence)"]],
    ["II.10 (reciprocal)", ["II.7 (analysis)"]],
    ["II.49", ["II.32 (report)","II.48 (absence)","II.49 (verdict)","II.49 (answer)","II.49 (unique)"]],
    ["II.49 (answer)", ["II.10 (reciprocal)"]],
    ["II.49 (unique)", ["II.10 (reciprocal)","II.49 (answer)","II.49 (verdict)"]],
    ["II.49 (horse)", ["II.35 (stocks)","II.43 (report)","II.49 (verdict)"]],
    ["II.49 (verdict)", ["II.34 (grounds)","II.41 (global)"]],
    ["II.49 (identity)", ["II.49"]],
    ["II.49 (triangle)", ["II.49 (verdict)"]],
    ["III.1 (report)", ["II.34 (report)", "II.35 (report)"]],
    ["III.1 (alone)", ["II.11 (alone)","III.1 (isolated)"]],
    ["III.1 (others)", ["II.11 (joint)","III.1 (isolated)"]],
    ["IV.2 (isolated)", ["II.11 (intellect)","II.11 (joint)","IV.2 (cause)"]],
    ["IV.5 (contrast)", ["IV.2 (report)"]],
    ["V.28", ["IV.2 (report)"]],
    ["III.3 (isolated)", ["III.1 (isolated)"]],
    ["IV.23 (exercise)", ["III.1 (isolated)"]],
    ["V.3", ["III.3 (passion)", "V.3 (report)"]],
    ["V.3 (report)", ["II.21 (reflection)", "III.3 (report)"]],
    ["V.3 (loss)", ["IV.64", "V.3 (report)"]],
    ["III.6 (moves)", ["III.5 (transfer)"]],
    ["III.10 (transfer)", ["III.5 (transfer)"]],
    ["IV.1 (entries)", ["II.35 (stocks)","III.4 (loss)"]],
    ["IV.1 (self)", ["III.4 (preservation)"]],
    ["IV.1 (sun)", ["II.17 (report)","II.35 (stocks)"]],
    ["IV.4 (supplier)", ["I.29 (total)","III.4","IV.4 (personal loss)"]],
    ["IV.4 (joint report)", ["II.30 (prior ideas)","III.4 (withdrawal)","IV.3 (outsiders)","IV.4","IV.4 (supplier)"]],
    ["IV.4 (risk)", ["III.4 (preservation)"]],
    ["IV.30 (loss)", ["III.4 (preservation)", "III.5 (transfer)"]]
  ]) {
    await search(key);
    const calls = await page.locator("#network .column:first-of-type button.node strong").allTextContents();
    for (const label of expected) assert.ok(calls.includes(label), key + " needs " + label);
  }
  await search("IV.50");
  await page.locator("button.node").filter({hasText:"IV.47 (scale)"}).click();
  assert.equal(await page.textContent("#place"), "Part IV · Proposition 47");
  await page.click("#textMode");
  await search("in suo esse perseverare conatur");
  assert.equal(await page.textContent("#place"), "Part III · Proposition 6");
  await page.click("#leanMode");
  await page.getByRole("button", {name:/structural opposition/i}).first().click();
  assert.match(await page.textContent(".focus"), /Structural opposition/);
  await page.setViewportSize({width:360,height:800});
  const failures = await page.evaluate(() => {
    const issues = [];
    for (const [mode, proofs, rows, filter] of [[false,false,texts], [true,false,readings],
        [true,true,readings], [true,true,texts,true]]) {
      document.querySelector("#primaryOnly").checked = Boolean(filter);
      for (const row of rows) {
        visit(row.id, mode, proofs);
        if (document.body.scrollWidth > innerWidth ||
            document.querySelectorAll("path").length !== document.querySelectorAll("button.node").length ||
            document.querySelector(".focus strong").textContent !== label(row.id)) {
          issues.push(row.id);
        }
      }
    }
    return issues;
  });
  assert.deepEqual(failures, []);
  assert.deepEqual(errors, []);
  console.log("Explorer passed search, persistence, premise changes, and all three graph views.");
}

(async () => {
  const channel = process.env.CHROME_CHANNEL;
  // On macOS Chrome's crash handler can keep Playwright's stderr pipe
  // open after the temporary browser has closed, stalling the clean build.
  const args = process.platform === "darwin" && channel === "chrome"
    ? ["--disable-crashpad-for-testing"] : [];
  const browser = await chromium.launch({channel, args});
  try {
    const page = await browser.newPage({viewport:{width:728,height:900}});
    page.setDefaultTimeout(5000);
    await check(page);
  } finally {
    await browser.close();
  }
})().catch(error => {
  console.error(error);
  process.exitCode = 1;
});
