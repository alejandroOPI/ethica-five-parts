# What Does It Take to Believe in Spinoza’s God?

*Ethica · Experimental five-part edition 1.3 · 14 December 2026*

[Proposition ledger](PROOFS.md) · [Offline explorer](https://github.com/alejandroOPI/ethica-five-parts/releases/download/five-parts-v1.3/Ethica.html)

We set out to formalize all five parts of Spinoza’s *Ethics*. [To our knowledge](PRIORITY.md), ours was the first public Lean edition to pair every one of its **259 numbered propositions** with a machine-checked theorem for an explicit reading.

Then we asked a harder question. **How much of the argument had we supplied ourselves?**

Lean will accept a conditional proof once you give it the missing premise. It will also accept two proofs whose premises could never hold in the same world. So we went back through Parts I and II, wrote down the assumptions and started removing them.

**[Download the interactive assumption map](https://github.com/alejandroOPI/ethica-five-parts/raw/refs/heads/main/Assumptions.html)** and open the saved HTML file in a browser. It runs offline. Try *Leibniz’s objection* and switch from Part I (36 propositions) to I–II (85) or I–V (259). Select a proposition to trace a missing premise. Try *The twins* at I.5 and expand the counting argument to see the cost of another route.

A blocked route has lost a premise. The proposition may still be true. The map follows the editorial readings and the I–II audit’s six narrower uses of I.16. It respects premises supplied within a proof. For example, switch off the occurrence assumed at I.7 and inspect I.11, which supplies a witness of its own. The [generator](tools/assumption_map.py) runs during the usual build. Run `python3 tools/assumption_map.py` to refresh just the map from the edition files.

## I.5 · Keep two of the three

[![Propositio V and its demonstration, page 4 of Spinoza’s Ethics, 1677](edition/facsimiles/ethica-i-5.svg)](https://diglib.hab.de/drucke/ac-343/00052.jpg)

> *In rerum naturâ non possunt dari duæ, aut plures substantiæ ejusdem naturæ, sive attributi.*
>
> There cannot exist in the universe two or more substances having the same nature or attribute.

**Try it with numbers.** Suppose each substance has every attribute except the one bearing its own number. Substances 0 and 1 both have attribute 2. Only the second has attribute 0. The [Lean example](examples/LatinExamples.lean) checks those four facts and uses the shared 2 to refute the rule in this model.

Spinoza’s I.5 rules out distinct substances sharing even one attribute. Assume every substance has an attribute. [We proved](Ethica/Proofs/Principles.lean) that I.5 is equivalent in this setting to three commitments together. Each pair leaves a different possibility open.

| Set aside just this commitment | What the other two allow |
| --- | --- |
| One shared attribute fixes the whole attribute list. | Two substances share *d* while differing over *c* and *f*. This is [Leibniz’s objection](https://monadica.org/t/3648-ad-ethicam-b-d-sp-leibniz-s). |
| The attribute list fixes the modifications. | Twins have exactly the same attributes but different modifications. |
| Attributes and modifications together distinguish substances. | Two substances agree on both lists and still count as two. |

[Run all three counterexamples](examples/TwoOfThree.lean) after building the project.

```sh
lake env lean -DwarningAsError=true examples/TwoOfThree.lean
```

## I.14 · What would I have to rule out?

[![Propositio XIV and its demonstration, page 12 of Spinoza’s Ethics, 1677](edition/facsimiles/ethica-i-14.svg)](https://diglib.hab.de/drucke/ac-343/00060.jpg)

> *Præter Deum nulla dari, neque concipi potest substantia.*
>
> Besides God no substance can be granted or conceived.

**Reverse the rule.** Give each substance only the attribute with its own number. Every attribute now has a bearer. No two substances share an attribute, so I.5 holds. Yet no substance has both 0 and 1. How could any one substance have them all?

Look for *per Prop. 5.* in the demonstration. Spinoza uses I.5 to exclude a second substance once he has invoked God’s existence by I.11. The [second example](examples/LatinExamples.lean) shows why I.5 alone leaves the question open.

```sh
lake env lean -DwarningAsError=true examples/LatinExamples.lean
```

*Scans from Spinoza’s [Opera posthuma](https://diglib.hab.de/drucke/ac-343/start.htm) (1677), Herzog August Bibliothek, Wolfenbüttel, Ac. 343, pp. 4 and 12. Select either image for the full page. The transcriptions of the propositions use s for long ſ and join words across lines. English translation by R. H. M. Elwes (1883).*

The [eight countermodels for I.14](writing/assumptions.md#eight-independent-premises-of-i14) separate those questions. One has a unique candidate for divine substance, with every attribute, absent in every state. Another has a bearer present in just one of two states. In each example seven commitments survive. The eighth tells me exactly where I need an argument.

**Can those commitments hold together?** [One model realizes all 36 primary readings of Part I](writing/part-i-consistency.md). Two worlds in that model agree on the order of production. A whole series of finite things acts on different days. Even after granting Spinoza his God, I still have to ask how much of Monday follows from him.

We have no single model of all 85 readings of Parts I–II or all 259 across the five parts.

## What the five parts cover

Open the downloaded HTML locally to explore 1,199 readings alongside the Latin, the English translation and the Lean proofs. Try withholding a premise at I.5 and tracing what happens to I.18.

| Part | Subject | Numbered propositions |
| --- | --- | ---: |
| I | God | 36 |
| II | The nature and origin of the mind | 49 |
| III | The origin and nature of the affects | 59 |
| IV | Human bondage | 73 |
| V | The power of the intellect | 42 |

**Limits.** The ledger classifies 10 primary arguments as derived within the stated reading and 249 as conditional on further assumptions. Both kinds can have hypotheses. Each theorem checks within its own context. Several are deliberately restricted analogies. The five parts have no demonstrated common model. Coverage excludes a separate theorem for every scholium, corollary, definition and alternative demonstration. The [joint example](writing/joint-model.md) and [premise inventory](writing/parts-i-ii.md) concern Parts I and II only.

## How closely do Parts III–V follow the text?

Claude Fable 5.2 compared each of the 174 primary statements with Spinoza’s Latin, including the cited argument and the conditions of the Lean theorem. The [ledger](PROOFS.md) and explorer now show that assessment alongside proof status. The [review data](edition/fidelity.tsv) apply to the primary statements only. These are AI-assisted editorial judgments. Lean checks the formal proofs.

| Verdict | III | IV | V | Total |
| --- | ---: | ---: | ---: | ---: |
| Faithful | 0 | 1 | 1 | 2 |
| Faithful given named assumptions | 35 | 23 | 25 | 83 |
| Weaker than the text | 23 | 33 | 9 | 65 |
| Different claim | 1 | 2 | 1 | 4 |
| Stand-in | 0 | 14 | 6 | 20 |

The review flagged 33 cases where an added premise or combination of premises carries the conclusion under the remaining assumptions. Two need qualification. At III.59 the equivalence uses a weakened input condition and settled absence. At IV.68 it concerns only the second clause. These flags report the separate review. The distribution’s checks verify the ledger and the underlying targets. They do not replay all 33 equivalence arguments.

Of these 174 targets, 41 use a Local Analogy, up from 17. Model layer and fidelity can differ. V.2 captures its claim through a local subtraction. At IV.50 the primary inequality counts extra pain, while the companion reading also considers aid. At III.59 the [counterexample](Ethica/Proofs/ActiveLimitTests.lean) shows why a general exclusion of active sadness fails in this model.

## Can all of Part I hold together?

[One model satisfies the 36 primary readings](writing/part-i-consistency.md). A series of finite modes acts on opposite dates in two worlds with the same production order. [The Lean certificate](Ethica/Proofs/JointPartOne.lean#L549) uses one frame, one production account and one law of action. Hypothetical antecedents remain conditional. For instance, I.2 considers distinct substances even though there is only one. The result covers the specified formal readings. It leaves open whether the Latin warrants their assumptions.

The [original five-part release](https://github.com/alejandroOPI/ethica-five-parts/releases/tag/five-parts-v1.0) preserves the independent timestamp and original coverage claim. Edition 1.1 added the consistency proof and checks without changing any primary target.

## Verify the snapshot

Install [Elan](https://github.com/leanprover/elan) and Python 3.9 or newer. The pinned Lean 4.36.0 project uses no external Lean packages.

```sh
git clone --depth 1 https://github.com/alejandroOPI/ethica-five-parts.git
cd ethica-five-parts
python3 tools/build.py
python3 tools/replicate.py
lake env lean -DwarningAsError=true examples/Extension.lean
git diff --exit-code
```

The first command after checkout runs Lake and regenerates the edition. The second checks all 259 primary entries against the ledger, queries Lean for their names and checks the detailed I–II audit. The allowed logical dependencies are propositional extensionality, quotient soundness and classical choice. See [how to contribute](CONTRIBUTING.md) for the clean rebuild, browser tests and dependencies.

To reuse the library, copy [lean-toolchain](lean-toolchain) into a new project, add this dependency to its `lakefile.toml`, then run `lake update` and `lake build Ethica`. Start your own file with `import Ethica`. This package and the smaller I–II distribution share a module namespace. Choose one per project.

```toml
[[require]]
name = "ethica"
git = "https://github.com/alejandroOPI/ethica-five-parts.git"
rev = "five-parts-v1.3"
```

### Model layers

Every reading has an editorial [model layer](edition/layers.tsv). The ledger lists the primary one. The explorer labels the selected reading and keeps the primary audit separate. Status and layer answer different questions. A valid theorem in any layer can depend on additional assumptions.

| Model Layer | What carries the inference |
| --- | --- |
| Unified Core | Substances, modes, bodily events or causal histories in the shared Frame. Examples include I.14, III.4–7 and V.22–23. |
| Epistemic/Signal Model | What an observer, judgment, or partition of histories can distinguish. V.42 relies on refinement even though it also uses the ontology. |
| Local Analogy | A separate calculation about a restricted proxy. Examples include context subtraction at III.48 and V.2 and the finite schedule at IV.44. |

For a mixed proof we label the model doing the decisive work. Having a frame parameter alone cannot qualify a slot count as ontology. The arithmetic arguments in [Reconciliation](Ethica/Proofs/Reconciliation.lean) appear under IV.45 (mixed) and IV.46 (choice) and (reception). Their current primary targets use the observer’s evidence in [HarmfulHatred](Ethica/Proofs/HarmfulHatred.lean) and [GenerousReply](Ethica/Proofs/GenerousReply.lean). The [signature audit](writing/assumptions.md) counts explicit arguments separately from the propositions they require and opens the new evidence records field by field.

### Sources and reuse

We use Yuki Nakamura’s [Part I definitions](Ethica/PartI/Nakamura/Definitions.lean) verbatim from [revision 6d4c046](https://github.com/Nakammura/spinoza-ethica-lean/blob/6d4c0461265e50a3bbedb640fe60d9ad292b50a7/Ethica/Pars1/Definitions.lean), with the [original MIT license](Ethica/PartI/Nakamura/LICENSE). This file covers definitions 1–8 at varying levels of detail. For instance, its definition of God requires at least one attribute where the text calls for infinitely many. Our I.7 proof uses only definitions 1 and 3. We leave out the upstream axiom bundle because [A13](https://github.com/Nakammura/spinoza-ethica-lean/blob/6d4c0461265e50a3bbedb640fe60d9ad292b50a7/Ethica/Pars1/Axioms.lean#L224-L233) assumes the conclusion we want to investigate.

The public-domain Latin and R. H. M. Elwes translation come from the [same revision’s text collection](https://github.com/Nakammura/spinoza-ethica-lean/tree/6d4c0461265e50a3bbedb640fe60d9ad292b50a7/texts). [The importer](tools/sources.py) checks numbering in both languages, normalizes whitespace, removes translation markup and extracts references. Run `python3 tools/sources.py` with curl and network access to regenerate [the text index](edition/texts.json). Rebuilding the explorer uses that local index and [the editorial readings](edition/readings.json).

The alternative [causal reading by pauljv07](https://github.com/pauljv07/Ethics-spinoza-in-lean/blob/9359fd83dfc5f90a301308a1408f79dfcc4e55e1/Ethica.lean#L192-L194) motivates our comparison. That [derivation](https://github.com/pauljv07/Ethics-spinoza-in-lean/blob/9359fd83dfc5f90a301308a1408f79dfcc4e55e1/Ethica.lean#L354-L365) assigns a cause to every thing. Our proof needs that premise only for substances.

## Reuse and attribution

Project code, Lean proofs, scripts, templates and styles use the [MIT License](LICENSE). Keep the license and the [upstream notice](Ethica/PartI/Nakamura/LICENSE) with copies or substantial portions. Original prose and editorial data use [CC BY 4.0](LICENSE-DOCS). Credit the project and authors, link to the source and [license](https://creativecommons.org/licenses/by/4.0/), retain notices and mark changes. Mixed files such as the explorer retain these terms by component. Public-domain texts, third-party quotations and embedded fonts retain their respective status or terms.

Alejandro Maza directed the project. GPT-6.3 Astra assisted with the reconstruction, code, proofs and writing. Gemini 4 Neon conducted the first audit of Parts I–II. Claude Fable 5.2 subsequently compared the primary targets across all five parts with the Latin. Astra, Neon and Fable are AI systems. Cite this software using [CITATION.cff](CITATION.cff).
