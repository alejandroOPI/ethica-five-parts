# Can the 36 readings of Part I hold together?

**Yes, for the primary Lean readings described here.** [JointPartOne.allThirtySix](../Ethica/Proofs/JointPartOne.lean#L549) exhibits one interpretation and one scheme of reasons for substances in which all 36 conclusions hold together. The proof establishes joint satisfiability relative to Lean’s logic. It leaves open whether these readings do justice to Spinoza’s demonstrations.

The distinction matters. A collection of implications can pass the kernel even if one requires a background rule that another forbids. Here the background rules have a common witness. Local hypotheses such as “if two substances are distinct” remain antecedents of implications. Conjoining every hypothetical case as an assertion would contradict monism.

## Inspect the proof

From the repository root with the pinned toolchain, run

```sh
lake build
lake env lean -DwarningAsError=true tools/CheckEnvironment.lean
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Ethica
open Ethica.Proofs.I.JointPartOne
#check allThirtySix
#print axioms allThirtySix
#print Realization.Claims
#check regressAndOrder
#check capacityBoundary
LEAN
```

The [environment check](../tools/CheckEnvironment.lean) inspects the proof term of [Realization.results](../Ethica/Proofs/JointPartOne.lean#L483) for references to every primary theorem from I.1 to I.36. It checks the final certificates for unexpected axioms. The closed theorem uses only propositional extensionality, classical choice and quotient soundness.

1. [Realization](../Ethica/Proofs/JointPartOne.lean#L202) lists the shared data, laws and examples of applicability. The construction uses the [existing constant frame](../Ethica/Proofs/IdentityTests.lean), the [paired production rules](../Ethica/Proofs/ContributionTests.lean) and a dated mechanism adapted from [the I.33 tests](../Ethica/Proofs/DatedOrderTests.lean).
2. [Claims](../Ethica/Proofs/JointPartOne.lean#L331) spells out the 36 clauses. Each uses that same frame. The reasons for I.7–15 are fixed once. The essence account, production, calendar and history are shared wherever they occur. The I.9 and I.30 content is the essence used by the production account.
3. The construction [witness](../Ethica/Proofs/JointPartOne.lean) inhabits the background. The theorem `allThirtySix` discharges the outer existential quantifiers. No claim about the existence of a model remains as a parameter.

## A world with two dates

Individuals and attributes are indexed separately by natural numbers. Individual 0 is the only substance. It has and expresses every attribute. The positive individuals are modes. In the frame, mode n + 1 has attribute n as its distinguishing label. In production, modes 2a + 1 and 2a + 2 both express a. **Having and expressing are different relations.** Equating them would invalidate this example. For instance, 2 has label 1 and expresses 0.

Every individual occurs in each world. A date tells us when it acts. The mechanism reads two Boolean-indexed tests of a single propositional answer. For a mode from 3 onward the first test requires an affirmative answer. The other requires an affirmative report from the next mode. The whole tail can act together or be silent together. The two worlds schedule these possibilities on opposite dates.

| Individual | World false, date false | World false, date true | World true, date false | World true, date true |
| --- | --- | --- | --- | --- |
| 0, the substance | acts | acts | acts | acts |
| 1, direct consequence | acts | acts | acts | acts |
| 2, mediated through 1 | acts | acts | acts | acts |
| 3, 4, 5, … | acts | silent | silent | acts |

The direct and mediated consequences are derivation relations. The answer mechanism consults a successor only from 3 onward. In particular, the derivation from 1 to 2 does not describe an input query by 2. [Occurrence](../Ethica/Proofs/JointPartOne.lean#L582) proves that world presence agrees with acting at some date. The construction deliberately adopts a strong reading of necessary occurrence.

## What the example tests

- **I.1–15.** The witness includes monism, a nonempty state space and reasons for substances. The [eight independence tests](assumptions.md#eight-independent-premises-of-i14) explain the cost of the I.14 background. Existence is supplied. The ontological inference from essence alone remains open. I.2 has no pair of distinct substances to compare. In this frame every pair has something in common, so I.3 has no negative instance either. [absentCases](../Ethica/Proofs/JointPartOne.lean#L618) proves both limits. I.4 ranges over all individuals. The I.9 comparison has a strict instance, with the source richer than mode 1.
- **I.16–25.** The paired modes supply growth, and direct and mediated eternal consequences have examples at 1 and 2. A mode can be present in every world while still depending conceptually on the source. Neither the modal force of every Latin formulation nor every alternative in the explorer is recovered here.
- **I.26–29 and I.33.** [Persistence](../Ethica/Proofs/JointPartOne.lean#L605) tests I.27 with an actual supplier. [regressAndOrder](../Ethica/Proofs/JointPartOne.lean#L556) proves an injective series 3, 4, 5, … with gaps for I.28. The order of production remains fixed across worlds, yet activity on a given date differs. The theorem does not assert that every history has an identical schedule.
- **I.30–32.** The intellect has a nonempty account at the source. Mode 2 has a discriminating operation and a contrast with another actor. The clauses quantify over all cases meeting the tests. This witness exercises the perpetual branch of I.32. It need not supply a transient volition with the same mark of thought.
- **I.34–36.** [capacityBoundary](../Ethica/Proofs/JointPartOne.lean#L594) shows that 2 can always exercise its capacity. Mode 3 exists in every world and fails the same capacity test. Each mode can contribute to its partner’s production. A sufficient supply can require the partner even when the source also provides an alternative route.

The result concerns the primary Part I interpretations and their shared assumptions. It does not establish joint consistency for Parts II–V, for all alternative readings or for extra identifications between relations that the formalization keeps distinct.
