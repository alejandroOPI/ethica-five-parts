# Scope and chronology

**Claim of coverage, 13 December 2026.** To our knowledge, this is the first public Lean edition to associate a kernel-checked theorem with an explicit reading of each of the 259 numbered propositions of Spinoza’s *Ethics*. This claim concerns coverage across five parts. It allows conditional results and proxies, which the [ledger](PROOFS.md) identifies. We make no claim of priority for formalizing Spinoza, building a dependency graph or checking any particular proposition. We welcome corrections with a dated artifact and reproduction instructions.

## Comparisons

On 13 December 2026 we searched public GitHub repositories using “spinoza language:Lean”, “ethica language:Lean” and “spinoza language:Coq”, and searched the web for combinations of “Spinoza”, “all five parts”, “259”, “Lean” and “formalization”. This search may miss unpublished work, other languages, unindexed repositories and projects with different terminology.

- [Pommeret](https://lucpommeret.com/projets/spinoza.html) uses Coq for Part I following Jarrett. [Nakamura](https://arxiv.org/abs/2605.02331) uses Lean to test arguments about I.5 and I.14. This edition reuses his [definitions and text collection](README.md#sources-and-reuse).
- [pauljv07](https://github.com/pauljv07/Ethics-spinoza-in-lean) reconstructs Part I in Lean. [Ethica IV](https://github.com/merkhet-io/ethica-iv) explores a portion of Part IV.
- [Reading Spinoza’s Ethics](https://gfdossantos.com/spinoza/) traces references for all 259 propositions. [Spinoza Ethics Logic Workspace](https://spinozaethics.org/) presents formal annotations and proof sketches. Our comparison asks whether the distribution supplies a checkable Lean theorem for every numbered proposition.

## Evidence and limits

Two internal ledger milestones dated 12 December 2026 are identified below by SHA-256 of the exact ledger bytes. The earlier one included partial readings. The later one recorded a derived or conditional verdict for every proposition. These are author-reported history. Git dates and these digests alone cannot establish independent public disclosure on that date.

| Ledger | SHA-256 |
| --- | --- |
| 259 entries, 91 partial | `b3881e8689557bfc8273f60b7bd45276e09709b2b0c31036156ab2c142492ed6` |
| 259 entries, 4 derived, 255 conditional | `693dd2d72b19dfb7551b92191292eb0d18d1df46c7c8a3a4387e92d7029c3f7e` |

Use the [public release record](https://github.com/alejandroOPI/ethica-five-parts/releases/tag/five-parts-v1.0) for disclosure, the source archive and its checksums. The archive embeds the Git commit ID. Run [the verification commands](README.md#verify-the-snapshot) to reconstruct the 10 derived and 249 conditional primary entries. The checks establish a correspondence to Lean declarations. They cannot decide whether a reading fairly represents the Latin.
