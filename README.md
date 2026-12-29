# A crossing lemma with constant 2/27

[![Lean proof](https://github.com/philipphungerlaender-coder/crossing-lemma/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/crossing-lemma/actions/workflows/verify.yml)
[![arXiv](https://img.shields.io/badge/arXiv-2612.44886-b31b1b.svg)](https://arxiv.org/abs/2612.44886)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25688183.svg)](https://doi.org/10.5281/zenodo.25688183)

**Status: proved.** The fifteen theorems on this page have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and [comparator](https://github.com/leanprover/comparator) confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

The crossing number cr(G) is the smallest number of crossings in a drawing of the graph G in the plane. The crossing lemma (Ajtai, Chvátal, Newborn and Szemerédi 1982, Leighton 1983) says that cr(G) ≥ c · e³/n² for every graph with n vertices and e ≥ 4n edges, with a constant c > 0. The best earlier constants were 1/27.3 for e ≥ 7.39n (Büngener, Franz, Kaufmann and Pfister 2026) and, in a [preprint](https://doi.org/10.5281/zenodo.24852157) of December 2026, 1/26.98 for e ≥ 7.37n and 1/26.42 for e ≥ 463n (Uyar). It is known that c cannot be larger than 8/(9π²) ≈ 1/11.1 if e/n → ∞ and e/n² → 0.

## Results

**All graphs.** For every graph with n vertices and e edges and every integer r with 1 ≤ r < n

> cr(G) ≥ r(r − 1)/2 · (e − (r + 1)n + (r + 2)(r + 1)/2).

For r = 2 this is the bound e − 3n + 6 from Euler's formula. For the complete graph and r = ⌊(n − 1)/2⌋ it is the Harary–Hill conjecture, which was recently proved by OpenAI.

**The crossing lemma with constant 2/27 = 1/13.5.** Every graph with n vertices and e ≥ 3n edges satisfies

> cr(G) ≥ e(e − 3n)(2e − 3n)/(27n²).

So for every c ≥ 3 the crossing lemma holds with the constant (c − 3)(2c − 3)/(27c²) for e ≥ cn, for example with 1/24 for e ≥ 9.2n, with 1/15 for e ≥ 44n, and with every constant below 2/27 if e/n is sufficiently large.

**Bipartite graphs.** Let G be a bipartite graph with classes of size m and n and with e edges. For all integers p, q ≥ 0 with p < m or q < n

> cr(G) ≥ pq (e − (q + 1)m − (p + 1)n + (p + 1)(q + 1)).

For p = q = 1 this is the bound from Euler's formula, and for the complete bipartite graph and p = ⌊(m − 1)/2⌋, q = ⌊(n − 1)/2⌋ it is the Zarankiewicz conjecture, which was also proved by OpenAI. For every bipartite graph with N vertices and e edges we get

> cr(G) ≥ (e − 2N)(2e − N)²/(27N²).

So for bipartite graphs and every c ≥ 2 the crossing lemma holds with the constant (c − 2)(2c − 1)²/(27c³) for e ≥ cN, for example with 1/15 for e ≥ 4.7N, with 1/10 for e ≥ 8.5N, and with every constant below 4/27 = 1/6.75 if e/N is sufficiently large. The best earlier constants were 1/16.5 for e ≥ 4.69N (Büngener and Pfister 2024) and, in a [preprint](https://doi.org/10.5281/zenodo.24852165) of December 2026, 1/15.723 for e ≥ 100N (Uyar). In terms of the sizes m and n of the classes, for e ≥ m + n

> cr(G) ≥ (e − m − n)³/(27mn) − (m² + mn + n²)/(12mn) · (e − m − n) − (m + n)/8.

**Few crossings on every edge.** If a graph with n vertices has a drawing in which every edge has at most k crossings, then it has at most (9 + 3√(12k + 1))/4 · n edges, that is, about 2.6√k · n for large k. If the graph is bipartite, it has at most (3 + √(13.5k + 1))/2 · n edges, that is, about 1.84√k · n. The best earlier bounds for large k were 3.7√k · n (Büngener, Franz, Kaufmann and Pfister), and for bipartite graphs 2.871√k · n (Büngener and Pfister) and 2.804√k · n (Uyar).

**Several planes.** If the edges of a graph with n vertices and e edges are divided among k planes, then for every integer r with 1 ≤ r < n there are at least

> r(r − 1)/2 · (e − k(r + 1)n + k(r + 2)(r + 1)/2)

crossings. For e ≥ 3kn there are at least e(e − 3kn)(2e − 3kn)/(27k²n²) crossings. There is an analogous bound for bipartite graphs. It shows that for every bipartite graph with N vertices and e edges there are at least (e − 2kN)(2e − kN)²/(27k²N²) crossings.

**Albertson's conjecture.** Every graph with chromatic number c ≥ 18 has crossing number at least

> ¼ ⌊c/2⌋ ⌊(c − 1)/2⌋ ⌊(c − 2)/2⌋ ⌊(c − 3)/2⌋.

This is the number of crossings in the known drawings of the complete graph K_c. So it proves Albertson's conjecture for c ≥ 18: a graph has at least as many crossings as the complete graph with the same chromatic number. For c ≤ 18 this was known (Oporowski and Zhao 2009, Albertson, Cranston and Fox 2009, Barát and Tóth 2010, Ackerman 2019), and there is another proof for all c in a [preprint](https://arxiv.org/abs/2609.01682) of Sadhu from September 2026. With a theorem of Dirac the same method works for all c ≥ 9 (Proposition 15 in the paper). The last step of that proof is formalized, the theorem of Dirac is only cited.

**Complete bipartite graphs without one edge.** For all m, n ≥ 1 the crossing number of K_{m,n} without one edge is

> ⌊m/2⌋ ⌊(m − 1)/2⌋ ⌊n/2⌋ ⌊(n − 1)/2⌋ − ⌊(m − 1)/2⌋ ⌊(n − 1)/2⌋.

This was conjectured by Chia and Lee in 2015. The result has been in this repository since December 27, 2026 (version 2). In October 2026 Sadhu announced a [preprint](https://doi.org/10.13140/RG.2.2.30591.44965) on the same question, which was not available to us, and a [preprint](https://doi.org/10.5281/zenodo.25711915) of Chen of December 28, 2026 contains a different proof.

The paper is in [`paper/`](paper/crossing-lemma.pdf). It is the same version as [arXiv:2612.44886](https://arxiv.org/abs/2612.44886). It also contains a consequence for incidences of points and lines and other remarks that are not part of the formal proof; they are listed at the end of Section 1.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/crossing-lemma
cd crossing-lemma
lake exe cache get
lake build
```

On two processor cores `lake build` takes about seven minutes, with up to 3.5 GB of memory for a process. The library uses Lean 4.34.1 and Mathlib.

To trust the results, it is enough to read `Challenge.lean`: about 70 lines of definitions, followed by the fifteen statements and three short definitions for drawings on several planes. The full check with comparator (Linux only) is in [`verify.yml`](.github/workflows/verify.yml). It builds the proof in a sandbox, compares all definitions and statements with `Challenge.lean`, checks the axioms, and checks the proof with the kernel of Lean and with the two independent kernels nanoda and con-ron. It runs after every change of this repository.

| Theorem in [`Challenge.lean`](Challenge.lean) (namespace `CrossingLemma`) | Paper |
|---|---|
| `crossing_number_all` | Theorem 1 |
| `crossing_lemma`, `crossing_lemma_constant` | Corollary 2 |
| `crossing_number_bipartite` | Theorem 3 |
| `crossing_lemma_bipartite`, `crossing_lemma_bipartite_constant`, `crossing_lemma_bipartite_classes` | Corollary 4 |
| `crossing_number_minus_edge` | Corollary 5 |
| `k_planar_edges`, `k_planar_bipartite_edges` | Corollary 6 |
| `planar_crossing_number_lower`, `planar_crossing_lemma`, `planar_crossing_number_bipartite`, `planar_crossing_lemma_bipartite` | Corollary 13 |
| `albertson` | Corollary 14 |

A graph has a finite set of vertices and a finite set of edges, without loops and multiple edges. In a drawing the vertices are different points of the plane, and every edge is an injective continuous path between its endpoints that contains no other vertex. The interiors of two edges have only finitely many common points, the edges cross properly in each of them, and no three edges cross in the same point. The crossing number is the smallest number of crossing points over all these drawings. These are the definitions from OpenAI's formal proof for complete graphs. The statements about earlier work on this page are not part of the formal proof.

## How the proof works

1. Choose a real number for every vertex. Let Λ be the space of all weights z on the oriented edges such that at every vertex the weights, multiplied by the powers up to r of the numbers at the other ends, have sum 0. Its dimension is at least e − (r + 1)n + (r + 2)(r + 1)/2. This is the space of stresses of a framework in (r + 1)-dimensional space.
2. Consider families of weights in Λ that depend on two variables x and u, as symmetric polynomials of degree at most r − 2 in each of them. Put the two numbers of an edge f for x and u and take the weight of an edge g that crosses f. As in OpenAI's proof for complete graphs, the signed crossings of the edges define a bilinear form that vanishes on all these values. So the dimension of the space of values is at most the number of crossings.
3. If all these values are 0, then for every edge f the potential of the flow z that belongs to f is the same in the two angles on the right side of f, one at each end. At every vertex one gets polynomials with more zeros than their degree. It follows that the family is 0, up to families that belong to motions of the framework, and these are compensated by the dimension of Λ.
4. For bipartite graphs the same proof works with one variable for each class.

New compared to OpenAI's proofs are the space Λ for arbitrary graphs, the bound for the kernel in step 3 and the argument with potentials and zeros.

## Where the steps of the proof are

| Step | Paper | Lean | File |
|---|---|---|---|
| Definitions of graphs, drawings and the crossing number | Section 1 | `OAI.Paper170` | `OAI/Combinatorics/CompleteCrossing/Drawing.lean` |
| There is an optimal drawing with polygonal edges in which edges with a common endpoint do not cross | 2.2 | `OAI.Paper170.normalized_minimum_exists` | `OAI/…/CompleteCrossing/Normalization.lean` |
| Cycle pairing, for every graph | Lemma 7 | `OAI.Paper170.cycle_pairing` | `OAI/…/CompleteCrossing/CycleIdentity.lean` |
| Potentials | 2.3 | `exists_potential`, `Form.edge_step` | `CrossingLemma/Potential.lean` |
| Counting zeros | Lemma 8 | `Lines.zero_count` | `CrossingLemma/Lines.lean` |
| Exchange of the two spaces of polynomials | Lemma 9 | `Lines.exchange_inj`, `Lines.exchange_surj` | `CrossingLemma/Exchange.lean` |
| Dimension of Λ | Lemma 10 | `finrank_adm` | `CrossingLemma/Motions.lean` |
| The values at crossing edges are isotropic | Lemma 11 | `Form.isotropic`, `Form.finrank_eval` | `CrossingLemma/Count.lean` |
| The kernel | Lemma 12 | `Lines.window_zero`, `Lines.corner_zero`, `family_zero` | `CrossingLemma/Corner.lean`, `Vertex.lean`, `Kernel.lean` |
| Conclusion for all graphs | Theorem 1 | `Form.count`, `crossing_number_all` | `CrossingLemma/Count.lean`, `AllGraphs.lean` |
| Bipartite graphs, the same steps | Theorem 3 | `Grid.zero_count`, …, `Grid.count`, `crossing_number_bipartite` | `CrossingLemma/Grid.lean`, `GridCorner.lean`, `GridKernel.lean`, `GridCount.lean`, `Bipartite.lean` |
| The corollaries | Section 4 | see the table above | `CrossingLemma/Constants.lean`, `BipartiteConstants.lean` |
| Several planes | Section 5 | `planar_crossing_number_lower` and the two theorems after it, `planar_crossing_lemma_bipartite` | `CrossingLemma/Planes.lean`, `PlanesBipartite.lean` |
| Albertson's conjecture for c ≥ 18: degrees, missing edges, conclusion | Section 6 | `le_degree`, `card_missing_le`, `albertson` | `CrossingLemma/Chromatic.lean` |
| The last step of the proof of Proposition 15 | Section 6 | `crossing_number_critical` | `CrossingLemma/Albertson.lean` |
| K_{m,n} without one edge | Section 7 | `crossing_number_le`, `crossing_number_minus_edge` | `CrossingLemma/Sharp.lean`, drawing of K_{m,n} from `OAI/…/Crossing/BalancedAxisDrawing.lean` |

The files in `CrossingLemma/` are new (about 5400 lines). The 290 files in `OAI/` are unchanged copies from [openai/math](https://github.com/openai/math), see [`NOTICE`](NOTICE). They contain the definitions, the drawings with polygonal edges, the cycle pairing and the drawing of K_{m,n}.

## Open

- What is the best possible constant if e/n → ∞ and e/n² → 0? It lies between 2/27 ≈ 0.0741 and 8/(9π²) ≈ 0.0901.
- For bipartite graphs it lies between 4/27 ≈ 0.148 and 16/(9π²) ≈ 0.180. Is it twice the constant for all graphs?
- Do the inequalities also hold for the independent odd crossing number, where edges with a common endpoint may cross arbitrarily? A [preprint](https://github.com/GhoulRabbit/independent-odd-crossing-lemmas) of Nie of December 28, 2026 extends the method to this case and proves them for r ≤ 4 and for min{p, q} ≤ 3.

## Changes

- Version 4 (29 December 2026), the version on [arXiv](https://arxiv.org/abs/2612.44886): the crossing lemma for bipartite graphs on several planes is added (`planar_crossing_lemma_bipartite`, Corollary 13), and Albertson's conjecture for c ≥ 9 with a theorem of Dirac (Proposition 15). The paper begins the proof with an example, and some steps are explained in more detail. Comparisons with earlier and very recent work are corrected or added (Uyar, Nie, Chen), and the sections on the use of AI are rewritten. All other statements are unchanged.
- Version 3 (28 December 2026): a new theorem for all graphs, which answers the open question in versions 1 and 2 and contains the Harary–Hill conjecture; a new and shorter proof, also for bipartite graphs; better bounds in the crossing lemma and for graphs with few crossings on every edge; new consequences for drawings on several planes and for Albertson's conjecture. The crossing number of K_{m,n} without one edge is no longer claimed as new, because Sadhu announced a preprint about it. Comparisons with earlier work are corrected.
- Version 2 (27 December 2026): the comparison with earlier work is corrected, the preprints of Uyar are taken into account; the crossing number of K_{m,n} without one edge is added.
- Version 1 (27 December 2026)

## Citation

> P. Hungerländer, *A crossing lemma with constant 2/27*, arXiv:2612.44886, 2026, https://arxiv.org/abs/2612.44886

All versions with the Lean project are archived at https://doi.org/10.5281/zenodo.25688183.

## Use of AI

The author initiated and directed this work, and he decided which questions were pursued and which results are in the paper. The large language model Claude Opus 5.6 (Anthropic) developed most of the mathematical arguments, wrote the new parts of the Lean proof, searched the literature and drafted the text. The other arguments come mainly from the proofs that were published by OpenAI. In separate sessions other models checked earlier versions and drafts: Claude Fable 5.2 (Anthropic), GPT-6.3 Astra (OpenAI) and Gemini 4 Neon (Google). The author assumes responsibility for all content. Details are in the section "Tool and computational resource disclosure" of the paper.

## License

Lean files: Apache License 2.0, see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Paper: CC BY 4.0.
