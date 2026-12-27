# A crossing lemma with constant 2/27

[![Lean proof](https://github.com/philipphungerlaender-coder/crossing-lemma/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/crossing-lemma/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25688183.svg)](https://doi.org/10.5281/zenodo.25688183)

**Status: proved.** The five theorems on this page have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and [comparator](https://github.com/leanprover/comparator) confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

The crossing number cr(G) is the smallest number of crossings in a drawing of the graph G in the plane. The crossing lemma (Ajtai, Chvátal, Newborn and Szemerédi 1982, Leighton 1983) says that cr(G) ≥ c · e³/n² for every graph with n vertices and e ≥ 4n edges, with a constant c > 0. The best constant so far was 1/27.3 for e ≥ 7.39n (Büngener, Franz, Kaufmann and Pfister 2026). It is known that c must be smaller than 8/(9π²) ≈ 1/11.1 for n ≪ e ≪ n².

**The crossing lemma with constant 2/27 = 1/13.5:** Every graph with n vertices and e ≥ 2n edges satisfies

> cr(G) ≥ 2/27 · (e − 2n)³/n² − e/2.

For e ≥ 11.1n this is more than e³/(27.3 n²).

**Bipartite graphs:** Let G be a bipartite graph with classes of size m and n and with e edges. For all integers p, q ≥ 0 with p < m or q < n

> cr(G) ≥ pq (e − (q + 1)m − (p + 1)n + (p + 1)(q + 1)).

For p = q = 1 this is the bound from Euler's formula, and for the complete bipartite graph and p = ⌊(m − 1)/2⌋, q = ⌊(n − 1)/2⌋ it is the Zarankiewicz conjecture, which was proved by OpenAI in September 2026. If e ≥ m + n, then

> cr(G) ≥ (e − m − n)³/(27mn) − (m² + mn + n²)/(12mn) · (e − m − n) − (m + n)/8.

So for bipartite graphs with N vertices the constant is 4/27 = 1/6.75. The best constant so far was 1/16.5 (Büngener and Pfister 2024).

**All graphs:** For every graph with n vertices and e edges and all integers p, q ≥ 0 with p + q < n

> cr(G) ≥ 2pq (e − (p + q + 2)n + 2(p + 1)(q + 1)).

**Few crossings on every edge:** If a graph with n vertices has a drawing in which every edge has at most k crossings, then it has at most ((3√3/2)√(k + 1) + 3)n edges, that is, about 2.6√k · n. The best bound for large k so far was 3.7√k · n.

The paper is in [`paper/`](paper/crossing-lemma.pdf).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/crossing-lemma
cd crossing-lemma
lake exe cache get
lake build
```

On two processor cores `lake build` takes about seven minutes, with up to 3.5 GB of memory for a process. The library uses Lean 4.34.1 and Mathlib.

To trust the results, it is enough to read `Challenge.lean`: about 70 lines of definitions, followed by the five statements. The full check with comparator (Linux only) is in [`verify.yml`](.github/workflows/verify.yml). It builds the proof in a sandbox, compares all definitions and statements with `Challenge.lean`, checks the axioms, and checks the proof with the kernel of Lean and with the two independent kernels nanoda and con-ron. It runs after every change of this repository.

| Theorem in [`Challenge.lean`](Challenge.lean) (namespace `CrossingLemma`) | Paper |
|---|---|
| `crossing_number_bipartite` | Theorem 1 |
| `crossing_lemma_bipartite` | Corollary 2 |
| `crossing_number_all` | Corollary 3 |
| `crossing_lemma` | Corollary 4 |
| `k_planar_edges` | Corollary 5 |

A graph has a finite set of vertices and a finite set of edges, without loops and multiple edges. In a drawing the vertices are different points of the plane, and every edge is an injective continuous path between its endpoints that contains no other vertex. Two edges have only finitely many common points, they cross properly in each of them, and no three edges cross in the same point. The crossing number is the smallest number of crossing points over all these drawings. These are the definitions from OpenAI's formal proof for complete graphs. The statements about earlier work on this page are not part of the formal proof.

## How the proof works

1. The proof follows OpenAI's proof of the Zarankiewicz conjecture. The signed crossings of the edges, together with the order of the edges at the vertices, define a bilinear form on the edges that vanishes on pairs of cycles.
2. For every vertex a of one class we take families of polynomials of degree less than q, one for every edge at a, whose moments up to degree q vanish. The bilinear form on these families has rank at most 2q(n − q − 1), because it vanishes on a large subspace that consists of cycles.
3. The part of the form that belongs to one vertex a is nondegenerate, for every order of the edges at a. The part that belongs to two different vertices a and a′ has rank at most the number of crossings between edges at a and edges at a′.
4. An inequality for the dimensions of intersections of subspaces, with a free parameter p, combines these facts.
5. For arbitrary graphs the inequality is averaged over all partitions of the vertices into two classes. With p = q ≈ e/(3n) this gives the constant 2/27.

New compared to the proof for complete bipartite graphs are the arbitrary neighbourhoods of the vertices, the two free parameters p and q, and a short proof of the first part of step 3.

## Where the steps of the proof are

| Step | Lean | File |
|---|---|---|
| Definitions of graphs, drawings and the crossing number | `OAI.Paper170` | `OAI/Combinatorics/CompleteCrossing/Drawing.lean` |
| There is an optimal drawing with polygonal edges in which edges with a common endpoint do not cross | `OAI.Paper170.normalized_minimum_exists` | `OAI/…/CompleteCrossing/Normalization.lean` |
| Cycle pairing, for every graph | `OAI.Paper170.cycle_pairing` | `OAI/…/CompleteCrossing/CycleIdentity.lean` |
| Order of the edges at a vertex | `Order.detect` | `CrossingLemma/Order.lean` |
| Inequality for subspaces | `subspace_inequality` | `CrossingLemma/Subspace.lean`, main step in `OAI/…/Crossing/StageDegreeBound.lean` |
| The bilinear form and the spaces W_a | `form`, `star`, `total`, `finrank_star` | `CrossingLemma/Form.lean` |
| The form vanishes on families of cycles, and its rank | `form_cycle`, `isotropic_rank`, `rank_total` | `CrossingLemma/Rank.lean`, `Algebra.lean` |
| The diagonal blocks and the other blocks | `star_nondegenerate`, `finrank_block` | `CrossingLemma/Star.lean`, `Algebra.lean` |
| Conclusion | `algebraic_bound` | `CrossingLemma/Algebra.lean` |
| Bipartite inequality for the edges between a set S of vertices and its complement in any graph | `cut_crossings` | `CrossingLemma/Cut.lean` |
| All graphs: average over all sets S | `sum_crossings` | `CrossingLemma/Average.lean`, `Main.lean` |
| The five statements | see the table above | `CrossingLemma/Main.lean`, `Consequences.lean` |

The files in `CrossingLemma/` are new (about 2000 lines). The 295 files in `OAI/` are unchanged copies from [openai/math](https://github.com/openai/math), see [`NOTICE`](NOTICE). They contain the definitions, the drawings with polygonal edges, the cycle pairing and the main step of the inequality for subspaces.

## Open

- What is the best possible constant for n ≪ e ≪ n²? It lies between 2/27 ≈ 0.0741 and 8/(9π²) ≈ 0.0901.
- Is cr(G) ≥ r(r − 1)/2 · (e − (r + 1)n + (r + 2)(r + 1)/2) for every graph and 2 ≤ r ≤ (n − 1)/2? For r = 2 this is the bound from Euler's formula, for the complete graph the Harary–Hill number. It gives the same constant 2/27.

## Citation

> P. Hungerländer, *A crossing lemma with constant 2/27*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25688183

## Use of AI

This work is the result of a cooperation between the author and a large language model, Claude (Anthropic), with Claude Opus 5.6 at the effort level Max. The author chose the research direction and decided on the steps of the work. The model was used substantially in all parts, that is, for the mathematical arguments, the formal proof, the literature search and the text. The starting point is the proof that was published by OpenAI. See the section "Tool and computational resource disclosure" of the paper.

## License

Lean files: Apache License 2.0, see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Paper: CC BY 4.0.
