import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Path
import Mathlib.Analysis.Real.Sqrt

/-!
# A crossing lemma: definitions and statements

The definitions (graphs, drawings in the plane, crossing number) are the ones of OpenAI's proof for complete graphs
(`lean/OAI/Combinatorics/CompleteCrossing/Drawing.lean` and `lean/ComparatorChallenges/CompleteCrossing.lean` in
github.com/openai/math, commit 0364b3e, Apache License 2.0).
-/

namespace OAI

noncomputable section
open Set
open scoped BigOperators Classical

namespace Paper170

abbrev Plane := ℝ × ℝ

/-- One chosen orientation of each edge of a finite simple graph. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e
  simple : ∀ e f, ((src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f)) → e = f

variable {V E : Type} (G : Graph V E)

/-- Actual injective continuous edge arcs, with unrestricted routing. -/
structure ContinuousDrawing where
  vertex : V → Plane
  vertex_injective : Function.Injective vertex
  edge : ∀ e : E, Path (vertex (G.src e)) (vertex (G.dst e))
  edge_injective : ∀ e, Function.Injective (edge e)
  interior_avoids_vertices : ∀ e t, t ∈ Ioo (0 : unitInterval) 1 →
    ∀ v, edge e t ≠ vertex v

variable {G}

def edgeInterior (D : ContinuousDrawing G) (e : E) : Set Plane :=
  D.edge e '' Ioo (0 : unitInterval) 1

/-- A proper double crossing is locally homeomorphic to two coordinate axes. -/
structure ProperCrossing (A B : Set Plane) (x : Plane) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
    x ∈ chart.source ∧ chart x = (0, 0) ∧
    chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
    chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}

/-- Spatial intersection points. Different meetings of the same pair remain distinct. -/
def crossingPoints (D : ContinuousDrawing G) : Set Plane :=
  {x | ∃ e f : E, e ≠ f ∧ x ∈ edgeInterior D e ∧ x ∈ edgeInterior D f}

structure AdmissibleDrawing (G : Graph V E) extends ContinuousDrawing G where
  crossings_finite : (crossingPoints toContinuousDrawing).Finite
  crossings_proper : ∀ e f, e ≠ f → ∀ x,
    x ∈ edgeInterior toContinuousDrawing e → x ∈ edgeInterior toContinuousDrawing f →
      ProperCrossing (edgeInterior toContinuousDrawing e) (edgeInterior toContinuousDrawing f) x
  no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
    edgeInterior toContinuousDrawing e ∩ edgeInterior toContinuousDrawing f ∩
      edgeInterior toContinuousDrawing g = ∅

def crossingCount (D : AdmissibleDrawing G) : ℕ := D.crossings_finite.toFinset.card

/-- The minimum spatial crossing count over admissible drawings. -/
def ordinaryCrossingNumber (G : Graph V E) : ℕ := sInf (range (@crossingCount V E G))

end Paper170

end

end OAI

open OAI.Paper170
open scoped BigOperators

namespace CrossingLemma

/-- The inequality for all graphs. For the complete graph and `r = ⌊(n - 1) / 2⌋` the left-hand side is the number in
the Harary-Hill conjecture, which OpenAI proved. -/
theorem crossing_number_all {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (r : ℕ) (h : r < Fintype.card V) :
    ((r.choose 2 : ℕ) : ℤ) * ((Fintype.card E : ℤ) - (r + 1) * Fintype.card V + ((r + 2).choose 2 : ℕ)) ≤
      ordinaryCrossingNumber G := by
  sorry

/-- The crossing lemma. -/
theorem crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) (h : 3 * n ≤ e) :
    e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) ≤ ordinaryCrossingNumber G := by
  sorry

/-- The crossing lemma with a constant that depends only on a lower bound `c` for `e / n`. For `c → ∞` the constant
tends to `2 / 27`. -/
theorem crossing_lemma_constant {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e c : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) (hc : 3 ≤ c) (h : c * n ≤ e) :
    (c - 3) * (2 * c - 3) / (27 * c ^ 2) * e ^ 3 / n ^ 2 ≤ ordinaryCrossingNumber G := by
  sorry

/-- A graph with `n` vertices that has a drawing with at most `k` crossings on every edge has at most
`(9 + 3 √(12 k + 1)) / 4 n` edges. -/
theorem k_planar_edges {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
    (hD : ∀ e, (crossingPoints D.toContinuousDrawing ∩ edgeInterior D.toContinuousDrawing e).ncard ≤ k) :
    (Fintype.card E : ℝ) ≤ (9 + 3 * √(12 * k + 1)) / 4 * Fintype.card V := by
  sorry

/-- Albertson's conjecture for `c ≥ 18`: if every assignment of `c - 1` colors to the vertices gives the same color to
both endpoints of some edge, then the graph has at least as many crossings as the known drawings of the complete graph
with `c` vertices. -/
theorem albertson {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (c : ℕ) (hc : 18 ≤ c)
    (hG : ∀ f : V → Fin (c - 1), ∃ e, f (G.src e) = f (G.dst e)) :
    c / 2 * ((c - 1) / 2) * ((c - 2) / 2) * ((c - 3) / 2) ≤ 4 * ordinaryCrossingNumber G := by
  sorry

/-- The inequality for bipartite graphs with classes `A` and `B`. For the complete bipartite graph `K_{m,n}`,
`p = ⌊(m - 1) / 2⌋` and `q = ⌊(n - 1) / 2⌋` the left-hand side is the number in the Zarankiewicz conjecture, which
OpenAI proved. -/
theorem crossing_number_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B) :
    p * q * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B + (p + 1) * (q + 1)) ≤
      ordinaryCrossingNumber G := by
  sorry

/-- The crossing lemma for bipartite graphs with `N` vertices. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {N e : ℝ} (hN : N = Fintype.card A + Fintype.card B)
    (he : e = Fintype.card E) :
    (e - 2 * N) * (2 * e - N) ^ 2 / (27 * N ^ 2) ≤ ordinaryCrossingNumber G := by
  sorry

/-- The crossing lemma for bipartite graphs with a constant that depends only on a lower bound `c` for `e / N`.
For `c → ∞` the constant tends to `4 / 27`. -/
theorem crossing_lemma_bipartite_constant {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {N e c : ℝ} (hN : N = Fintype.card A + Fintype.card B)
    (he : e = Fintype.card E) (hc : 2 ≤ c) (h : c * N ≤ e) :
    (c - 2) * (2 * c - 1) ^ 2 / (27 * c ^ 3) * e ^ 3 / N ^ 2 ≤ ordinaryCrossingNumber G := by
  sorry

/-- The crossing lemma for bipartite graphs with `m` vertices in one class and `n` in the other. -/
theorem crossing_lemma_bipartite_classes {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {m n e : ℝ} (hm : m = Fintype.card A)
    (hn : n = Fintype.card B) (he : e = Fintype.card E) (h : m + n ≤ e) :
    (e - m - n) ^ 3 / (27 * m * n) - (m ^ 2 + m * n + n ^ 2) / (12 * m * n) * (e - m - n) - (m + n) / 8 ≤
      ordinaryCrossingNumber G := by
  sorry

/-- A bipartite graph with `N` vertices that has a drawing with at most `k` crossings on every edge has at most
`(3 + √(27 / 2 k + 1)) / 2 N` edges. -/
theorem k_planar_bipartite_edges {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {G : Graph (A ⊕ B) E}
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (D : AdmissibleDrawing G) (k : ℕ)
    (hD : ∀ e, (crossingPoints D.toContinuousDrawing ∩ edgeInterior D.toContinuousDrawing e).ncard ≤ k) :
    (Fintype.card E : ℝ) ≤ (3 + √(27 / 2 * k + 1)) / 2 * (Fintype.card A + Fintype.card B) := by
  sorry

/-- The complete bipartite graph `K_{m,n}` without one edge, that is, a bipartite graph with `m n - 1` edges. The
right-hand side is the number in the Zarankiewicz conjecture. -/
theorem crossing_number_minus_edge {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (m n : ℕ) (hA : Fintype.card A = m)
    (hB : Fintype.card B = n) (hE : Fintype.card E + 1 = m * n) :
    ordinaryCrossingNumber G + (m - 1) / 2 * ((n - 1) / 2) = m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) := by
  sorry

/-! ### Several planes -/

/-- The subgraph of the edges with the property `P`, with the same vertices. -/
def restrict {V E : Type} (G : Graph V E) (P : E → Prop) : Graph V {e // P e} where
  src e := G.src e.val
  dst e := G.dst e.val
  loopless e := G.loopless e.val
  simple e f h := Subtype.ext (G.simple e.val f.val h)

/-- The number of crossings if the edge `e` is drawn in the plane number `plane e` and the drawing in every plane has
as few crossings as possible. -/
noncomputable def planesCrossings {V E : Type} (G : Graph V E) {k : ℕ} (plane : E → Fin k) : ℕ :=
  ∑ i, ordinaryCrossingNumber (restrict G (fun e => plane e = i))

/-- The `k`-planar crossing number: the smallest number of crossings if the edges are divided among `k` planes. For
`k = 2` it is called the biplanar crossing number. -/
noncomputable def planarCrossingNumber {V E : Type} (G : Graph V E) (k : ℕ) : ℕ :=
  sInf (Set.range (planesCrossings G (k := k)))

/-- All graphs on `k` planes. -/
theorem planar_crossing_number_lower {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (k r : ℕ) (hk : 0 < k)
    (h : r < Fintype.card V) :
    ((r.choose 2 : ℕ) : ℤ) *
        ((Fintype.card E : ℤ) - k * ((r + 1) * Fintype.card V) + k * ((r + 2).choose 2 : ℕ)) ≤
      planarCrossingNumber G k := by
  sorry

/-- The crossing lemma for `k` planes. -/
theorem planar_crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (k : ℕ) (hk : 0 < k) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) (h : 3 * k * n ≤ 2 * e) :
    e * (e - 3 * k * n) * (2 * e - 3 * k * n) / (27 * k ^ 2 * n ^ 2) ≤ planarCrossingNumber G k := by
  sorry

/-- Bipartite graphs on `k` planes. -/
theorem planar_crossing_number_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (k p q : ℕ) (hk : 0 < k)
    (h : p < Fintype.card A ∨ q < Fintype.card B) :
    (p * q : ℤ) * ((Fintype.card E : ℤ) - k * ((q + 1) * Fintype.card A) - k * ((p + 1) * Fintype.card B) +
        k * ((p + 1) * (q + 1))) ≤ planarCrossingNumber G k := by
  sorry

/-- The crossing lemma for bipartite graphs with `N` vertices on `k` planes. -/
theorem planar_crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (k : ℕ) (hk : 0 < k) {N e : ℝ}
    (hN : N = Fintype.card A + Fintype.card B) (he : e = Fintype.card E) :
    (e - 2 * k * N) * (2 * e - k * N) ^ 2 / (27 * k ^ 2 * N ^ 2) ≤ planarCrossingNumber G k := by
  sorry

end CrossingLemma
