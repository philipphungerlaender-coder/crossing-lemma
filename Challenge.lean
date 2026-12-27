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

namespace CrossingLemma

/-- Bipartite graphs with classes `A` and `B`. For the complete bipartite graph and `p = ⌊(m - 1) / 2⌋`,
`q = ⌊(n - 1) / 2⌋` the left-hand side is the Zarankiewicz number. -/
theorem crossing_number_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B) :
    p * q * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B + (p + 1) * (q + 1)) ≤
      ordinaryCrossingNumber G := by
  sorry

/-- The crossing lemma for bipartite graphs. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {m n e : ℝ} (hm : m = Fintype.card A)
    (hn : n = Fintype.card B) (he : e = Fintype.card E) (h : m + n ≤ e) :
    (e - m - n) ^ 3 / (27 * m * n) - (m ^ 2 + m * n + n ^ 2) / (12 * m * n) * (e - m - n) - (m + n) / 8 ≤
      ordinaryCrossingNumber G := by
  sorry

/-- All graphs. -/
theorem crossing_number_all {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (p q : ℕ)
    (h : p + q < Fintype.card V) :
    2 * (p * q) * ((Fintype.card E : ℤ) - (p + q + 2) * Fintype.card V + 2 * ((p + 1) * (q + 1))) ≤
      (ordinaryCrossingNumber G : ℤ) := by
  sorry

/-- The crossing lemma with the constant `2 / 27`. -/
theorem crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (h : 2 * Fintype.card V ≤ Fintype.card E) :
    2 / 27 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) ^ 3 / (Fintype.card V : ℝ) ^ 2 -
      (Fintype.card E : ℝ) / 2 ≤ ordinaryCrossingNumber G := by
  sorry

/-- A graph that has a drawing with at most `k` crossings on every edge has at most
`(3 √3 / 2 √(k + 1) + 3) n` edges. -/
theorem k_planar_edges {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
    (hD : ∀ e, (crossingPoints D.toContinuousDrawing ∩ edgeInterior D.toContinuousDrawing e).ncard ≤ k) :
    (Fintype.card E : ℝ) ≤ (3 * √3 / 2 * √(k + 1) + 3) * Fintype.card V := by
  sorry

/-- The complete bipartite graph `K_{m,n}` without one edge, that is, a bipartite graph with `m n - 1` edges. The
right-hand side is the Zarankiewicz number. -/
theorem crossing_number_minus_edge {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (m n : ℕ) (hA : Fintype.card A = m)
    (hB : Fintype.card B = n) (hE : Fintype.card E + 1 = m * n) :
    ordinaryCrossingNumber G + (m - 1) / 2 * ((n - 1) / 2) = m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) := by
  sorry

end CrossingLemma
