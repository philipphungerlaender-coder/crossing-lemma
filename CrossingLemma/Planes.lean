import CrossingLemma.Bipartite
import Mathlib.Data.Nat.Choose.Cast

/-! Several planes: the edges of a graph are divided among `k` planes with the same vertices. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170

namespace CrossingLemma

/-- The subgraph of the edges with the property `P`, with the same vertices. -/
def restrict {V E : Type} (G : Graph V E) (P : E → Prop) : Graph V {e // P e} where
  src e := G.src e.val
  dst e := G.dst e.val
  loopless e := G.loopless e.val
  simple e f h := Subtype.ext (G.simple e.val f.val h)

/-- The number of crossings if the edge `e` is drawn in the plane number `plane e` and the drawing in every plane has
as few crossings as possible. -/
def planesCrossings {V E : Type} (G : Graph V E) {k : ℕ} (plane : E → Fin k) : ℕ :=
  ∑ i, ordinaryCrossingNumber (restrict G (fun e => plane e = i))

/-- The `k`-planar crossing number: the smallest number of crossings if the edges are divided among `k` planes. For
`k = 2` it is called the biplanar crossing number. -/
def planarCrossingNumber {V E : Type} (G : Graph V E) (k : ℕ) : ℕ :=
  sInf (Set.range (planesCrossings G (k := k)))

theorem planarCrossingNumber_attained {V E : Type} (G : Graph V E) {k : ℕ} (hk : 0 < k) :
    ∃ plane : E → Fin k, planesCrossings G plane = planarCrossingNumber G k := by
  have h : (Set.range (planesCrossings G (k := k))).Nonempty := ⟨_, ⟨fun _ => ⟨0, hk⟩, rfl⟩⟩
  exact Nat.sInf_mem h

theorem sum_card_planes {E : Type} [Fintype E] {k : ℕ} (plane : E → Fin k) :
    ∑ i, Fintype.card {e // plane e = i} = Fintype.card E := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv plane)

/-- A bound that is linear in the number of edges can be added over the planes. -/
theorem planes_linear {V E : Type} [Fintype E] (G : Graph V E) {k : ℕ} (hk : 0 < k) (c d : ℤ)
    (h : ∀ P : E → Prop, c * (Fintype.card {e // P e} : ℤ) + d ≤ ordinaryCrossingNumber (restrict G P)) :
    c * (Fintype.card E : ℤ) + k * d ≤ planarCrossingNumber G k := by
  obtain ⟨plane, hplane⟩ := planarCrossingNumber_attained G hk
  rw [← hplane, ← sum_card_planes plane]
  unfold planesCrossings
  push_cast
  calc c * ∑ i, (Fintype.card {e // plane e = i} : ℤ) + k * d
      = ∑ i : Fin k, (c * (Fintype.card {e // plane e = i} : ℤ) + d) := by
        rw [sum_add_distrib, mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, (ordinaryCrossingNumber (restrict G (fun e => plane e = i)) : ℤ) := by
        apply sum_le_sum
        intro i _
        have h1 := h (fun e => plane e = i)
        convert h1

/-- All graphs on `k` planes. -/
theorem planar_crossing_number_lower {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (k r : ℕ) (hk : 0 < k)
    (h : r < Fintype.card V) :
    ((r.choose 2 : ℕ) : ℤ) *
        ((Fintype.card E : ℤ) - k * ((r + 1) * Fintype.card V) + k * ((r + 2).choose 2 : ℕ)) ≤
      planarCrossingNumber G k := by
  have h1 := planes_linear G hk ((r.choose 2 : ℕ) : ℤ)
    (((r.choose 2 : ℕ) : ℤ) * (-((r + 1) * Fintype.card V) + ((r + 2).choose 2 : ℕ)))
    (fun P => by
      have h2 := crossing_number_all (restrict G P) r h
      refine le_trans (le_of_eq ?_) h2
      ring)
  refine le_trans (le_of_eq ?_) h1
  ring

/-- Bipartite graphs on `k` planes. -/
theorem planar_crossing_number_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (k p q : ℕ) (hk : 0 < k)
    (h : p < Fintype.card A ∨ q < Fintype.card B) :
    (p * q : ℤ) * ((Fintype.card E : ℤ) - k * ((q + 1) * Fintype.card A) - k * ((p + 1) * Fintype.card B) +
        k * ((p + 1) * (q + 1))) ≤ planarCrossingNumber G k := by
  have h1 := planes_linear G hk (p * q : ℤ)
    ((p * q : ℤ) * (-((q + 1) * Fintype.card A) - (p + 1) * Fintype.card B + (p + 1) * (q + 1)))
    (fun P => by
      have h2 := crossing_number_bipartite (restrict G P) (fun e => hG e.val) p q h
      refine le_trans (le_of_eq ?_) h2
      ring)
  refine le_trans (le_of_eq ?_) h1
  ring

/-- The complete graph with `n` vertices on `k` planes. -/
theorem planarCrossingNumber_complete {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (k r n : ℕ) (hk : 0 < k)
    (hn : Fintype.card V = n) (he : Fintype.card E = n.choose 2) (h : r < n) :
    ((r.choose 2 : ℕ) : ℤ) * (((n.choose 2 : ℕ) : ℤ) - k * ((r + 1) * n) + k * ((r + 2).choose 2 : ℕ)) ≤
      planarCrossingNumber G k := by
  have h1 := planar_crossing_number_lower G k r hk (by omega)
  rw [hn, he] at h1
  exact h1

/-- The best integer `r` is the integer part of `2 x / 3`. -/
theorem cubic_le_linear {x : ℝ} (hx : 3 / 2 ≤ x) :
    x * (x - 3) * (2 * x - 3) / 27 ≤ ((⌊2 * x / 3⌋₊.choose 2 : ℕ) : ℝ) * (x - ⌊2 * x / 3⌋₊ - 1) := by
  have h1 : ((⌊2 * x / 3⌋₊ : ℕ) : ℝ) ≤ 2 * x / 3 := Nat.floor_le (by linarith)
  have h2 : 2 * x / 3 < (⌊2 * x / 3⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have h3 : 1 ≤ ⌊2 * x / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  generalize ⌊2 * x / 3⌋₊ = r at h1 h2 h3 ⊢
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast h3
  rw [Nat.cast_choose_two]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 * x / 3 - r := ⟨_, rfl⟩
  have hx' : x = 3 * (r + u) / 2 := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  have key : (r : ℝ) * (r - 1) / 2 * (x - r - 1) - x * (x - 3) * (2 * x - 3) / 27 =
      u * (1 - u) * (3 * r / 2 + u / 2 - 1) / 2 := by rw [hx']; ring
  have h4 : 0 ≤ u * (1 - u) * (3 * r / 2 + u / 2 - 1) :=
    mul_nonneg (mul_nonneg hu0 hu1) (by linarith)
  linarith

/-- The crossing lemma for `k` planes: a graph with `n` vertices and `e ≥ 3 k n / 2` edges has at least
`e (e - 3 k n) (2 e - 3 k n) / (27 k² n²)` crossings if its edges are divided among `k` planes. -/
theorem planar_crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (k : ℕ) (hk : 0 < k) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) (h : 3 * k * n ≤ 2 * e) :
    e * (e - 3 * k * n) * (2 * e - 3 * k * n) / (27 * k ^ 2 * n ^ 2) ≤ planarCrossingNumber G k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have : n = 0 := by rw [hn, h0]; simp
    rw [this]; simp
  have hn0 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast h0
  have hkn : (0 : ℝ) < k * n := by positivity
  set x : ℝ := e / (k * n) with hxdef
  have hx : 3 / 2 ≤ x := by rw [hxdef, le_div_iff₀ hkn]; linarith
  have he' : e = x * (k * n) := by rw [hxdef]; field_simp
  -- the integer `r` is smaller than the number of vertices
  have hE : e ≤ n * (n - 1) / 2 := by
    have h1 := card_edges_le' G
    have h2 : (Fintype.card E : ℝ) ≤ ((Fintype.card V).choose 2 : ℕ) := by exact_mod_cast h1
    rw [Nat.cast_choose_two] at h2
    rw [he, hn]; exact h2
  have hxn : x ≤ n / 2 := by
    rw [hxdef, div_le_iff₀ hkn]
    nlinarith
  have hr : ⌊2 * x / 3⌋₊ < Fintype.card V := by
    rw [Nat.floor_lt (by linarith)]
    rw [← hn]; linarith
  have h1 := planar_crossing_number_lower G k _ hk hr
  have h2 : (((⌊2 * x / 3⌋₊.choose 2 : ℕ) : ℤ) *
      ((Fintype.card E : ℤ) - k * ((⌊2 * x / 3⌋₊ + 1) * Fintype.card V) +
        k * ((⌊2 * x / 3⌋₊ + 2).choose 2 : ℕ)) : ℝ) ≤ planarCrossingNumber G k := by exact_mod_cast h1
  have h3 := cubic_le_linear hx
  generalize ⌊2 * x / 3⌋₊ = r at h2 h3
  push_cast at h2
  rw [← hn, ← he] at h2
  have h4 : (0 : ℝ) ≤ (r.choose 2 : ℕ) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ ((r + 2).choose 2 : ℕ) := Nat.cast_nonneg _
  have h6 : e * (e - 3 * k * n) * (2 * e - 3 * k * n) / (27 * k ^ 2 * n ^ 2) =
      k * n * (x * (x - 3) * (2 * x - 3) / 27) := by
    rw [he']; field_simp
  have h7 := mul_le_mul_of_nonneg_left h3 hkn.le
  have h8 : 0 ≤ ((r.choose 2 : ℕ) : ℝ) * (k * ((r + 2).choose 2 : ℕ)) := by positivity
  rw [h6]
  refine h7.trans (le_trans ?_ h2)
  have h9 : (k * n : ℝ) * (((r.choose 2 : ℕ) : ℝ) * (x - r - 1)) =
      ((r.choose 2 : ℕ) : ℝ) * (e - k * ((r + 1) * n)) := by rw [he']; ring
  rw [h9]
  nlinarith

end CrossingLemma
