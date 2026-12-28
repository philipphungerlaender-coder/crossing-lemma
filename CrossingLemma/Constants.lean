import CrossingLemma.AllGraphs

/-! The crossing lemma with the constant `2 / 27`. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

variable {V E : Type} [Fintype V] [Fintype E]

/-- The inequality for all graphs without the positive term of lower order. -/
theorem crossing_number_real (G : Graph V E) (r : ℕ) (h : r < Fintype.card V) :
    (r : ℝ) * (r - 1) / 2 * ((Fintype.card E : ℝ) - (r + 1) * Fintype.card V) ≤ ordinaryCrossingNumber G := by
  have h1 : ((r.choose 2 : ℕ) : ℝ) * ((Fintype.card E : ℝ) - (r + 1) * Fintype.card V + ((r + 2).choose 2 : ℕ)) ≤
      ordinaryCrossingNumber G := by exact_mod_cast crossing_number_all G r h
  have h2 : ((r.choose 2 : ℕ) : ℝ) = r * (r - 1) / 2 := Nat.cast_choose_two ℝ r
  have h3 : (0 : ℝ) ≤ ((r + 2).choose 2 : ℕ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ ((r.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← h2]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h4) h1
  linarith

/-- Twice the number of edges is at most `n (n - 1)`. -/
theorem two_mul_edges_le (G : Graph V E) :
    2 * (Fintype.card E : ℝ) ≤ Fintype.card V * ((Fintype.card V : ℝ) - 1) := by
  have h1 := card_edges_le' G
  have h2 : (Fintype.card E : ℝ) ≤ ((Fintype.card V).choose 2 : ℕ) := by exact_mod_cast h1
  rw [Nat.cast_choose_two] at h2
  linarith

/-- The crossing lemma. -/
theorem crossing_lemma (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E)
    (h : 3 * n ≤ e) : e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) ≤ ordinaryCrossingNumber G := by
  have hcr : (0 : ℝ) ≤ ordinaryCrossingNumber G := Nat.cast_nonneg _
  have hE := two_mul_edges_le G
  rw [← hn, ← he] at hE
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = e / n - 3 / 2 := ⟨_, rfl⟩
  have hey : e = (y + 3 / 2) * n := by rw [hy]; field_simp; ring
  have hy1 : 3 / 2 ≤ y := by
    have : 3 * n ≤ (y + 3 / 2) * n := by rw [← hey]; exact h
    have := le_of_mul_le_mul_right this hpos
    linarith
  have h3 : e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) = (2 / 27 * y ^ 3 - y / 6) * n := by
    rw [hey]; field_simp; ring
  rw [h3]
  -- the integer next to `2 y / 3 + 1 / 2`
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌊2 * y / 3 + 1⌋₊ := ⟨_, rfl⟩
  have hr1 : (r : ℝ) ≤ 2 * y / 3 + 1 := by rw [hr]; exact Nat.floor_le (by linarith)
  have hr2 : 2 * y / 3 < r := by have := Nat.lt_floor_add_one (2 * y / 3 + 1); rw [← hr] at this; linarith
  have hlt : r < Fintype.card V := by
    have h4 : 2 * (y + 3 / 2) ≤ n - 1 := by
      have : 2 * (y + 3 / 2) * n ≤ (n - 1) * n := by rw [hey] at hE; linarith
      exact le_of_mul_le_mul_right this hpos
    have : (r : ℝ) < Fintype.card V := by rw [← hn]; linarith
    exact_mod_cast this
  have key := crossing_number_real G r hlt
  rw [← hn, ← he] at key
  refine le_trans ?_ key
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = r - 1 / 2 - 2 * y / 3 := ⟨_, rfl⟩
  have hrδ : (r : ℝ) = 2 * y / 3 + δ + 1 / 2 := by rw [hδ]; ring
  have h5 : (r : ℝ) * (r - 1) / 2 * (e - (r + 1) * n) =
      (2 / 27 * y ^ 3 - y / 6) * n + (1 - 4 * δ ^ 2) * (y + δ) / 8 * n := by
    rw [hey, hrδ]; ring
  rw [h5]
  have h6 : δ ≤ 1 / 2 := by linarith
  have h7 : -(1 / 2) ≤ δ := by linarith
  have h8 : 0 ≤ (1 - 4 * δ ^ 2) * (y + δ) / 8 * n := by
    have h9 : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith
    have h10 : 0 ≤ y + δ := by linarith
    positivity
  linarith

/-- The crossing lemma with a constant that depends only on a lower bound `c` for `e / n`. For `c → ∞` the constant
tends to `2 / 27`. -/
theorem crossing_lemma_constant (G : Graph V E) {n e c : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E)
    (hc : 3 ≤ c) (h : c * n ≤ e) :
    (c - 3) * (2 * c - 3) / (27 * c ^ 2) * e ^ 3 / n ^ 2 ≤ ordinaryCrossingNumber G := by
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  refine le_trans ?_ (crossing_lemma G hn he (le_trans (mul_le_mul_of_nonneg_right hc hn0) h))
  obtain ⟨x, hx⟩ : ∃ x, x = e / n := ⟨_, rfl⟩
  have hex : e = x * n := by rw [hx]; field_simp
  have hcx : c ≤ x := by rw [hex] at h; exact le_of_mul_le_mul_right h hpos
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : (c - 3) * (2 * c - 3) / (27 * c ^ 2) * e ^ 3 / n ^ 2 =
      (1 - 3 / c) * (2 - 3 / c) / 27 * x ^ 3 * n := by rw [hex]; field_simp
  have h2 : e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) =
      (1 - 3 / x) * (2 - 3 / x) / 27 * x ^ 3 * n := by rw [hex]; field_simp
  rw [h1, h2]
  have h3 : 3 / x ≤ 3 / c := div_le_div_of_nonneg_left (by norm_num) hc0 hcx
  have h4 : 3 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
  have h5 : (1 - 3 / c) * (2 - 3 / c) ≤ (1 - 3 / x) * (2 - 3 / x) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  gcongr

/-- Every crossing point lies on two edges. -/
theorem two_mul_crossingCount_le {V E : Type} [Fintype E] {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
    (hD : ∀ e, (crossingPoints D.toContinuousDrawing ∩ edgeInterior D.toContinuousDrawing e).ncard ≤ k) :
    2 * crossingCount D ≤ k * Fintype.card E := by
  have h1 : ∀ e, (D.crossings_finite.toFinset.filter fun x => x ∈ edgeInterior D.toContinuousDrawing e).card ≤ k := by
    intro e
    refine le_trans (le_of_eq ?_) (hD e)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x; simp
  have h2 : ∀ x ∈ D.crossings_finite.toFinset,
      2 ≤ (univ.filter fun e => x ∈ edgeInterior D.toContinuousDrawing e).card := by
    intro x hx
    obtain ⟨e, f, hef, he, hf⟩ := D.crossings_finite.mem_toFinset.mp hx
    rw [← card_pair hef]
    apply card_le_card
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact mem_filter.mpr ⟨mem_univ _, he⟩
    · rw [mem_singleton.mp hg]; exact mem_filter.mpr ⟨mem_univ _, hf⟩
  calc 2 * crossingCount D = ∑ _x ∈ D.crossings_finite.toFinset, 2 := by
        rw [sum_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ ∑ x ∈ D.crossings_finite.toFinset, (univ.filter fun e => x ∈ edgeInterior D.toContinuousDrawing e).card :=
        sum_le_sum h2
    _ = ∑ e, (D.crossings_finite.toFinset.filter fun x => x ∈ edgeInterior D.toContinuousDrawing e).card := by
        simp_rw [card_filter]; exact sum_comm
    _ ≤ ∑ _e : E, k := sum_le_sum fun e _ => h1 e
    _ = k * Fintype.card E := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- If every edge has at most `k` crossings, there are at most `(9 + 3 √(12 k + 1)) / 4 n` edges. -/
theorem k_planar_edges {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
    (hD : ∀ e, (crossingPoints D.toContinuousDrawing ∩ edgeInterior D.toContinuousDrawing e).ncard ≤ k) :
    (Fintype.card E : ℝ) ≤ (9 + 3 * √(12 * k + 1)) / 4 * Fintype.card V := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Fintype.card E := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(12 * k + 1) := ⟨_, rfl⟩
  rw [← hn, ← he, ← hs]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs2 : s ^ 2 = 12 * k + 1 := by rw [hs, Real.sq_sqrt (by positivity)]
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr (by linarith)
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · have h3 := two_mul_edges_le G
    rw [← hn, ← he, ← h0] at h3
    rw [← h0]
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x, x = e / n := ⟨_, rfl⟩
  have hex : e = x * n := by rw [hx]; field_simp
  have hxs : (9 + 3 * s) / 4 < x := by rw [hex] at hcon; exact lt_of_mul_lt_mul_right hcon hn0
  have hx0 : 0 < x := by linarith
  have h3 := crossing_lemma G hn he (by rw [hex]; exact mul_le_mul_of_nonneg_right (by linarith) hn0)
  have h4 : (ordinaryCrossingNumber G : ℝ) ≤ k * e / 2 := by
    have h5 := two_mul_crossingCount_le D k hD
    have h6 : ordinaryCrossingNumber G ≤ crossingCount D := Nat.sInf_le ⟨D, rfl⟩
    have h7 : (2 : ℝ) * crossingCount D ≤ k * e := by rw [he]; exact_mod_cast h5
    have h8 : (ordinaryCrossingNumber G : ℝ) ≤ crossingCount D := by exact_mod_cast h6
    linarith
  have h5 : e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) = (x - 3) * (2 * x - 3) / 27 * (x * n) := by
    rw [hex]; field_simp
  have h6 : (x - 3) * (2 * x - 3) / 27 * (x * n) ≤ k / 2 * (x * n) := by
    rw [← h5]
    refine h3.trans (h4.trans (le_of_eq ?_))
    rw [hex]; ring
  have h7 : (x - 3) * (2 * x - 3) / 27 ≤ k / 2 := le_of_mul_le_mul_right h6 (mul_pos hx0 hpos)
  have h8 : (3 * s) ^ 2 < (4 * x - 9) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  nlinarith

end CrossingLemma
