import CrossingLemma.Bipartite
import CrossingLemma.Constants

/-! The crossing lemma for bipartite graphs, with the constant `4 / 27` in terms of the number `N` of all vertices
and with `1 / 27` in terms of the product `m n` of the sizes of the two classes. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

/-- A bipartite graph has at most `m n` edges. -/
theorem card_edges_bipartite (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) :
    Fintype.card E ≤ Fintype.card A * Fintype.card B := by
  have h : ∀ e, ∃ ab : A × B, (G.src e = Sum.inl ab.1 ∧ G.dst e = Sum.inr ab.2) ∨
      (G.src e = Sum.inr ab.2 ∧ G.dst e = Sum.inl ab.1) := by
    intro e
    have h1 := hG e
    rcases h2 : G.src e with a | b <;> rcases h3 : G.dst e with a' | b' <;> rw [h2, h3] at h1
    · exact absurd rfl h1
    · exact ⟨(a, b'), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(a', b), Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl h1
  choose φ hφ using h
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective φ
  intro e f hef
  apply G.simple
  have he := hφ e
  have hf := hφ f
  rw [← hef] at hf
  rcases he with he | he <;> rcases hf with hf | hf
  · left; exact ⟨he.1.trans hf.1.symm, he.2.trans hf.2.symm⟩
  · right; exact ⟨he.1.trans hf.2.symm, he.2.trans hf.1.symm⟩
  · right; exact ⟨he.1.trans hf.2.symm, he.2.trans hf.1.symm⟩
  · left; exact ⟨he.1.trans hf.1.symm, he.2.trans hf.2.symm⟩

/-- The crossing lemma for bipartite graphs with `N` vertices. -/
theorem crossing_lemma_bipartite (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft)
    {N e : ℝ} (hN : N = Fintype.card A + Fintype.card B) (he : e = Fintype.card E) :
    (e - 2 * N) * (2 * e - N) ^ 2 / (27 * N ^ 2) ≤ ordinaryCrossingNumber G := by
  have hcr : (0 : ℝ) ≤ ordinaryCrossingNumber G := Nat.cast_nonneg _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card A := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card B := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rw [← hm, ← hn] at hN
  have hN0 : 0 ≤ N := by linarith
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  -- for at most `2 N` edges the left-hand side is not positive
  rcases le_or_gt e (2 * N) with h | h
  · refine le_trans ?_ hcr
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨y, hy⟩ : ∃ y, y = e / N - 1 := ⟨_, rfl⟩
  have hey : e = (y + 1) * N := by rw [hy]; field_simp; ring
  have hy1 : 1 < y := by
    have : 2 * N < (y + 1) * N := by rw [← hey]; exact h
    have := lt_of_mul_lt_mul_right this hN0
    linarith
  have h3 : (e - 2 * N) * (2 * e - N) ^ 2 / (27 * N ^ 2) = (y - 1) * (2 * y + 1) ^ 2 / 27 * N := by
    rw [hey]; field_simp; ring
  rw [h3]
  have hE : e ≤ m * n := by rw [he, hm, hn]; exact_mod_cast card_edges_bipartite G hG
  have hP : 0 < m * n := by linarith
  have hmp : 0 < m := pos_of_mul_pos_left hP hn0
  have hnp : 0 < n := pos_of_mul_pos_right hP hm0
  -- the degrees are at most `m` and `n`
  have hym : y + 1 < m := by
    have h4 : (y + 1) * n < m * n := by rw [hey, hN] at hE; nlinarith
    exact lt_of_mul_lt_mul_right h4 hn0
  have hyn : y + 1 < n := by
    have h4 : (y + 1) * m < n * m := by rw [hey, hN] at hE; nlinarith
    exact lt_of_mul_lt_mul_right h4 hm0
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = ⌊2 * y / 3 + 1 / 3⌋₊ := ⟨_, rfl⟩
  have hp1 : (p : ℝ) ≤ 2 * y / 3 + 1 / 3 := by rw [hp]; exact Nat.floor_le (by linarith)
  have hp2 : 2 * y / 3 - 2 / 3 < p := by
    have := Nat.lt_floor_add_one (2 * y / 3 + 1 / 3); rw [← hp] at this; linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hpm : p < Fintype.card A := by
    have : (p : ℝ) < Fintype.card A := by rw [← hm]; linarith
    exact_mod_cast this
  have hpn : p < Fintype.card B := by
    have : (p : ℝ) < Fintype.card B := by rw [← hn]; linarith
    exact_mod_cast this
  rcases le_or_gt (2 * y / 3 - 1 / 3) p with hd | hd
  · -- `p = 2 y / 3 + δ` with `|δ| ≤ 1 / 3`, and `q = p`
    have h4 := crossing_number_bipartite G hG p p (Or.inl hpm)
    have key : (p : ℝ) * p * (e - (p + 1) * m - (p + 1) * n + (p + 1) * (p + 1)) ≤ ordinaryCrossingNumber G := by
      rw [hm, hn, he]; exact_mod_cast h4
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = p - 2 * y / 3 := ⟨_, rfl⟩
    have hpδ : (p : ℝ) = 2 * y / 3 + δ := by rw [hδ]; ring
    have h5 : (p : ℝ) * p * (y - p) = (y - 1) * (2 * y + 1) ^ 2 / 27 +
        (1 / 3 - δ) * ((1 / 3 + δ) * y + ((δ + 1 / 6) ^ 2 + 1 / 12)) := by rw [hpδ]; ring
    have h6 : 0 ≤ (1 / 3 - δ) * ((1 / 3 + δ) * y + ((δ + 1 / 6) ^ 2 + 1 / 12)) := by
      apply mul_nonneg (by linarith)
      have : 0 ≤ (1 / 3 + δ) * y := mul_nonneg (by linarith) (by linarith)
      positivity
    calc (y - 1) * (2 * y + 1) ^ 2 / 27 * N ≤ (p : ℝ) * p * (y - p) * N :=
          mul_le_mul_of_nonneg_right (by linarith) hN0
      _ = (p : ℝ) * p * (e - (p + 1) * m - (p + 1) * n) := by rw [hey, hN]; ring
      _ ≤ (p : ℝ) * p * (e - (p + 1) * m - (p + 1) * n + (p + 1) * (p + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (0 : ℝ) ≤ (p + 1) * (p + 1) := by positivity
          linarith
      _ ≤ _ := key
  · -- `p + 1 / 2 = 2 y / 3 + δ` with `|δ| ≤ 1 / 6`, and the free factor `p + 1` belongs to the larger class
    have key : (p : ℝ) * (p + 1) * (e - (p + 1) * N - N / 2) ≤ ordinaryCrossingNumber G := by
      have hpos0 : (0 : ℝ) ≤ (p + 1) * (p + 1 + 1) := by positivity
      rcases le_total m n with hmn | hmn
      · have h2 := crossing_number_bipartite G hG p (p + 1) (Or.inl hpm)
        have h4 : (p : ℝ) * (p + 1) * (e - (p + 1 + 1) * m - (p + 1) * n + (p + 1) * (p + 1 + 1)) ≤
            ordinaryCrossingNumber G := by rw [hm, hn, he]; exact_mod_cast h2
        refine le_trans ?_ h4
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hN]; linarith
      · have h2 := crossing_number_bipartite G hG (p + 1) p (Or.inr hpn)
        have h4 : ((p : ℝ) + 1) * p * (e - (p + 1) * m - (p + 1 + 1) * n + (p + 1 + 1) * (p + 1)) ≤
            ordinaryCrossingNumber G := by rw [hm, hn, he]; exact_mod_cast h2
        refine le_trans ?_ h4
        rw [mul_comm ((p : ℝ) + 1) p]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hN]; linarith
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = p + 1 / 2 - 2 * y / 3 := ⟨_, rfl⟩
    have hpδ : (p : ℝ) = 2 * y / 3 + δ - 1 / 2 := by rw [hδ]; ring
    have hd1 : -(1 / 6) ≤ δ := by linarith
    have hd2 : δ ≤ 1 / 6 := by linarith
    have h5 : (p : ℝ) * (p + 1) * (y - p - 1 / 2) = (y - 1) * (2 * y + 1) ^ 2 / 27 +
        (1 / 6 + δ) * ((1 / 6 - δ) * y + (2 / 9 + δ / 6 - δ ^ 2)) := by rw [hpδ]; ring
    have h6 : 0 ≤ (1 / 6 + δ) * ((1 / 6 - δ) * y + (2 / 9 + δ / 6 - δ ^ 2)) := by
      apply mul_nonneg (by linarith)
      have h7 : 0 ≤ (1 / 6 - δ) * y := mul_nonneg (by linarith) (by linarith)
      have h8 : δ ^ 2 ≤ (1 / 6) ^ 2 := sq_le_sq' hd1 hd2
      linarith
    refine le_trans ?_ key
    calc (y - 1) * (2 * y + 1) ^ 2 / 27 * N ≤ (p : ℝ) * (p + 1) * (y - p - 1 / 2) * N :=
          mul_le_mul_of_nonneg_right (by linarith) hN0
      _ = (p : ℝ) * (p + 1) * (e - (p + 1) * N - N / 2) := by rw [hey]; ring

/-- The crossing lemma for bipartite graphs with a constant that depends only on a lower bound `c` for `e / N`.
For `c → ∞` the constant tends to `4 / 27`. -/
theorem crossing_lemma_bipartite_constant (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft)
    {N e c : ℝ} (hN : N = Fintype.card A + Fintype.card B) (he : e = Fintype.card E) (hc : 2 ≤ c) (h : c * N ≤ e) :
    (c - 2) * (2 * c - 1) ^ 2 / (27 * c ^ 3) * e ^ 3 / N ^ 2 ≤ ordinaryCrossingNumber G := by
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  refine le_trans ?_ (crossing_lemma_bipartite G hG hN he)
  obtain ⟨x, hx⟩ : ∃ x, x = e / N := ⟨_, rfl⟩
  have hex : e = x * N := by rw [hx]; field_simp
  have hcx : c ≤ x := by rw [hex] at h; exact le_of_mul_le_mul_right h hpos
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : (c - 2) * (2 * c - 1) ^ 2 / (27 * c ^ 3) * e ^ 3 / N ^ 2 =
      (1 - 2 / c) * (2 - 1 / c) ^ 2 / 27 * x ^ 3 * N := by rw [hex]; field_simp
  have h2 : (e - 2 * N) * (2 * e - N) ^ 2 / (27 * N ^ 2) =
      (1 - 2 / x) * (2 - 1 / x) ^ 2 / 27 * x ^ 3 * N := by rw [hex]; field_simp
  rw [h1, h2]
  have h3 : 2 / x ≤ 2 / c := div_le_div_of_nonneg_left (by norm_num) hc0 hcx
  have h4 : 1 / x ≤ 1 / c := div_le_div_of_nonneg_left (by norm_num) hc0 hcx
  have h5 : 2 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
  have h6 : 1 / c ≤ 1 := by rw [div_le_one hc0]; linarith
  have h7 : (1 - 2 / c) * (2 - 1 / c) ^ 2 ≤ (1 - 2 / x) * (2 - 1 / x) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by linarith)
  gcongr

/-- An integer close to a nonnegative real number. -/
theorem exists_near (t : ℝ) (ht : 0 ≤ t) : ∃ p : ℕ, (p : ℝ) ≤ t + 1 / 2 ∧ t - 1 / 2 ≤ p := by
  refine ⟨⌊t + 1 / 2⌋₊, Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one (t + 1 / 2)
  linarith

/-- The crossing lemma for bipartite graphs with `m` vertices in one class and `n` in the other. -/
theorem crossing_lemma_bipartite_classes (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft)
    {m n e : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (he : e = Fintype.card E) (h : m + n ≤ e) :
    (e - m - n) ^ 3 / (27 * m * n) - (m ^ 2 + m * n + n ^ 2) / (12 * m * n) * (e - m - n) - (m + n) / 8 ≤
      ordinaryCrossingNumber G := by
  obtain ⟨x, hx⟩ : ∃ x, x = (Fintype.card E : ℝ) - m - n := ⟨_, rfl⟩
  rw [he, ← hx]
  replace h : 0 ≤ x := by rw [hx, ← he]; linarith
  have hcr : (0 : ℝ) ≤ ordinaryCrossingNumber G := Nat.cast_nonneg _
  have hE : (Fintype.card E : ℝ) ≤ m * n := by rw [hm, hn]; exact_mod_cast card_edges_bipartite G hG
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  rcases hm0.eq_or_lt with h0 | hmp
  · have hn1 : n = 0 := by rw [← h0] at hE hx; linarith [show (0 : ℝ) ≤ Fintype.card E by positivity]
    rw [← h0, hn1]; simp
  rcases hn0.eq_or_lt with h0 | hnp
  · rw [← h0] at hE hx; linarith [show (0 : ℝ) ≤ Fintype.card E by positivity]
  have hm1 : 1 ≤ m := by rw [hm] at hmp ⊢; exact_mod_cast hmp
  obtain ⟨p, hp1, hp2⟩ := exists_near (x / (3 * n)) (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_near (x / (3 * m)) (by positivity)
  have hpn : (p : ℝ) * n ≤ x / 3 + n / 2 := by
    calc (p : ℝ) * n ≤ (x / (3 * n) + 1 / 2) * n := mul_le_mul_of_nonneg_right hp1 hn0
      _ = _ := by field_simp
  have hpn' : x / 3 - n / 2 ≤ (p : ℝ) * n := by
    calc x / 3 - n / 2 = (x / (3 * n) - 1 / 2) * n := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hp2 hn0
  have hqm : (q : ℝ) * m ≤ x / 3 + m / 2 := by
    calc (q : ℝ) * m ≤ (x / (3 * m) + 1 / 2) * m := mul_le_mul_of_nonneg_right hq1 hm0
      _ = _ := by field_simp
  have hqm' : x / 3 - m / 2 ≤ (q : ℝ) * m := by
    calc x / 3 - m / 2 = (x / (3 * m) - 1 / 2) * m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hm0
  have hpm : p < Fintype.card A := by
    have h1 : (p : ℝ) * n < m * n := by nlinarith
    have h2 := lt_of_mul_lt_mul_right h1 hn0
    rw [hm] at h2; exact_mod_cast h2
  have key := crossing_number_bipartite G hG p q (Or.inl hpm)
  have key' : (p : ℝ) * q * (Fintype.card E - (q + 1) * m - (p + 1) * n + (p + 1) * (q + 1)) ≤
      ordinaryCrossingNumber G := by rw [hm, hn]; exact_mod_cast key
  have h1 : (p : ℝ) * q * (x - q * m - p * n) ≤ ordinaryCrossingNumber G := by
    refine le_trans ?_ key'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (0 : ℝ) ≤ (p + 1) * (q + 1) := by positivity
    rw [hx]; linarith
  refine le_trans ?_ h1
  -- with `p n = x / 3 + a` and `q m = x / 3 + b`
  set a : ℝ := p * n - x / 3 with ha
  set b : ℝ := q * m - x / 3 with hb
  have ha1 : |a| ≤ n / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb1 : |b| ≤ m / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (p : ℝ) * q * (x - q * m - p * n) * (m * n) =
      x ^ 3 / 27 - x / 3 * (a ^ 2 + a * b + b ^ 2) - a * b * (a + b) := by
    rw [ha, hb]; ring
  have h3 : a ^ 2 + a * b + b ^ 2 ≤ (m ^ 2 + m * n + n ^ 2) / 4 := by
    have h4 : a ^ 2 ≤ (n / 2) ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    have h5 : b ^ 2 ≤ (m / 2) ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have h6 : a * b ≤ n / 2 * (m / 2) := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (by positivity))
    nlinarith
  have h4 : a * b * (a + b) ≤ m * n * (m + n) / 8 := by
    have h5 : |a * b| ≤ n / 2 * (m / 2) := by
      rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (by positivity)
    have h6 : |a + b| ≤ n / 2 + m / 2 := (abs_add_le a b).trans (add_le_add ha1 hb1)
    calc a * b * (a + b) ≤ |a * b * (a + b)| := le_abs_self _
      _ = |a * b| * |a + b| := abs_mul _ _
      _ ≤ n / 2 * (m / 2) * (n / 2 + m / 2) := mul_le_mul h5 h6 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmn : 0 < m * n := mul_pos hmp hnp
  refine le_of_mul_le_mul_right ?_ hmn
  rw [h2]
  have h5 : (x ^ 3 / (27 * m * n) - (m ^ 2 + m * n + n ^ 2) / (12 * m * n) * x - (m + n) / 8) * (m * n) =
      x ^ 3 / 27 - x / 3 * ((m ^ 2 + m * n + n ^ 2) / 4) - m * n * (m + n) / 8 := by
    field_simp
    ring
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ x / 3)
  linarith

/-- If every edge of a bipartite graph with `N` vertices has at most `k` crossings, there are at most
`(3 + √(27 / 2 k + 1)) / 2 N` edges. -/
theorem k_planar_bipartite_edges {G : Graph (A ⊕ B) E} (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft)
    (D : AdmissibleDrawing G) (k : ℕ)
    (hD : ∀ e, (crossingPoints D.toContinuousDrawing ∩ edgeInterior D.toContinuousDrawing e).ncard ≤ k) :
    (Fintype.card E : ℝ) ≤ (3 + √(27 / 2 * k + 1)) / 2 * (Fintype.card A + Fintype.card B) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card A + Fintype.card B := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Fintype.card E := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(27 / 2 * k + 1) := ⟨_, rfl⟩
  rw [← hN, ← he, ← hs]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs2 : s ^ 2 = 27 / 2 * k + 1 := by rw [hs, Real.sq_sqrt (by positivity)]
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr (by linarith)
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rcases hN0.eq_or_lt with h0 | hpos
  · have h1 : (Fintype.card A : ℝ) = 0 := by
      have : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
      linarith
    have h3 : (Fintype.card E : ℝ) ≤ Fintype.card A * Fintype.card B := by exact_mod_cast card_edges_bipartite G hG
    rw [h1, zero_mul, ← he] at h3
    rw [← h0]; linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x, x = e / N := ⟨_, rfl⟩
  have hex : e = x * N := by rw [hx]; field_simp
  have hxs : (3 + s) / 2 < x := by rw [hex] at hcon; exact lt_of_mul_lt_mul_right hcon hN0
  have hx0 : 0 < x := by linarith
  have h3 := crossing_lemma_bipartite G hG hN he
  have h4 : (ordinaryCrossingNumber G : ℝ) ≤ k * e / 2 := by
    have h5 := two_mul_crossingCount_le D k hD
    have h6 : ordinaryCrossingNumber G ≤ crossingCount D := Nat.sInf_le ⟨D, rfl⟩
    have h7 : (2 : ℝ) * crossingCount D ≤ k * e := by rw [he]; exact_mod_cast h5
    have h8 : (ordinaryCrossingNumber G : ℝ) ≤ crossingCount D := by exact_mod_cast h6
    linarith
  have h5 : (e - 2 * N) * (2 * e - N) ^ 2 / (27 * N ^ 2) = (x - 2) * (2 * x - 1) ^ 2 / 27 * N := by
    rw [hex]; field_simp
  have h6 : (x - 2) * (2 * x - 1) ^ 2 / 27 * N ≤ k * x / 2 * N := by
    rw [← h5]
    refine h3.trans (h4.trans (le_of_eq ?_))
    rw [hex]; ring
  have h7 : (x - 2) * (2 * x - 1) ^ 2 / 27 ≤ k * x / 2 := le_of_mul_le_mul_right h6 hpos
  -- `(2 x - 1)² ≥ 4 x (x - 1)`
  have h8 : (x - 2) * (4 * x * (x - 1)) ≤ (x - 2) * (2 * x - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h9 : (x - 2) * (x - 1) * x ≤ 27 / 8 * k * x := by linarith
  have h10 : (x - 2) * (x - 1) ≤ 27 / 8 * k := le_of_mul_le_mul_right h9 hx0
  have h11 : s ^ 2 < (2 * x - 3) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  nlinarith

end CrossingLemma
