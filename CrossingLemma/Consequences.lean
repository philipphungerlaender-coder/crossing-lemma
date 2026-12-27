import CrossingLemma.Main

/-! The bipartite inequality for graphs on a disjoint union, and a bound for `k`-planar graphs. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

/-- The crossing inequality for a bipartite graph with classes `A` and `B`. -/
theorem crossing_number_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B) :
    p * q * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B + (p + 1) * (q + 1)) ≤
      ordinaryCrossingNumber G := by
  have hc : ∀ S : Finset (A ⊕ B), S.card = Fintype.card A →
      (@compl _ (@booleanAlgebra _ _ fun a b => Classical.propDecidable (a = b)).toCompl S).card = Fintype.card B := by
    intro S h1
    have := @card_add_card_compl (A ⊕ B) (fun a b => Classical.propDecidable (a = b)) _ S
    rw [Fintype.card_sum, h1] at this
    omega
  let S : Finset (A ⊕ B) := univ.map Function.Embedding.inl
  have hS : ∀ v : A ⊕ B, v ∈ S ↔ v.isLeft = true := by
    intro v; cases v <;> simp [S]
  have h1 : S.card = Fintype.card A := by rw [card_map, card_univ]
  have h2 := hc S h1
  have h3 := bipartite_crossing_number G S (by
    intro e he
    rw [hS, hS] at he
    exact hG e (Bool.eq_iff_iff.mpr he)) p q (h.imp (fun h => h1 ▸ h) (fun h => h2.symm ▸ h))
  rw [h1] at h3
  rwa [h2] at h3

/-- A bipartite graph has at most `m n` edges. -/
theorem card_edges_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) : Fintype.card E ≤ Fintype.card A * Fintype.card B := by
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

/-- An integer close to a nonnegative real number. -/
theorem exists_near (t : ℝ) (ht : 0 ≤ t) : ∃ p : ℕ, (p : ℝ) ≤ t + 1 / 2 ∧ t - 1 / 2 ≤ p := by
  refine ⟨⌊t + 1 / 2⌋₊, Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one (t + 1 / 2)
  linarith

/-- The crossing lemma for bipartite graphs. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {m n e : ℝ} (hm : m = Fintype.card A)
    (hn : n = Fintype.card B) (he : e = Fintype.card E) (h : m + n ≤ e) :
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

variable {V E : Type} [Fintype V] [Fintype E]

omit [Fintype V] in
/-- Every crossing point lies on two edges. -/
theorem two_mul_crossingCount_le {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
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

/-- If every edge has at most `k` crossings, there are at most `(3 √3 / 2 √(k + 1) + 3) n` edges. -/
theorem k_planar_edges {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
    (hD : ∀ e, (crossingPoints D.toContinuousDrawing ∩ edgeInterior D.toContinuousDrawing e).ncard ≤ k) :
    (Fintype.card E : ℝ) ≤ (3 * √3 / 2 * √(k + 1) + 3) * Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set e : ℝ := (Fintype.card E : ℝ) with he
  set s : ℝ := 3 * √3 / 2 * √(k + 1) with hs
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs2 : s ^ 2 = 27 * (k + 1) / 4 := by
    rw [hs, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hs0 : 0 < s := by rw [hs]; positivity
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  by_contra hcon
  push Not at hcon
  have h2 : 2 * Fintype.card V ≤ Fintype.card E := by
    have : 2 * n ≤ e := by nlinarith
    rw [hn, he] at this; exact_mod_cast this
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · exfalso
      have h3 := card_edges_le G
      rw [h0] at h3
      have h4 : e = 0 := by rw [he]; exact_mod_cast Nat.le_zero.mp h3
      rw [h4, hn, h0] at hcon
      simp at hcon
    · rw [hn]; exact_mod_cast h0
  have h3 := crossing_lemma G h2
  have h4 : (ordinaryCrossingNumber G : ℝ) ≤ k * e / 2 := by
    have h5 := two_mul_crossingCount_le D k hD
    have h6 := ordinaryCrossingNumber_le_count D
    have h7 : (2 : ℝ) * crossingCount D ≤ k * e := by rw [he]; exact_mod_cast h5
    have h8 : (ordinaryCrossingNumber G : ℝ) ≤ crossingCount D := by exact_mod_cast h6
    linarith
  -- with `e = (u + 2) n` this says `4 u ^ 3 ≤ 27 (k + 1) (u + 2)`
  set u : ℝ := e / n - 2 with hu
  have heu : e = (u + 2) * n := by rw [hu]; field_simp; ring
  have hus : s + 1 < u := by
    have : (s + 3) * n < (u + 2) * n := by rw [← heu]; exact hcon
    have := lt_of_mul_lt_mul_right this hn0
    linarith
  have h5 : 2 / 27 * (e - 2 * n) ^ 3 / n ^ 2 = 2 / 27 * u ^ 3 * n := by
    rw [heu]; field_simp; ring
  rw [← hn, ← he, h5] at h3
  have h6 : 2 / 27 * u ^ 3 * n ≤ (k + 1) * ((u + 2) / 2) * n := by
    rw [heu] at h3 h4; linarith
  have h7 : 2 / 27 * u ^ 3 ≤ (k + 1) * ((u + 2) / 2) := le_of_mul_le_mul_right h6 hpos
  have h8 : u ^ 3 ≤ s ^ 2 * (u + 2) := by rw [hs2]; linarith
  have h9 : s ^ 2 * (u + 2) < u ^ 3 := by nlinarith [mul_pos hs0 hs0, sq_nonneg (u - s - 1)]
  linarith

end CrossingLemma
