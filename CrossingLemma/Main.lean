import CrossingLemma.Average

/-! The crossing lemma for bipartite graphs and for all graphs. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

variable {V E : Type} [Fintype V] [Fintype E]

/-- Bipartite graphs with classes `A` and `Aᶜ`. -/
theorem bipartite_crossing_number (G : Graph V E) (A : Finset V)
    (hA : ∀ e, ¬(G.src e ∈ A ↔ G.dst e ∈ A)) (p q : ℕ) (h : p < A.card ∨ q < Aᶜ.card) :
    (p * q * ((Fintype.card E : ℤ) - (q + 1) * A.card - (p + 1) * Aᶜ.card + (p + 1) * (q + 1))) ≤
      ordinaryCrossingNumber G := by
  obtain ⟨N, hN⟩ := normalized_minimum_exists G
  have hcut : cutEdges G A = univ := by
    ext e; simp only [mem_cutEdges, mem_univ, iff_true]; exact hA e
  have h1 := cut_crossings N A p q h
  rw [hcut, card_univ] at h1
  have h2 := sum_pairCrossings_card N.toAdmissibleDrawing
  have h3 : (∑ e : E, ∑ f : E, ((pairCrossings N.toAdmissibleDrawing e f).card : ℤ)) =
      2 * (ordinaryCrossingNumber G : ℤ) := by
    rw [← hN]; exact_mod_cast h2
  rw [h3] at h1
  linarith

/-- All graphs. -/
theorem crossing_number_all (G : Graph V E) (p q : ℕ) (h : p + q < Fintype.card V) :
    2 * (p * q) * ((Fintype.card E : ℤ) - (p + q + 2) * Fintype.card V + 2 * ((p + 1) * (q + 1))) ≤
      (ordinaryCrossingNumber G : ℤ) := by
  obtain ⟨N, hN⟩ := normalized_minimum_exists G
  have h1 : ∀ S : Finset V, 2 * (p * q * (((cutEdges G S).card : ℤ) - (q + 1) * S.card -
      (p + 1) * ((Fintype.card V : ℤ) - S.card) + (p + 1) * (q + 1))) ≤
      ∑ e ∈ cutEdges G S, ∑ f ∈ cutEdges G S, ((pairCrossings N.toAdmissibleDrawing e f).card : ℤ) := by
    intro S
    have hS : S.card + Sᶜ.card = Fintype.card V := card_add_card_compl S
    have h2 := cut_crossings N S p q (by omega)
    have h3 : (Sᶜ.card : ℤ) = (Fintype.card V : ℤ) - S.card := by omega
    rwa [h3] at h2
  have h2 := sum_le_sum (s := univ) (fun S _ => h1 S)
  have h3 : (4 : ℤ) * ∑ S : Finset V, ∑ e ∈ cutEdges G S, ∑ f ∈ cutEdges G S,
      ((pairCrossings N.toAdmissibleDrawing e f).card : ℤ) =
      2 ^ Fintype.card V * (2 * (ordinaryCrossingNumber G : ℤ)) := by
    rw [← hN]; exact_mod_cast sum_crossings N
  have h4 : (2 : ℤ) * ∑ S : Finset V, ((cutEdges G S).card : ℤ) = Fintype.card E * 2 ^ Fintype.card V := by
    exact_mod_cast sum_card_cut (G := G)
  have h5 : (2 : ℤ) * ∑ S : Finset V, (S.card : ℤ) = Fintype.card V * 2 ^ Fintype.card V := by
    exact_mod_cast sum_card_side (V := V)
  have h6 : ∑ S : Finset V, 2 * (p * q * (((cutEdges G S).card : ℤ) - (q + 1) * S.card -
      (p + 1) * ((Fintype.card V : ℤ) - S.card) + (p + 1) * (q + 1))) =
      2 * (p * q) * (∑ S : Finset V, ((cutEdges G S).card : ℤ) + ((p : ℤ) - q) * ∑ S : Finset V, (S.card : ℤ) +
        2 ^ Fintype.card V * ((p + 1) * (q + 1) - (p + 1) * Fintype.card V)) := by
    have h7 : (∑ _S : Finset V, (1 : ℤ)) = 2 ^ Fintype.card V := by
      rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [← h7, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro S _
    ring
  rw [h6] at h2
  have hP : (0 : ℤ) < 2 ^ Fintype.card V := by positivity
  have h8 : (2 : ℤ) ^ Fintype.card V * (2 * (2 * (p * q) * ((Fintype.card E : ℤ) -
      (p + q + 2) * Fintype.card V + 2 * ((p + 1) * (q + 1))))) ≤
      2 ^ Fintype.card V * (2 * (ordinaryCrossingNumber G : ℤ)) := by
    rw [← h3]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℤ) ≤ 4))
    linear_combination (-(4 * (p : ℤ) * q)) * h4 - (4 * (p : ℤ) * q * (p - q)) * h5
  have h9 := le_of_mul_le_mul_left h8 hP
  linarith

/-- A simple graph has at most `n (n - 1) / 2` edges. -/
theorem card_edges_le (G : Graph V E) : Fintype.card E ≤ (Fintype.card V).choose 2 := by
  rw [← Sym2.card_subtype_not_diag]
  apply Fintype.card_le_of_injective
    (fun e => (⟨s(G.src e, G.dst e), by rw [Sym2.mk_isDiag_iff]; exact G.loopless e⟩ :
      {a : Sym2 V // ¬a.IsDiag}))
  intro e f h
  apply G.simple
  have h1 := congrArg Subtype.val h
  exact Sym2.eq_iff.mp h1

/-- The crossing lemma with constant `2 / 27`. -/
theorem crossing_lemma (G : Graph V E) (h : 2 * Fintype.card V ≤ Fintype.card E) :
    2 / 27 * ((Fintype.card E : ℝ) - 2 * Fintype.card V) ^ 3 / (Fintype.card V : ℝ) ^ 2 -
      (Fintype.card E : ℝ) / 2 ≤ ordinaryCrossingNumber G := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set e : ℝ := (Fintype.card E : ℝ) with he
  have hcr : (0 : ℝ) ≤ ordinaryCrossingNumber G := Nat.cast_nonneg _
  have hE := card_edges_le G
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hn0 : n = 0 := by rw [hn, h0]; norm_num
    have he0 : 0 ≤ e := Nat.cast_nonneg _
    rw [hn0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_sub]
    linarith
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hpos
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : 2 * n ≤ e := by rw [hn, he]; exact_mod_cast h
  have hE' : 2 * e ≤ n * (n - 1) := by
    have h3 : 2 * Fintype.card E ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right] at hE
      omega
    have h4 : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub hpos, hn]; norm_num
    rw [← h4, hn, he]; exact_mod_cast h3
  -- the parameter
  set t : ℝ := (e / n - 2) / 3 with ht
  have hy : e = n * (3 * t + 2) := by
    rw [ht]; field_simp; ring
  have ht0 : 0 ≤ t := by
    have : 0 ≤ n * (3 * t) := by linarith
    nlinarith
  set p : ℕ := ⌊t + 1 / 2⌋₊ with hp
  have hp1 : (p : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
  have hp2 : t + 1 / 2 < p + 1 := Nat.lt_floor_add_one _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have ht1 : 6 * t + 4 ≤ n - 1 := by
    have : n * (6 * t + 4) ≤ n * (n - 1) := by linarith
    exact le_of_mul_le_mul_left this hn0
  have hpn : p + p < Fintype.card V := by
    have : (p : ℝ) + p < n := by linarith
    rw [hn] at this; exact_mod_cast this
  have key := crossing_number_all G p p hpn
  have key' : 2 * ((p : ℝ) * p) * (e - (p + p + 2) * n + 2 * ((p + 1) * (p + 1))) ≤
      (ordinaryCrossingNumber G : ℝ) := by rw [hn, he]; exact_mod_cast key
  have h3 : 2 / 27 * (e - 2 * n) ^ 3 / n ^ 2 = n * (2 * t ^ 3) := by
    rw [hy]; field_simp; ring
  rw [h3]
  set δ : ℝ := p - t with hδ
  have hpδ : (p : ℝ) = t + δ := by rw [hδ]; ring
  have hδ1 : δ ≤ 1 / 2 := by linarith
  have hδ2 : -(1 / 2) ≤ δ := by linarith
  have hδs : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have h4 : 2 * t ^ 3 - (3 * t + 2) / 2 ≤ 2 * (t + δ) ^ 2 * (t - 2 * δ) := by
    have h5 : t * δ ^ 2 ≤ t * (1 / 4) := mul_le_mul_of_nonneg_left hδs ht0
    have h6 : δ ^ 3 ≤ 1 / 8 := by nlinarith
    nlinarith
  have h5 : n * (2 * t ^ 3 - (3 * t + 2) / 2) ≤ n * (2 * (t + δ) ^ 2 * (t - 2 * δ)) :=
    mul_le_mul_of_nonneg_left h4 hn0.le
  have h6 : n * (2 * (t + δ) ^ 2 * (t - 2 * δ)) ≤
      2 * ((p : ℝ) * p) * (e - (p + p + 2) * n + 2 * ((p + 1) * (p + 1))) := by
    have h7 : 0 ≤ 2 * ((p : ℝ) * p) * (2 * ((p + 1) * (p + 1))) := by positivity
    have h8 : n * (2 * (t + δ) ^ 2 * (t - 2 * δ)) = 2 * ((p : ℝ) * p) * (e - (p + p + 2) * n) := by
      rw [hy, hpδ]; ring
    rw [h8]
    linarith
  calc n * (2 * t ^ 3) - e / 2 = n * (2 * t ^ 3 - (3 * t + 2) / 2) := by rw [hy]; ring
    _ ≤ _ := h5.trans (h6.trans key')

end CrossingLemma
