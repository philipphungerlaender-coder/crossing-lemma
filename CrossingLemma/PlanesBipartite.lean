import CrossingLemma.Planes
import CrossingLemma.BipartiteConstants

/-! The crossing lemma for bipartite graphs on several planes. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

/-- The crossing lemma for `k` planes and bipartite graphs with `N` vertices: if the edges are divided among `k` planes,
there are at least `(e - 2 k N) (2 e - k N)² / (27 k² N²)` crossings. -/
theorem planar_crossing_lemma_bipartite (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft)
    (k : ℕ) (hk : 0 < k) {N e : ℝ} (hN : N = Fintype.card A + Fintype.card B) (he : e = Fintype.card E) :
    (e - 2 * k * N) * (2 * e - k * N) ^ 2 / (27 * k ^ 2 * N ^ 2) ≤ planarCrossingNumber G k := by
  have hcr : (0 : ℝ) ≤ planarCrossingNumber G k := Nat.cast_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card A := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card B := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rw [← hm, ← hn] at hN
  have hN0 : 0 ≤ N := by linarith
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  have hkN : (0 : ℝ) < k * N := by positivity
  -- for at most `2 k N` edges the left-hand side is not positive
  rcases le_or_gt e (2 * k * N) with h | h
  · refine le_trans ?_ hcr
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨y, hy⟩ : ∃ y, y = e / (k * N) - 1 := ⟨_, rfl⟩
  have hey : e = (y + 1) * (k * N) := by rw [hy]; field_simp; ring
  have hy1 : 1 < y := by
    have h1 : 2 * (k * N) < (y + 1) * (k * N) := by rw [← hey]; linarith
    have := lt_of_mul_lt_mul_right h1 hkN.le
    linarith
  have h3 : (e - 2 * k * N) * (2 * e - k * N) ^ 2 / (27 * k ^ 2 * N ^ 2) =
      (y - 1) * (2 * y + 1) ^ 2 / 27 * (k * N) := by
    rw [hey]; field_simp; ring
  rw [h3]
  have hE : e ≤ m * n := by rw [he, hm, hn]; exact_mod_cast card_edges_bipartite G hG
  have hE' : (y + 1) * N ≤ m * n := by
    refine le_trans ?_ hE
    rw [hey]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have hP : 0 < m * n := lt_of_lt_of_le (by positivity) hE'
  have hmp : 0 < m := pos_of_mul_pos_left hP hn0
  have hnp : 0 < n := pos_of_mul_pos_right hP hm0
  -- the degrees are at most `m` and `n`
  have hym : y + 1 < m := by
    have h4 : (y + 1) * n < m * n := by rw [hN] at hE'; nlinarith
    exact lt_of_mul_lt_mul_right h4 hn0
  have hyn : y + 1 < n := by
    have h4 : (y + 1) * m < n * m := by rw [hN] at hE'; nlinarith
    exact lt_of_mul_lt_mul_right h4 hm0
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = ⌊2 * y / 3 + 1 / 3⌋₊ := ⟨_, rfl⟩
  have hp1 : (p : ℝ) ≤ 2 * y / 3 + 1 / 3 := by rw [hp]; exact Nat.floor_le (by linarith)
  have hp2 : 2 * y / 3 - 2 / 3 < p := by
    have := Nat.lt_floor_add_one (2 * y / 3 + 1 / 3); rw [← hp] at this; linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hpm : p < Fintype.card A := by
    have : (p : ℝ) < Fintype.card A := by rw [← hm]; linarith
    exact_mod_cast this
  have hpn : p < Fintype.card B := by
    have : (p : ℝ) < Fintype.card B := by rw [← hn]; linarith
    exact_mod_cast this
  rcases le_or_gt (2 * y / 3 - 1 / 3) p with hd | hd
  · -- `p = 2 y / 3 + δ` with `|δ| ≤ 1 / 3`, and `q = p`
    have h4 := planar_crossing_number_bipartite G hG k p p hk (Or.inl hpm)
    have key : (p : ℝ) * p * (e - k * ((p + 1) * m) - k * ((p + 1) * n) + k * ((p + 1) * (p + 1))) ≤
        planarCrossingNumber G k := by
      rw [hm, hn, he]; exact_mod_cast h4
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = p - 2 * y / 3 := ⟨_, rfl⟩
    have hpδ : (p : ℝ) = 2 * y / 3 + δ := by rw [hδ]; ring
    have h5 : (p : ℝ) * p * (y - p) = (y - 1) * (2 * y + 1) ^ 2 / 27 +
        (1 / 3 - δ) * ((1 / 3 + δ) * y + ((δ + 1 / 6) ^ 2 + 1 / 12)) := by rw [hpδ]; ring
    have h6 : 0 ≤ (1 / 3 - δ) * ((1 / 3 + δ) * y + ((δ + 1 / 6) ^ 2 + 1 / 12)) := by
      apply mul_nonneg (by linarith)
      have : 0 ≤ (1 / 3 + δ) * y := mul_nonneg (by linarith) (by linarith)
      positivity
    calc (y - 1) * (2 * y + 1) ^ 2 / 27 * (k * N) ≤ (p : ℝ) * p * (y - p) * (k * N) :=
          mul_le_mul_of_nonneg_right (by linarith) hkN.le
      _ = (p : ℝ) * p * (e - k * ((p + 1) * m) - k * ((p + 1) * n)) := by rw [hey, hN]; ring
      _ ≤ (p : ℝ) * p * (e - k * ((p + 1) * m) - k * ((p + 1) * n) + k * ((p + 1) * (p + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (0 : ℝ) ≤ k * ((p + 1) * (p + 1)) := by positivity
          linarith
      _ ≤ _ := key
  · -- `p + 1 / 2 = 2 y / 3 + δ` with `|δ| ≤ 1 / 6`, and the free factor `p + 1` belongs to the larger class
    have key : (p : ℝ) * (p + 1) * (e - k * ((p + 1) * N + N / 2)) ≤ planarCrossingNumber G k := by
      have hpos0 : (0 : ℝ) ≤ k * ((p + 1) * (p + 1 + 1)) := by positivity
      rcases le_total m n with hmn | hmn
      · have h2 := planar_crossing_number_bipartite G hG k p (p + 1) hk (Or.inl hpm)
        have h4 : (p : ℝ) * (p + 1) * (e - k * ((p + 1 + 1) * m) - k * ((p + 1) * n) + k * ((p + 1) * (p + 1 + 1))) ≤
            planarCrossingNumber G k := by rw [hm, hn, he]; exact_mod_cast h2
        refine le_trans ?_ h4
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h7 : (k : ℝ) * ((p + 1 + 1) * m + (p + 1) * n) ≤ k * ((p + 1) * N + N / 2) :=
          mul_le_mul_of_nonneg_left (by rw [hN]; linarith) hk0
        linarith
      · have h2 := planar_crossing_number_bipartite G hG k (p + 1) p hk (Or.inr hpn)
        have h4 : ((p : ℝ) + 1) * p * (e - k * ((p + 1) * m) - k * ((p + 1 + 1) * n) + k * ((p + 1 + 1) * (p + 1))) ≤
            planarCrossingNumber G k := by rw [hm, hn, he]; exact_mod_cast h2
        refine le_trans ?_ h4
        rw [mul_comm ((p : ℝ) + 1) p]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h7 : (k : ℝ) * ((p + 1) * m + (p + 1 + 1) * n) ≤ k * ((p + 1) * N + N / 2) :=
          mul_le_mul_of_nonneg_left (by rw [hN]; linarith) hk0
        linarith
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
    calc (y - 1) * (2 * y + 1) ^ 2 / 27 * (k * N) ≤ (p : ℝ) * (p + 1) * (y - p - 1 / 2) * (k * N) :=
          mul_le_mul_of_nonneg_right (by linarith) hkN.le
      _ = (p : ℝ) * (p + 1) * (e - k * ((p + 1) * N + N / 2)) := by rw [hey]; ring

end CrossingLemma
