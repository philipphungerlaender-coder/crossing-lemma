import OAI.Combinatorics.Crossing.SubspaceIntersection

/-! The subspace inequality with a free integer parameter. The proof is the one of OpenAI's subspace
intersection bound (`OAI.Zarankiewicz.subspace_intersection_bound`), only the last step is different. -/

noncomputable section
open OAI.Zarankiewicz Module Submodule
open scoped BigOperators

namespace CrossingLemma

theorem triangular_sum (ell : ℕ → ℕ) (m : ℕ) :
    (∑ h ∈ Finset.range m, ∑ e ∈ Finset.range (h + 1), ell e) = ∑ e ∈ Finset.range m, (m - e) * ell e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, one_mul]
    have hc : ∀ e ∈ Finset.range m, (m + 1 - e) * ell e = (m - e) * ell e + ell e := by
      intro e he
      have ht : m + 1 - e = (m - e) + 1 := by have := Finset.mem_range.mp he; omega
      rw [ht]; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
    omega

theorem parabola (m p e : ℕ) (he : e ≤ m) :
    ((e * (m - e) : ℕ) : ℤ) ≤ ((m : ℤ) - 2 * p - 1) * ((m - e : ℕ) : ℤ) + p * (p + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = e + r := ⟨m - e, by omega⟩
  rw [Nat.add_sub_cancel_left]
  push_cast
  have h : 0 ≤ ((r : ℤ) - p) * ((r : ℤ) - (p + 1)) := by
    rcases le_or_gt r p with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem subspace_inequality_fin (m : ℕ) (U V : Fin m → Submodule ℝ W) (hUV : ∀ i, Disjoint (U i) (V i))
    (p : ℕ) : (∑ i, ∑ j, (finrank ℝ ↥(U i ⊓ V j) : ℤ)) ≤
      ((m : ℤ) - 2 * p - 1) * ∑ i, (finrank ℝ (U i) : ℤ) + p * (p + 1) * (finrank ℝ W : ℤ) := by
  let node : Fin m → ℝ := fun i => (i.val : ℝ)
  have hn : Function.Injective node := by
    intro i j hij
    apply Fin.ext
    dsimp only [node] at hij
    exact_mod_cast hij
  have ht : ∀ i, node i ≠ (-1 : ℝ) := by
    intro i
    have hnonneg : (0 : ℝ) ≤ node i := Nat.cast_nonneg i.val
    linarith
  let ell := columnIncrement U node ⊤ (-1)
  have hsum : (∑ i, ∑ j, finrank ℝ ↥(U i ⊓ V j)) =
      ∑ h ∈ Finset.range m, ∑ j, rankIncrement U node (V j) h := by
    rw [Finset.sum_comm]
    calc
      (∑ j, ∑ i, finrank ℝ ↥(U i ⊓ V j)) =
          ∑ j, ∑ h ∈ Finset.range m, rankIncrement U node (V j) h := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa only [Fintype.card_fin] using (interpolation_identity U node (V j) hn).symm
      _ = _ := Finset.sum_comm
  have hell : (∑ e ∈ Finset.range m, ell e) ≤ finrank ℝ W := by
    change (∑ e ∈ Finset.range m, columnIncrement U node ⊤ (-1) e) ≤ _
    rw [sum_columnIncrement]
    have he := Submodule.finrank_le (evaluationFiltration U node ⊤ (-1) m)
    simpa using he
  have hdim : (∑ i, finrank ℝ (U i)) = ∑ e ∈ Finset.range m, (m - e) * ell e := by
    have h1 := interpolation_identity U node ⊤ hn
    have h2 : ∀ i, finrank ℝ ↥(U i ⊓ ⊤) = finrank ℝ (U i) := fun i => by rw [inf_top_eq]
    rw [Fintype.card_fin, Finset.sum_congr rfl (fun i _ => h2 i)] at h1
    rw [← h1, ← triangular_sum]
    apply Finset.sum_congr rfl
    intro h _
    change _ = ∑ e ∈ Finset.range (h + 1), columnIncrement U node ⊤ (-1) e
    rw [sum_columnIncrement]
    exact (finrank_eval_range U node ⊤ h (-1) ht).symm
  have hbound : (∑ i, ∑ j, finrank ℝ ↥(U i ⊓ V j)) ≤ ∑ e ∈ Finset.range m, e * (m - e) * ell e := by
    rw [hsum, ← triangular_degree_sum]
    apply Finset.sum_le_sum
    intro h hh
    exact stage_degree_bound U V node hn hUV (-1) ht h
  have h1 : (∑ i, ∑ j, (finrank ℝ ↥(U i ⊓ V j) : ℤ)) ≤
      ∑ e ∈ Finset.range m, ((e * (m - e) : ℕ) : ℤ) * (ell e : ℤ) := by
    exact_mod_cast hbound
  have h2 : ∑ e ∈ Finset.range m, ((e * (m - e) : ℕ) : ℤ) * (ell e : ℤ) ≤
      ∑ e ∈ Finset.range m, (((m : ℤ) - 2 * p - 1) * ((m - e : ℕ) : ℤ) + p * (p + 1)) * (ell e : ℤ) := by
    apply Finset.sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_right (parabola m p e (Finset.mem_range.mp he).le) (by positivity)
  have h3 : ∑ e ∈ Finset.range m, (((m : ℤ) - 2 * p - 1) * ((m - e : ℕ) : ℤ) + p * (p + 1)) * (ell e : ℤ) =
      ((m : ℤ) - 2 * p - 1) * ∑ i, (finrank ℝ (U i) : ℤ) + p * (p + 1) * ∑ e ∈ Finset.range m, (ell e : ℤ) := by
    have h4 : (∑ i, (finrank ℝ (U i) : ℤ)) = ∑ e ∈ Finset.range m, ((m - e : ℕ) : ℤ) * (ell e : ℤ) := by
      exact_mod_cast hdim
    rw [h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have h5 : (∑ e ∈ Finset.range m, (ell e : ℤ)) ≤ (finrank ℝ W : ℤ) := by exact_mod_cast hell
  have h6 : (p * (p + 1) : ℤ) * ∑ e ∈ Finset.range m, (ell e : ℤ) ≤ p * (p + 1) * (finrank ℝ W : ℤ) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

/-- For subspaces `U i`, `V i` with `U i ⊓ V i = ⊥`, indexed by a finite type. -/
theorem subspace_inequality {ι : Type*} [Fintype ι] (U V : ι → Submodule ℝ W)
    (hUV : ∀ i, Disjoint (U i) (V i)) (p : ℕ) :
    (∑ i, ∑ j, (finrank ℝ ↥(U i ⊓ V j) : ℤ)) ≤
      ((Fintype.card ι : ℤ) - 2 * p - 1) * ∑ i, (finrank ℝ (U i) : ℤ) + p * (p + 1) * (finrank ℝ W : ℤ) := by
  let e := (Fintype.equivFin ι).symm
  have h := subspace_inequality_fin (Fintype.card ι) (U ∘ e) (V ∘ e) (fun i => hUV _) p
  have h1 : (∑ i, ∑ j, (finrank ℝ ↥((U ∘ e) i ⊓ (V ∘ e) j) : ℤ)) = ∑ i, ∑ j, (finrank ℝ ↥(U i ⊓ V j) : ℤ) := by
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [← e.sum_comp (fun j => (finrank ℝ ↥(U (e i) ⊓ V j) : ℤ))]
    rfl
  have h2 : (∑ i, (finrank ℝ ((U ∘ e) i) : ℤ)) = ∑ i, (finrank ℝ (U i) : ℤ) := by
    rw [← e.sum_comp (fun i => (finrank ℝ (U i) : ℤ))]
    rfl
  rw [h1, h2] at h
  exact h

/-- The same inequality inside a subspace `T` that contains all `U i`. -/
theorem subspace_inequality_in {ι : Type*} [Fintype ι] (T : Submodule ℝ W) (U V : ι → Submodule ℝ W)
    (hU : ∀ i, U i ≤ T) (hUV : ∀ i, Disjoint (U i) (V i)) (p : ℕ) :
    (∑ i, ∑ j, (finrank ℝ ↥(U i ⊓ V j) : ℤ)) ≤
      ((Fintype.card ι : ℤ) - 2 * p - 1) * ∑ i, (finrank ℝ (U i) : ℤ) + p * (p + 1) * (finrank ℝ T : ℤ) := by
  have key : ∀ P : Submodule ℝ W, P ≤ T → finrank ℝ (P.comap T.subtype) = finrank ℝ P :=
    fun P hP => (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  have h := subspace_inequality (fun i => (U i).comap T.subtype) (fun i => (V i).comap T.subtype) (by
    intro i
    rw [disjoint_iff, ← Submodule.comap_inf, disjoint_iff.mp (hUV i)]
    exact Submodule.ker_subtype T) p
  have h1 : ∀ i j, finrank ℝ ↥((U i).comap T.subtype ⊓ (V j).comap T.subtype) = finrank ℝ ↥(U i ⊓ V j) := by
    intro i j
    rw [← Submodule.comap_inf]
    exact key _ (inf_le_left.trans (hU i))
  have h2 : ∀ i, finrank ℝ ((U i).comap T.subtype) = finrank ℝ (U i) := fun i => key _ (hU i)
  simp only [h1, h2] at h
  exact h

end CrossingLemma
