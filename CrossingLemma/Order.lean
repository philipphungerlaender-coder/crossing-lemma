import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic

/-! Order detection: the local form at a vertex is nondegenerate for every order of the edges. -/

noncomputable section
open Polynomial Finset
open scoped BigOperators

namespace CrossingLemma.Order

variable {d q : ℕ} {ξ : ℕ → ℝ} {ω : ℕ → ℝ[X]}

/-- Partial sums over the first `k` edges. -/
def part (ξ : ℕ → ℝ) (ω : ℕ → ℝ[X]) (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun h := ∑ j ∈ range k, C (h.eval (ξ j)) * ((C (ξ j) - X) * ω j)
  map_add' h h' := by simp [add_mul, sum_add_distrib]
  map_smul' c h := by
    simp only [RingHom.id_apply, smul_eq_C_mul, mul_sum, eval_mul, eval_C, C_mul, mul_assoc]

theorem part_apply (k : ℕ) (h : ℝ[X]) :
    part ξ ω k h = ∑ j ∈ range k, C (h.eval (ξ j)) * ((C (ξ j) - X) * ω j) := rfl

theorem part_succ (k : ℕ) (h : ℝ[X]) :
    part ξ ω (k + 1) h = part ξ ω k h + C (h.eval (ξ k)) * ((C (ξ k) - X) * ω k) := by
  simp only [part_apply, sum_range_succ]

theorem moment {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ι → ℝ[X])
    (hs : ∀ c ≤ q, ∑ i ∈ s, C (x i ^ c) * w i = 0) (L : ℝ[X]) (hL : L.natDegree ≤ q) :
    ∑ i ∈ s, C (L.eval (x i)) * w i = 0 := by
  have h1 : ∀ i, C (L.eval (x i)) * w i = ∑ c ∈ range (q + 1), C (L.coeff c) * (C (x i ^ c) * w i) := by
    intro i
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hL)]
    simp only [map_sum, C_mul, sum_mul, mul_assoc]
  simp_rw [h1]
  rw [sum_comm]
  apply sum_eq_zero
  intro c hc
  rw [← mul_sum, hs c (Nat.lt_succ_iff.mp (mem_range.mp hc)), mul_zero]

theorem part_full (hsum : ∀ c ≤ q, ∑ k ∈ range d, C (ξ k ^ c) * ω k = 0) (h : ℝ[X])
    (hh : h.natDegree < q) : part ξ ω d h = 0 := by
  have h1 := moment (range d) ξ ω hsum (h * X) (by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]; omega)
  have h2 := moment (range d) ξ ω hsum h (by omega)
  have h3 : part ξ ω d h = (∑ k ∈ range d, C ((h * X).eval (ξ k)) * ω k) -
      X * ∑ k ∈ range d, C (h.eval (ξ k)) * ω k := by
    rw [part_apply, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    simp only [eval_mul, eval_X, C_mul]
    ring
  rw [h3, h1, h2, mul_zero, sub_zero]

theorem part_periodic (hξ : Function.Periodic ξ d) (hω : Function.Periodic ω d)
    (hsum : ∀ c ≤ q, ∑ k ∈ range d, C (ξ k ^ c) * ω k = 0) (h : ℝ[X])
    (hh : h.natDegree < q) (k : ℕ) : part ξ ω (k + d) h = part ξ ω k h := by
  have h1 := part_full hsum h hh
  rw [part_apply] at h1 ⊢
  rw [part_apply, add_comm k d, sum_range_add, h1, zero_add]
  apply sum_congr rfl
  intro j _
  rw [add_comm d j, hξ j, hω j]

theorem natDegree_part (hdeg : ∀ k, (ω k).natDegree < q) (k : ℕ) (h : ℝ[X]) :
    (part ξ ω k h).natDegree ≤ q := by
  rw [part_apply]
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_mul_le.trans ?_
  have h1 : (C (ξ j) - X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  have h2 := hdeg j
  omega

/-- The product of the `q - 1` linear factors after place `s`. -/
def window (ξ : ℕ → ℝ) (q s : ℕ) : ℝ[X] := ∏ j ∈ range (q - 1), (X - C (ξ (s + 1 + j)))

theorem natDegree_window (hq : 1 ≤ q) (s : ℕ) : (window ξ q s).natDegree < q := by
  unfold window
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  omega

theorem eval_window (s j : ℕ) (hj : j < q - 1) : (window ξ q s).eval (ξ (s + 1 + j)) = 0 := by
  unfold window
  rw [eval_prod]
  apply prod_eq_zero (mem_range.mpr hj)
  simp

theorem eval_window_ne (hinj : ∀ s i j, i < d → j < d → ξ (s + i) = ξ (s + j) → i = j)
    (hd : q + 1 ≤ d) (hq : 1 ≤ q) (s : ℕ) : (window ξ q s).eval (ξ (s + q)) ≠ 0 := by
  unfold window
  rw [eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  have hj' := mem_range.mp hj
  simp only [eval_sub, eval_X, eval_C]
  intro h0
  have := hinj s q (1 + j) (by omega) (by omega) (by
    rw [← add_assoc]
    exact sub_eq_zero.mp h0)
  omega

section Core

variable (hξ : Function.Periodic ξ d) (hω : Function.Periodic ω d)
  (hinj : ∀ s i j, i < d → j < d → ξ (s + i) = ξ (s + j) → i = j)
  (hq : 1 ≤ q) (hd : q + 1 ≤ d) (hdeg : ∀ k, (ω k).natDegree < q)
  (hsum : ∀ c ≤ q, ∑ k ∈ range d, C (ξ k ^ c) * ω k = 0)
  (Γ : ℝ[X] →ₗ[ℝ] ℝ[X]) (hΓ : ∀ h, (Γ h).natDegree ≤ q)
  (hzero : ∀ k < d, ∀ h : ℝ[X], h.natDegree < q → (part ξ ω k h - Γ h).eval (ξ k) = 0)

include hξ hω hsum hzero hd in
theorem zero_at (k : ℕ) (h : ℝ[X]) (hh : h.natDegree < q) :
    (part ξ ω k h - Γ h).eval (ξ k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < d
    · exact hzero k hk h hh
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + d := ⟨k - d, by omega⟩
      rw [part_periodic hξ hω hsum h hh, hξ j]
      exact ih j (by omega)

omit hξ in
theorem part_window (s i : ℕ) (hi : i < q) :
    part ξ ω (s + 1 + i) (window ξ q s) = part ξ ω (s + 1) (window ξ q s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← add_assoc, part_succ, eval_window s i (by omega), C_0, zero_mul, add_zero]
    exact ih (by omega)

include hξ hω hinj hq hd hdeg hsum hΓ hzero

/-- The polynomial attached to a window has `q + 1` zeros. -/
theorem window_zero (s i : ℕ) (hi : i < q) :
    part ξ ω (s + 1 + i) (window ξ q s) - Γ (window ξ q s) = 0 := by
  rw [part_window s i hi]
  have hw := natDegree_window (ξ := ξ) hq s
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (q + 1) => ξ (s + i.val))
  · intro i j hij
    exact Fin.ext (hinj s i j (by omega) (by omega) hij)
  · intro i
    rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · have h1 := zero_at hξ hω hd hsum Γ hzero s _ hw
      simp only [h0, add_zero]
      rw [part_succ]
      simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, zero_mul, mul_zero, add_zero] at h1 ⊢
      exact h1
    · have h1 := zero_at hξ hω hd hsum Γ hzero (s + 1 + (i.val - 1)) _ hw
      rw [part_window s (i.val - 1) (by omega)] at h1
      rwa [show s + 1 + (i.val - 1) = s + i.val by omega] at h1
  · rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    have := natDegree_part (ξ := ξ) hdeg (s + 1) (window ξ q s)
    have := hΓ (window ξ q s)
    omega

/-- The windows that contain the place `l` span the polynomials of degree less than `q`. -/
theorem all_zero (l : ℕ) (hl : q ≤ l) (n : ℕ) (hn : n ≤ q) (h : ℝ[X]) (hh : h.natDegree < q)
    (hz : ∀ i < q - n, h.eval (ξ (l + i)) = 0) : part ξ ω l h - Γ h = 0 := by
  induction n generalizing h with
  | zero =>
    have h0 : h = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin q => ξ (l + i.val))
      · intro i j hij
        exact Fin.ext (hinj l i j (by omega) (by omega) hij)
      · intro i
        exact hz i (by omega)
      · rwa [Fintype.card_fin]
    rw [h0, map_zero, map_zero, sub_zero]
  | succ n ih =>
    set s := l - n - 1 with hs
    set H := window ξ q s with hH
    have hHd : H.natDegree < q := natDegree_window hq s
    have hp : l + (q - (n + 1)) = s + q := by omega
    have hne : H.eval (ξ (l + (q - (n + 1)))) ≠ 0 := by
      rw [hp]; exact eval_window_ne hinj hd hq s
    have hR : part ξ ω l H - Γ H = 0 := by
      have := window_zero hξ hω hinj hq hd hdeg hsum Γ hΓ hzero s n (by omega)
      rwa [show s + 1 + n = l by omega] at this
    set c := h.eval (ξ (l + (q - (n + 1)))) / H.eval (ξ (l + (q - (n + 1)))) with hc
    have h1 := ih (by omega) (h - c • H) (by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
      have := natDegree_smul_le c H
      omega) (by
      intro i hi
      by_cases hi' : i < q - (n + 1)
      · rw [eval_sub, eval_smul, hz i hi', show l + i = s + 1 + (n + i) by omega,
          eval_window s (n + i) (by omega), smul_zero, sub_zero]
      · rw [show i = q - (n + 1) by omega, eval_sub, eval_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hne,
          sub_self])
    rw [map_sub, map_sub, map_smul, map_smul] at h1
    have h2 : part ξ ω l h - Γ h = (part ξ ω l h - c • part ξ ω l H - (Γ h - c • Γ H)) +
        c • (part ξ ω l H - Γ H) := by
      rw [smul_sub]; ring
    rw [h2, h1, hR, smul_zero, add_zero]

theorem family_zero (k : ℕ) : ω k = 0 := by
  have h1 : (1 : ℝ[X]).natDegree < q := by rw [natDegree_one]; omega
  set l := k + q * d with hl
  have hql : q ≤ l := by
    have : q * 1 ≤ q * d := Nat.mul_le_mul_left q (by omega)
    omega
  have h2 := all_zero hξ hω hinj hq hd hdeg hsum Γ hΓ hzero l hql q le_rfl 1 h1 (by
    intro i hi; omega)
  have h3 := all_zero hξ hω hinj hq hd hdeg hsum Γ hΓ hzero (l + 1) (by omega) q le_rfl 1 h1 (by
    intro i hi; omega)
  rw [part_succ, eval_one, C_1, one_mul] at h3
  have h4 : (C (ξ l) - X) * ω l = 0 := by
    linear_combination h3 - h2
  have h5 : ω l = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · exfalso
      have := congrArg (fun p : ℝ[X] => p.coeff 1) h
      simp at this
    · exact h
  have h6 : ω (k + q * d) = ω k := by
    have := hω.nat_mul q k
    simpa using this
  rw [← h6]
  exact h5

end Core

/-- A linear functional that vanishes on the kernel of a linear map factors through it. -/
theorem factor {P Q : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
    (A : P →ₗ[ℝ] Q) (φ : P →ₗ[ℝ] ℝ) (h : ∀ v, A v = 0 → φ v = 0) : ∃ g : Q →ₗ[ℝ] ℝ, ∀ v, φ v = g (A v) := by
  have h1 : φ ∈ (LinearMap.ker A).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    exact h v hv
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, fun v => by rw [← hg]; rfl⟩

theorem small_family {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (hx : Function.Injective x)
    (w : ι → ℝ[X]) (hm : ∀ c ≤ q, ∑ i, C (x i ^ c) * w i = 0) (hd : Fintype.card ι ≤ q + 1) (i : ι) :
    w i = 0 := by
  have h1 := moment univ x w hm (∏ j ∈ univ.erase i, (X - C (x j))) (by
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, card_erase_of_mem (mem_univ i), card_univ, smul_eq_mul, mul_one]
    omega)
  rw [sum_eq_single i] at h1
  · rcases mul_eq_zero.mp h1 with h | h
    · exfalso
      rw [C_eq_zero, eval_prod, prod_eq_zero_iff] at h
      obtain ⟨j, hj, h⟩ := h
      simp only [eval_sub, eval_X, eval_C] at h
      exact (mem_erase.mp hj).1 (hx (sub_eq_zero.mp h)).symm
    · exact h
  · intro j _ hj
    rw [eval_prod, prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ j⟩) (by simp), C_0, zero_mul]
  · intro h; exact absurd (mem_univ i) h

theorem natDegree_lt_of_degree_lt {h : ℝ[X]} (hq : 1 ≤ q) (hh : h.degree < q) : h.natDegree < q := by
  by_cases h0 : h = 0
  · subst h0; rw [natDegree_zero]; exact hq
  · exact (natDegree_lt_iff_degree_lt h0).mpr hh

theorem degree_lt_of_natDegree_lt {h : ℝ[X]} (hh : h.natDegree < q) : h.degree < q := by
  by_cases h0 : h = 0
  · subst h0; simp
  · exact (natDegree_lt_iff_degree_lt h0).mp hh

/-- The coefficients below `q`, as an element of the space of polynomials of degree less than `q`. -/
def cut (q : ℕ) : ℝ[X] →ₗ[ℝ] degreeLT ℝ q :=
  (degreeLTEquiv ℝ q).symm.toLinearMap ∘ₗ LinearMap.pi fun i => lcoeff ℝ i

theorem cut_eq {h : ℝ[X]} (hh : h.degree < q) : cut q h = ⟨h, mem_degreeLT.mpr hh⟩ := by
  apply (degreeLTEquiv ℝ q).injective
  simp only [cut, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  funext i
  rfl

/-- Order detection for the standard order of `Fin d` and arbitrary nodes. -/
theorem detect_fin {d q : ℕ} (x : Fin d → ℝ) (hx : Function.Injective x) (w : Fin d → ℝ[X])
    (hw : ∀ i, (w i).degree < q) (hm : ∀ c ≤ q, ∑ i, C (x i ^ c) * w i = 0)
    (h : ∀ w' : Fin d → ℝ[X], (∀ i, (w' i).degree < q) → (∀ c ≤ q, ∑ i, C (x i ^ c) * w' i = 0) →
      ∑ i, ∑ j, (if i < j then (x i - x j) * (w i).eval (x j) * (w' j).eval (x i) else 0) = 0)
    (i : Fin d) : w i = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using hw i
  by_cases hd : d ≤ q + 1
  · exact small_family x hx w hm (by simpa using hd) i
  have hd0 : 0 < d := by omega
  let P := degreeLT ℝ q
  let A : (Fin d → P) →ₗ[ℝ] (Fin (q + 1) → P) :=
    LinearMap.pi fun c => ∑ i, (x i ^ (c : ℕ)) • LinearMap.proj i
  let φ : (Fin d → P) →ₗ[ℝ] ℝ := ∑ i, ∑ j, if i < j then
    ((x i - x j) * (w i).eval (x j)) • ((leval (x i)).comp (P.subtype.comp (LinearMap.proj j))) else 0
  have hφ : ∀ v, φ v = ∑ i, ∑ j,
      (if i < j then (x i - x j) * (w i).eval (x j) * ((v j : P) : ℝ[X]).eval (x i) else 0) := by
    intro v
    simp only [φ, LinearMap.sum_apply]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    split_ifs
    · simp [leval, mul_assoc]
    · rfl
  have hA : ∀ v c, ((A v c : P) : ℝ[X]) = ∑ i, C (x i ^ (c : ℕ)) * ((v i : P) : ℝ[X]) := by
    intro v c
    simp only [A, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Submodule.coe_sum, Submodule.coe_smul, smul_eq_C_mul]
  obtain ⟨g, hg⟩ := factor A φ (by
    intro v hv
    rw [hφ]
    apply h (fun j => ((v j : P) : ℝ[X])) (fun j => mem_degreeLT.mp (v j).property)
    intro c hc
    have := congrArg (fun p : P => (p : ℝ[X])) (congrFun hv ⟨c, by omega⟩)
    rw [hA] at this
    simpa using this)
  let Γ : ℝ[X] →ₗ[ℝ] ℝ[X] := ∑ c : Fin (q + 1),
    (monomial (c : ℕ)).comp (g.comp ((LinearMap.single ℝ (fun _ => P) c).comp (cut q)))
  have hΓ : ∀ f, Γ f = ∑ c : Fin (q + 1), monomial (c : ℕ) (g (Pi.single c (cut q f))) := by
    intro f
    simp only [Γ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply]
  let ξ : ℕ → ℝ := fun k => x ⟨k % d, Nat.mod_lt _ hd0⟩
  let ω : ℕ → ℝ[X] := fun k => w ⟨k % d, Nat.mod_lt _ hd0⟩
  have hξ : ∀ i : Fin d, ξ i = x i := fun i => by
    simp only [ξ]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hω : ∀ i : Fin d, ω i = w i := fun i => by
    simp only [ω]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have key : ∀ k, ω k = 0 := by
    apply family_zero (d := d) (q := q) (ξ := ξ) (Γ := Γ)
    · intro k; simp only [ξ, Nat.add_mod_right]
    · intro k; simp only [ω, Nat.add_mod_right]
    · intro s i j hi hj hij
      have h1 := congrArg Fin.val (hx hij)
      simp only at h1
      have h2 : i % d = j % d := Nat.ModEq.add_left_cancel' s h1
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
    · exact hq
    · omega
    · intro k; exact natDegree_lt_of_degree_lt hq (hw _)
    · intro c hc
      rw [← hm c hc, Finset.sum_range]
      apply sum_congr rfl; intro i _
      rw [hξ, hω]
    · intro f
      rw [hΓ]
      apply natDegree_sum_le_of_forall_le
      intro c _
      exact (natDegree_monomial_le _).trans (by omega)
    · intro k hk f hf
      rw [eval_sub, sub_eq_zero]
      have hf' := degree_lt_of_natDegree_lt hf
      let k' : Fin d := ⟨k, hk⟩
      let v : Fin d → P := Pi.single k' (cut q f)
      have e1 : φ v = (part ξ ω k f).eval (ξ k) := by
        have h1 : ∀ i : Fin d, (∑ j, (if i < j then (x i - x j) * (w i).eval (x j) *
            ((v j : P) : ℝ[X]).eval (x i) else 0)) =
            if (i : ℕ) < k then (C (f.eval (ξ i)) * ((C (ξ i) - X) * ω i)).eval (ξ k) else 0 := by
          intro i
          rw [sum_eq_single k']
          · have hvk : ((v k' : P) : ℝ[X]) = f := by
              simp only [v, Pi.single_eq_same, cut_eq hf']
            have hxk : ξ k = x k' := hξ k'
            rw [hvk, hξ, hω, hxk]
            simp only [k', Fin.lt_def, eval_mul, eval_sub, eval_C, eval_X]
            split_ifs <;> ring
          · intro j _ hj
            have : ((v j : P) : ℝ[X]) = 0 := by
              simp only [v, Pi.single_eq_of_ne hj, Submodule.coe_zero]
            rw [this, eval_zero, mul_zero, ite_self]
          · intro hk'; exact absurd (mem_univ _) hk'
        rw [hφ, part_apply, eval_finsetSum, sum_congr rfl (fun i _ => h1 i)]
        refine (Finset.sum_range (n := d) (fun i => if i < k then
            (C (f.eval (ξ i)) * ((C (ξ i) - X) * ω i)).eval (ξ k) else 0)).symm.trans ?_
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext i
        simp only [mem_filter, mem_range]
        omega
      have e2 : g (A v) = (Γ f).eval (ξ k) := by
        have hxk : ξ k = x k' := hξ k'
        have h1 : A v = ∑ c : Fin (q + 1), (x k' ^ (c : ℕ)) • Pi.single c (cut q f) := by
          funext c
          simp only [A, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
            Finset.sum_apply, Pi.smul_apply]
          rw [sum_eq_single k', sum_eq_single c]
          · simp only [v, Pi.single_eq_same]
          · intro c' _ hc'
            rw [Pi.single_eq_of_ne (Ne.symm hc'), smul_zero]
          · intro h'; exact absurd (mem_univ _) h'
          · intro j _ hj
            simp only [v, Pi.single_eq_of_ne hj, smul_zero]
          · intro h'; exact absurd (mem_univ _) h'
        rw [hΓ, eval_finsetSum, h1, map_sum, hxk]
        apply sum_congr rfl; intro c _
        rw [map_smul, eval_monomial, smul_eq_mul, mul_comm]
      rw [← e1, ← e2, hg]
  rw [← hω, key]

/-- Order detection for an arbitrary linear order on the edges at a vertex. -/
theorem detect {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ} (x : ι → ℝ) (hx : Function.Injective x)
    (w : ι → ℝ[X]) (hw : ∀ i, (w i).degree < q) (hm : ∀ c ≤ q, ∑ i, C (x i ^ c) * w i = 0)
    (h : ∀ w' : ι → ℝ[X], (∀ i, (w' i).degree < q) → (∀ c ≤ q, ∑ i, C (x i ^ c) * w' i = 0) →
      ∑ i, ∑ j, (if i < j then (x i - x j) * (w i).eval (x j) * (w' j).eval (x i) else 0) = 0)
    (i : ι) : w i = 0 := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have key := detect_fin (q := q) (x ∘ e) (hx.comp e.injective) (w ∘ e) (fun i => hw _) (by
    intro c hc
    rw [← hm c hc, ← e.toEquiv.sum_comp]
    rfl) (by
    intro w' hw' hm'
    have h1 := h (w' ∘ e.symm) (fun i => hw' _) (by
      intro c hc
      rw [← hm' c hc, ← e.toEquiv.sum_comp]
      apply sum_congr rfl; intro i _
      simp)
    have h2 : ∀ F : ι → ι → ℝ, ∑ i, ∑ j, F i j = ∑ i, ∑ j, F (e i) (e j) := by
      intro F
      rw [← e.toEquiv.sum_comp]
      apply sum_congr rfl; intro i _
      exact (e.toEquiv.sum_comp (F (e i))).symm
    rw [h2] at h1
    refine Eq.trans ?_ h1
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    simp)
  have := key (e.symm i)
  simpa using this

end CrossingLemma.Order
