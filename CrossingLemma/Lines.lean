import Mathlib.Tactic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic

/-! Symmetric polynomial functions in two variables, as powers of the space that is spanned by the functions
`(s - y) (s - v)`. -/

noncomputable section
open Finset
open scoped BigOperators

namespace CrossingLemma.Lines

/-- Functions of two real variables. -/
abbrev Fun := ℝ → ℝ → ℝ

/-- The function `(s - y) (s - v)`. -/
def ell (s : ℝ) : Fun := fun y v => (s - y) * (s - v)

/-- The space spanned by the functions `ell s`. -/
def L : Submodule ℝ Fun := Submodule.span ℝ (Set.range ell)

/-- The symmetric polynomials of degree at most `k` in each variable. -/
def Sy (k : ℕ) : Submodule ℝ Fun := L ^ k

theorem ell_apply (s y v : ℝ) : ell s y v = (s - y) * (s - v) := rfl

theorem ell_mem (s : ℝ) : ell s ∈ L := Submodule.subset_span ⟨s, rfl⟩

theorem ell_lagrange {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : ℝ) :
    ell s = ((s - b) * (s - c) / ((a - b) * (a - c))) • ell a + ((s - a) * (s - c) / ((b - a) * (b - c))) • ell b +
      ((s - a) * (s - b) / ((c - a) * (c - b))) • ell c := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h3 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h4 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h5 : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have h6 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  funext y v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ell]
  field_simp
  ring

theorem L_le_span {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L ≤ Submodule.span ℝ {ell a, ell b, ell c} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  rw [SetLike.mem_coe, ell_lagrange hab hac hbc s]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem one_mem_L : (1 : Fun) ∈ L := by
  have h : (1 : Fun) = (1 / 2 : ℝ) • ell 0 + (-1 : ℝ) • ell 1 + (1 / 2 : ℝ) • ell 2 := by
    funext y v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ell, Pi.one_apply]
    ring
  rw [h]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (ell_mem _))
    (Submodule.smul_mem _ _ (ell_mem _))) (Submodule.smul_mem _ _ (ell_mem _))

theorem Sy_le {k m : ℕ} (h : k ≤ m) : Sy k ≤ Sy m :=
  pow_le_pow_right' (Submodule.one_le.mpr one_mem_L) h

theorem mul_mem {k m : ℕ} {f g : Fun} (hf : f ∈ Sy k) (hg : g ∈ Sy m) : f * g ∈ Sy (k + m) := by
  unfold Sy at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hf hg

theorem ell_mem_one (s : ℝ) : ell s ∈ Sy 1 := by unfold Sy; rw [pow_one]; exact ell_mem s

theorem ell_mul_mem {k : ℕ} {f : Fun} (s : ℝ) (hf : f ∈ Sy k) : ell s * f ∈ Sy (k + 1) := by
  rw [add_comm]; exact mul_mem (ell_mem_one s) hf

theorem one_mem (k : ℕ) : (1 : Fun) ∈ Sy k := by
  have h : (1 : Fun) ∈ Sy 0 := by unfold Sy; rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  exact Sy_le (Nat.zero_le k) h

theorem prod_ell_mem {ι : Type*} (S : Finset ι) (x : ι → ℝ) : ∏ i ∈ S, ell (x i) ∈ Sy S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem 0
  | insert a S ha ih => rw [prod_insert ha, card_insert_of_notMem ha]; exact ell_mul_mem _ ih

/-- Induction for powers of `L`: a property of the elements of `Sy k` that is linear and holds for products
`l * g` with `l = ell s`, `s` in a set of three numbers. -/
theorem Sy_succ_le {k : ℕ} {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (p : Submodule ℝ Fun)
    (ha : ∀ g ∈ Sy k, ell a * g ∈ p) (hb : ∀ g ∈ Sy k, ell b * g ∈ p) (hc : ∀ g ∈ Sy k, ell c * g ∈ p) :
    Sy (k + 1) ≤ p := by
  unfold Sy at *
  rw [pow_succ']
  apply Submodule.mul_le.mpr
  intro l hl g hg
  have h1 := L_le_span hab hac hbc hl
  have h2 : Submodule.span ℝ {ell a, ell b, ell c} ≤ p.comap (LinearMap.mulRight ℝ g) := by
    apply Submodule.span_le.mpr
    rintro f (rfl | rfl | rfl)
    · exact ha g hg
    · exact hb g hg
    · exact hc g hg
  exact h2 h1

/-! Polynomial functions of one variable. -/

/-- The polynomial functions of degree at most `k`. -/
def Pol (k : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ u, f u = p.eval u}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    exact ⟨p + q, (Polynomial.natDegree_add_le _ _).trans (max_le hp hq), fun u => by simp [hf, hg]⟩
  smul_mem' := by
    rintro c f ⟨p, hp, hf⟩
    exact ⟨Polynomial.C c * p, (Polynomial.natDegree_C_mul_le _ _).trans hp, fun u => by simp [hf]⟩

theorem Pol_le {k m : ℕ} (h : k ≤ m) : Pol k ≤ Pol m := by
  rintro f ⟨p, hp, hf⟩
  exact ⟨p, hp.trans h, hf⟩

theorem Pol_mul {k m : ℕ} {f g : ℝ → ℝ} (hf : f ∈ Pol k) (hg : g ∈ Pol m) : f * g ∈ Pol (k + m) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  exact ⟨p * q, Polynomial.natDegree_mul_le.trans (add_le_add hp hq), fun u => by simp [hf, hg]⟩

/-- A polynomial function with more zeros than its degree is zero. -/
theorem Pol_zero {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ Pol k) (S : Finset ℝ) (hS : k < S.card)
    (h : ∀ s ∈ S, f s = 0) : f = 0 := by
  obtain ⟨p, hp, hf⟩ := hf
  have h0 : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p S
    · intro s hs; rw [← hf]; exact h s hs
    · omega
  funext u
  rw [hf, h0]; simp

/-- A polynomial function that vanishes outside a finite set is zero. -/
theorem Pol_zero_of_finite {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ Pol k) (N : Finset ℝ)
    (h : ∀ s, s ∉ N → f s = 0) : f = 0 := by
  obtain ⟨S, hS, hc⟩ := (Set.infinite_univ (α := ℝ)).sdiff (N.finite_toSet) |>.exists_subset_card_eq (k + 1)
  apply Pol_zero hf S (by omega)
  intro s hs
  apply h
  have := hS hs
  simpa using this

theorem right_mem {k : ℕ} {f : Fun} (hf : f ∈ Sy k) (y : ℝ) : f y ∈ Pol k := by
  induction k generalizing f with
  | zero =>
    unfold Sy at hf
    rw [pow_zero, Submodule.mem_one] at hf
    obtain ⟨c, rfl⟩ := hf
    exact ⟨Polynomial.C c, by simp, fun u => by simp [Pi.algebraMap_apply]⟩
  | succ k ih =>
    have h1 : Sy (k + 1) ≤ (Pol (k + 1)).comap (LinearMap.proj y) := by
      have key : ∀ s : ℝ, ∀ g ∈ Sy k, ell s * g ∈ (Pol (k + 1)).comap (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ → ℝ) y) := by
        intro s g hg
        have h2 : ell s y ∈ Pol 1 := ⟨Polynomial.C (s - y) * (Polynomial.C s - Polynomial.X), by
          refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
          simp, fun u => by simp [ell]⟩
        have h3 := Pol_mul h2 (ih hg)
        rw [add_comm] at h3
        exact h3
      exact Sy_succ_le (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num) _
        (key 0) (key 1) (key 2)
    exact h1 hf

theorem symm_of_mem {k : ℕ} {f : Fun} (hf : f ∈ Sy k) (y v : ℝ) : f y v = f v y := by
  let p : Submodule ℝ Fun :=
    { carrier := {f | ∀ y v, f y v = f v y}
      zero_mem' := fun _ _ => rfl
      add_mem' := by intro f g hf hg y v; simp only [Pi.add_apply]; rw [hf y v, hg y v]
      smul_mem' := by intro c f hf y v; simp only [Pi.smul_apply]; rw [hf y v] }
  have h : ∀ k, Sy k ≤ p := by
    intro k
    induction k with
    | zero =>
      unfold Sy
      rw [pow_zero]
      intro f hf
      rw [Submodule.mem_one] at hf
      obtain ⟨c, rfl⟩ := hf
      intro y v; rfl
    | succ k ih =>
      have key : ∀ s : ℝ, ∀ g ∈ Sy k, ell s * g ∈ p := by
        intro s g hg y v
        simp only [Pi.mul_apply, ell]
        rw [ih hg y v]; ring
      exact Sy_succ_le (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num) _
        (key 0) (key 1) (key 2)
  exact h k hf y v

theorem left_mem {k : ℕ} {f : Fun} (hf : f ∈ Sy k) (v : ℝ) : (fun y => f y v) ∈ Pol k := by
  have h : (fun y => f y v) = f v := by funext y; exact symm_of_mem hf y v
  rw [h]; exact right_mem hf v

/-- `Sy k` is spanned by the products of `k` different functions `ell s`, and we may avoid finitely many `s`. -/
theorem Sy_le_span (k : ℕ) (N : Finset ℝ) :
    Sy k ≤ Submodule.span ℝ {g | ∃ S : Finset ℝ, S.card = k ∧ Disjoint S N ∧ g = ∏ s ∈ S, ell s} := by
  induction k generalizing N with
  | zero =>
    unfold Sy
    rw [pow_zero]
    intro f hf
    rw [Submodule.mem_one] at hf
    obtain ⟨c, rfl⟩ := hf
    have h1 : (algebraMap ℝ Fun c) = c • (1 : Fun) := Algebra.algebraMap_eq_smul_one c
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, rfl, by simp, by simp⟩)
  | succ k ih =>
    -- three numbers outside of `N`
    obtain ⟨T, hT, hc⟩ := (Set.infinite_univ (α := ℝ)).sdiff (N.finite_toSet) |>.exists_subset_card_eq 3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
    have key : ∀ s ∈ ({a, b, c} : Finset ℝ), ∀ g ∈ Sy k, ell s * g ∈
        Submodule.span ℝ {g | ∃ S : Finset ℝ, S.card = k + 1 ∧ Disjoint S N ∧ g = ∏ s ∈ S, ell s} := by
      intro s hs g hg
      have h1 := ih (insert s N) hg
      have h2 : Submodule.span ℝ {g | ∃ S : Finset ℝ, S.card = k ∧ Disjoint S (insert s N) ∧
          g = ∏ s ∈ S, ell s} ≤ (Submodule.span ℝ {g | ∃ S : Finset ℝ, S.card = k + 1 ∧ Disjoint S N ∧
          g = ∏ s ∈ S, ell s}).comap (LinearMap.mulLeft ℝ (ell s)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨S, hS, hd, rfl⟩
        apply Submodule.subset_span
        have hsS : s ∉ S := fun h => Finset.disjoint_left.mp hd h (mem_insert_self _ _)
        refine ⟨insert s S, by rw [card_insert_of_notMem hsS, hS], ?_, by rw [prod_insert hsS]; rfl⟩
        rw [disjoint_insert_left]
        constructor
        · have := hT (Finset.mem_coe.mpr hs)
          simpa using this
        · exact Disjoint.mono_right (subset_insert _ _) hd
      exact h2 h1
    exact Sy_succ_le hab hac hbc _ (key a (by simp)) (key b (by simp)) (key c (by simp))

/-- The zero-counting lemma. -/
theorem zero_count {m : ℕ} (ρ : Fun →ₗ[ℝ] (ℝ → ℝ)) (hdeg : ∀ g ∈ Sy (m + 1), ρ g ∈ Pol m)
    (h0 : ∀ u, ∀ h ∈ Sy m, ρ (ell u * h) u = 0) : ∀ g ∈ Sy (m + 1), ρ g = 0 := by
  have h1 : Sy (m + 1) ≤ LinearMap.ker ρ := by
    refine (Sy_le_span (m + 1) ∅).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨S, hS, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply Pol_zero (hdeg _ (by have := prod_ell_mem S (fun s => s); rwa [hS] at this)) S (by omega)
    intro s hs
    rw [← mul_prod_erase S _ hs]
    apply h0
    have := prod_ell_mem (S.erase s) (fun s => s)
    rwa [card_erase_of_mem hs, hS, Nat.add_sub_cancel] at this
  exact fun g hg => h1 hg

/-- Division by `ell s`. -/
theorem exists_div_aux (s : ℝ) (k : ℕ) {f : Fun} (hf : f ∈ Sy (k + 1)) :
    ∃ G : ℝ → ℝ, ∃ f' ∈ Sy k, ∀ y v, f y v = G (y + v - s) + ell s y v * f' y v := by
  let p : ℕ → Submodule ℝ Fun := fun k =>
    { carrier := {f | ∃ G : ℝ → ℝ, ∃ f' ∈ Sy k, ∀ y v, f y v = G (y + v - s) + ell s y v * f' y v}
      zero_mem' := ⟨0, 0, Submodule.zero_mem _, by intro y v; simp⟩
      add_mem' := by
        rintro f g ⟨G, f', hf', hf⟩ ⟨H, g', hg', hg⟩
        refine ⟨G + H, f' + g', Submodule.add_mem _ hf' hg', fun y v => ?_⟩
        simp only [Pi.add_apply]; rw [hf, hg]; ring
      smul_mem' := by
        rintro c f ⟨G, f', hf', hf⟩
        refine ⟨c • G, c • f', Submodule.smul_mem _ _ hf', fun y v => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul]; rw [hf]; ring }
  -- the function `y + v - s` is in `Sy 1`
  have hτ : (fun y v => y + v - s : Fun) ∈ Sy 1 := by
    have h : (fun y v => y + v - s : Fun) = (1 / 2 : ℝ) • (ell (s - 1) - ell (s + 1)) + (s : ℝ) • (1 : Fun) := by
      funext y v
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ell, Pi.one_apply]; ring
    rw [h]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (ell_mem_one _) (ell_mem_one _)))
      (Submodule.smul_mem _ _ (one_mem 1))
  have h : ∀ k, Sy (k + 1) ≤ p k := by
    intro k
    induction k with
    | zero =>
      have key : ∀ a : ℝ, ∀ g ∈ Sy 0, ell a * g ∈ p 0 := by
        intro a g hg
        unfold Sy at hg
        rw [pow_zero, Submodule.mem_one] at hg
        obtain ⟨c, rfl⟩ := hg
        refine ⟨fun w => c * ((a - s) * (a - w)), c • 1, Submodule.smul_mem _ _ (one_mem 0), fun y v => ?_⟩
        simp only [Pi.mul_apply, Pi.algebraMap_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, ell,
          Algebra.algebraMap_self, RingHom.id_apply]
        ring
      exact Sy_succ_le (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num) _
        (key 0) (key 1) (key 2)
    | succ k ih =>
      have key : ∀ a : ℝ, ∀ g ∈ Sy (k + 1), ell a * g ∈ p (k + 1) := by
        intro a g hg
        obtain ⟨G, f', hf', hg'⟩ := ih hg
        refine ⟨fun w => (a - s) * (a - w) * G w,
          g + ((a - s) • (a • 1 - (fun y v => y + v - s : Fun))) * f', ?_, fun y v => ?_⟩
        · refine Submodule.add_mem _ hg ?_
          have h1 : ((a - s) • (a • (1 : Fun) - (fun y v => y + v - s : Fun))) ∈ Sy 1 :=
            Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem 1)) hτ)
          have := mul_mem h1 hf'
          rwa [add_comm] at this
        · simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
          have h2 := hg' y v
          simp only [ell] at h2 ⊢
          linear_combination ((a - y) * (a - v) - (s - y) * (s - v)) * h2
      exact Sy_succ_le (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num) _
        (key 0) (key 1) (key 2)
  exact h k hf

theorem exists_div (s : ℝ) (k : ℕ) {f : Fun} (hf : f ∈ Sy (k + 1)) (h : ∀ v, f s v = 0) :
    ∃ f' ∈ Sy k, f = ell s * f' := by
  obtain ⟨G, f', hf', hG⟩ := exists_div_aux s k hf
  refine ⟨f', hf', ?_⟩
  have hG0 : ∀ w, G w = 0 := by
    intro w
    have := hG s w
    rw [h w] at this
    simp only [ell, sub_self, zero_mul, add_zero, add_sub_cancel_left] at this
    exact this.symm
  funext y v
  rw [hG, hG0, zero_add]; rfl

theorem eq_zero_of_zero {s : ℝ} {f : Fun} (hf : f ∈ Sy 0) (h : ∀ v, f s v = 0) : f = 0 := by
  unfold Sy at hf
  rw [pow_zero, Submodule.mem_one] at hf
  obtain ⟨c, rfl⟩ := hf
  have h1 : c = 0 := h 0
  rw [h1, map_zero]

end CrossingLemma.Lines
