import CrossingLemma.Form

/-! The block of one vertex is nondegenerate. -/

noncomputable section
open Polynomial Finset Module
open scoped BigOperators Classical

namespace CrossingLemma

/-- The entry of the intersection matrix at a common endpoint: half the sign of the order. -/
def halfSign {ι : Type*} (r : LinearOrder ι) (i j : ι) : ℝ :=
  if r.lt i j then 1 / 2 else if r.lt j i then -(1 / 2) else 0

variable {E A B : Type*} [Fintype E] {α : E → A} {β : E → B} {x : B → ℝ} {J : E → E → ℝ} {q : ℕ}

theorem sum_star {M : Type*} [AddCommMonoid M] (a : A) (F : E → M) (hF : ∀ e, α e ≠ a → F e = 0) :
    ∑ e, F e = ∑ i : {e // α e = a}, F i := by
  rw [← Finset.sum_subtype (univ.filter fun e => α e = a) (by simp) F, sum_filter]
  apply sum_congr rfl; intro e _
  split_ifs with he
  · rfl
  · exact hF e he

theorem natDegree_factor (y : ℝ) (v : Fin q → ℝ) : ((C y - X) * pol q v).natDegree ≤ q := by
  have h1 : (C y - X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 : pol 0 v = 0 := by simpa using degree_pol v
    rw [h0, mul_zero, natDegree_zero]
  · have := Order.natDegree_lt_of_degree_lt hq (degree_pol v)
    refine natDegree_mul_le.trans ?_
    omega

theorem star_nondegenerate (hx : Function.Injective x) (hβ : ∀ e f, α e = α f → β e = β f → e = f) (a : A)
    (r : LinearOrder {e // α e = a}) (hJ : ∀ e f : {e // α e = a}, J e f = halfSign r e f)
    (w : E → Fin q → ℝ) (hw : w ∈ star α β x q a)
    (h : ∀ w' ∈ star α β x q a, form β x J q w w' = 0) : w = 0 := by
  let _ := r
  let ι := {e // α e = a}
  let y : ι → ℝ := fun i => x (β i)
  let W : ι → ℝ[X] := fun i => pol q (w i)
  have hy : Function.Injective y := by
    intro i j hij
    exact Subtype.ext (hβ _ _ (i.property.trans j.property.symm) (hx hij))
  have hmom : ∀ (v : E → Fin q → ℝ), v ∈ star α β x q a → ∀ c ≤ q,
      ∑ i : ι, C (y i ^ c) * pol q (v i) = 0 := by
    intro v hv c hc
    have h1 := congrArg (pol q) (hv.2 c hc)
    rw [map_zero, sum_star a _ (fun e he => by rw [hv.1 e he, smul_zero]), map_sum] at h1
    rw [← h1]
    apply sum_congr rfl; intro i _
    rw [map_smul, smul_eq_C_mul]
  have key := Order.detect (q := q) y hy W (fun i => degree_pol _) (hmom w hw) (by
    intro w' hw' hm'
    choose v' hv' using fun i => pol_surjective (w' i) (hw' i)
    let v : E → Fin q → ℝ := fun e => if h : α e = a then v' ⟨e, h⟩ else 0
    have hvi : ∀ i : ι, v i = v' i := fun i => dite_eq_left i.property
    have hv0 : ∀ e, α e ≠ a → v e = 0 := fun e he => dite_eq_right he
    have hvs : v ∈ star α β x q a := by
      refine ⟨hv0, fun c hc => ?_⟩
      apply pol_injective q
      rw [map_zero, sum_star a _ (fun e he => by rw [hv0 e he, smul_zero]), map_sum, ← hm' c hc]
      apply sum_congr rfl; intro i _
      rw [map_smul, smul_eq_C_mul, hvi, hv']
    have h1 := h v hvs
    rw [form_apply, sum_star a _ (by
      intro e he
      apply sum_eq_zero; intro f _
      rw [hw.1 e he, map_zero, zero_mul, mul_zero])] at h1
    have h2 : ∀ i : ι, (∑ f, J i f * (x (β i) - x (β f)) * (ev q (x (β f)) (w i) * ev q (x (β i)) (v f))) =
        ∑ j : ι, halfSign r i j * ((y i - y j) * (W i).eval (y j) * (w' j).eval (y i)) := by
      intro i
      rw [sum_star a _ (fun f hf => by rw [hv0 f hf, map_zero, mul_zero, mul_zero])]
      apply sum_congr rfl; intro j _
      rw [hJ, hvi, ev_eq, ev_eq, hv']
      ring
    rw [sum_congr rfl (fun i _ => h2 i)] at h1
    have h3 : ∀ i : ι, ∑ j : ι, ((y i - y j) * (W i).eval (y j) * (w' j).eval (y i)) = 0 := by
      intro i
      have h4 := Order.moment (q := q) univ y w' hm' ((C (y i) - X) * W i) (natDegree_factor _ _)
      have h5 := congrArg (eval (y i)) h4
      rw [eval_finsetSum, eval_zero] at h5
      rw [← h5]
      apply sum_congr rfl; intro j _
      simp only [eval_mul, eval_C, eval_sub, eval_X]
    have h6 : ∀ i j : ι, (if i < j then (y i - y j) * (W i).eval (y j) * (w' j).eval (y i) else 0) =
        halfSign r i j * ((y i - y j) * (W i).eval (y j) * (w' j).eval (y i)) +
          1 / 2 * ((y i - y j) * (W i).eval (y j) * (w' j).eval (y i)) := by
      intro i j
      unfold halfSign
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [ite_eq_left hij, ite_eq_left hij]; ring
      · subst hij
        simp
      · rw [ite_eq_right (not_lt.mpr hij.le), ite_eq_right (not_lt.mpr hij.le), ite_eq_left hij]; ring
    simp_rw [h6, sum_add_distrib, ← mul_sum]
    rw [h1, sum_congr rfl (fun i _ => h3 i)]
    simp)
  funext e
  by_cases he : α e = a
  · have := key ⟨e, he⟩
    exact pol_injective q (by rw [Pi.zero_apply, map_zero]; exact this)
  · exact hw.1 e he

end CrossingLemma
