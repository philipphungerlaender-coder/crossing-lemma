import CrossingLemma.Order

/-! The bilinear form of a signed intersection matrix on families of polynomials attached to the edges. -/

noncomputable section
open Polynomial Finset Module
open scoped BigOperators Classical

namespace CrossingLemma

/-- The polynomial of degree less than `q` with given coefficients. -/
def pol (q : ℕ) : (Fin q → ℝ) →ₗ[ℝ] ℝ[X] := (degreeLT ℝ q).subtype ∘ₗ (degreeLTEquiv ℝ q).symm.toLinearMap

theorem pol_apply {q : ℕ} (v : Fin q → ℝ) : pol q v = ∑ i : Fin q, monomial (i : ℕ) (v i) := rfl

theorem degree_pol {q : ℕ} (v : Fin q → ℝ) : (pol q v).degree < q :=
  mem_degreeLT.mp ((degreeLTEquiv ℝ q).symm v).property

theorem pol_injective (q : ℕ) : Function.Injective (pol q) :=
  (Submodule.injective_subtype _).comp (degreeLTEquiv ℝ q).symm.injective

theorem pol_surjective {q : ℕ} (h : ℝ[X]) (hh : h.degree < q) : ∃ v, pol q v = h :=
  ⟨degreeLTEquiv ℝ q ⟨h, mem_degreeLT.mpr hh⟩, by simp [pol]⟩

/-- Evaluation of the polynomial with given coefficients. -/
def ev (q : ℕ) (u : ℝ) : (Fin q → ℝ) →ₗ[ℝ] ℝ := (leval u).comp (pol q)

theorem ev_eq {q : ℕ} (u : ℝ) (v : Fin q → ℝ) : ev q u v = (pol q v).eval u := rfl

theorem ev_apply {q : ℕ} (u : ℝ) (v : Fin q → ℝ) : ev q u v = ∑ i : Fin q, v i * u ^ (i : ℕ) := by
  rw [ev_eq, pol_apply, eval_finsetSum]
  simp only [eval_monomial]

variable {E A B : Type*} [Fintype E] (α : E → A) (β : E → B) (x : B → ℝ) (J : E → E → ℝ) (q : ℕ)

/-- The form attached to `J`. -/
def form : (E → Fin q → ℝ) →ₗ[ℝ] (E → Fin q → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e, ∑ f, (J e f * (x (β e) - x (β f))) •
    ((ev q (x (β f))).comp (LinearMap.proj e)).smulRight ((ev q (x (β e))).comp (LinearMap.proj f))

theorem form_apply (w w' : E → Fin q → ℝ) : form β x J q w w' =
    ∑ e, ∑ f, J e f * (x (β e) - x (β f)) * (ev q (x (β f)) (w e) * ev q (x (β e)) (w' f)) := by
  simp only [form, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]

/-- Families that satisfy the moment conditions at every vertex of the first class. -/
def total : Submodule ℝ (E → Fin q → ℝ) where
  carrier := {w | ∀ a, ∀ c ≤ q, ∑ e with α e = a, x (β e) ^ c • w e = 0}
  zero_mem' := by intro a c _; simp
  add_mem' := by
    intro w w' hw hw' a c hc
    simp only [Pi.add_apply, smul_add, sum_add_distrib, hw a c hc, hw' a c hc, add_zero]
  smul_mem' := by
    intro r w hw a c hc
    simp only [Pi.smul_apply]
    simp_rw [smul_comm _ r]
    rw [← smul_sum, hw a c hc, smul_zero]

/-- Families at one vertex of the first class. -/
def star (a : A) : Submodule ℝ (E → Fin q → ℝ) where
  carrier := {w | (∀ e, α e ≠ a → w e = 0) ∧ ∀ c ≤ q, ∑ e, x (β e) ^ c • w e = 0}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    intro w w' hw hw'
    refine ⟨fun e he => by simp [hw.1 e he, hw'.1 e he], fun c hc => ?_⟩
    simp only [Pi.add_apply, smul_add, sum_add_distrib, hw.2 c hc, hw'.2 c hc, add_zero]
  smul_mem' := by
    intro r w hw
    refine ⟨fun e he => by simp [hw.1 e he], fun c hc => ?_⟩
    simp only [Pi.smul_apply]
    simp_rw [smul_comm _ r]
    rw [← smul_sum, hw.2 c hc, smul_zero]

variable {α β x J q}

theorem star_le_total (a : A) : star α β x q a ≤ total α β x q := by
  intro w hw a' c hc
  by_cases h : a' = a
  · subst h
    rw [← hw.2 c hc, sum_filter]
    apply sum_congr rfl; intro e _
    split_ifs with he
    · rfl
    · rw [hw.1 e he, smul_zero]
  · apply sum_eq_zero
    intro e he
    rw [hw.1 e (by rw [(mem_filter.mp he).2]; exact h), smul_zero]

/-- The dimension of the space at a vertex. -/
theorem finrank_star (a : A) :
    q * (univ.filter fun e => α e = a).card ≤ finrank ℝ (star α β x q a) + q * (q + 1) := by
  let L : (E → Fin q → ℝ) →ₗ[ℝ] ({e // α e ≠ a} → Fin q → ℝ) × (Fin (q + 1) → Fin q → ℝ) :=
    (LinearMap.pi fun e => LinearMap.proj e.val).prod
      (LinearMap.pi fun c => ∑ e, x (β e) ^ (c : ℕ) • LinearMap.proj e)
  have hker : LinearMap.ker L = star α β x q a := by
    ext w
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      refine ⟨fun e he => congrFun (congrArg Prod.fst h) ⟨e, he⟩, fun c hc => ?_⟩
      have := congrFun (congrArg Prod.snd h) ⟨c, by omega⟩
      simpa [L] using this
    · intro h
      apply Prod.ext
      · funext e
        exact h.1 e.val e.property
      · funext c
        have := h.2 c (by omega)
        simpa [L] using this
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range L)
  rw [hker] at h1
  simp only [finrank_prod, finrank_pi_fintype, finrank_self, sum_const, card_univ, smul_eq_mul, mul_one,
    Fintype.card_fin] at h1 h2
  have h3 : Fintype.card E = (univ.filter fun e => α e = a).card + Fintype.card {e // α e ≠ a} := by
    rw [Fintype.card_subtype, ← card_univ, ← card_filter_add_card_filter_not (fun e => α e = a)]
  rw [h3] at h1
  nlinarith

end CrossingLemma
