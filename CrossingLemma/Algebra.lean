import CrossingLemma.Rank
import CrossingLemma.Subspace

/-! The algebraic part of the crossing inequality for bipartite graphs. -/

noncomputable section
open Polynomial Finset Module
open scoped BigOperators Classical

namespace CrossingLemma

variable {E A B : Type*} [Fintype E] {α : E → A} {β : E → B} {x : B → ℝ} {J : E → E → ℝ} {q : ℕ}

/-- The entries that count for the pair of vertices `a`, `b`. -/
def block (α : E → A) (β : E → B) (J : E → E → ℝ) (a b : A) : Finset (E × E) :=
  univ.filter fun ef => (α ef.1 = a ∧ α ef.2 = b) ∧ β ef.1 ≠ β ef.2 ∧ J ef.1 ef.2 ≠ 0

/-- All entries that count. -/
def offDiagonal (α : E → A) (β : E → B) (J : E → E → ℝ) : Finset (E × E) :=
  univ.filter fun ef => α ef.1 ≠ α ef.2 ∧ β ef.1 ≠ β ef.2 ∧ J ef.1 ef.2 ≠ 0

variable (α β x J q) in
/-- The form as a map to the dual of the space of all admissible families. -/
def dualMap : (E → Fin q → ℝ) →ₗ[ℝ] Dual ℝ (total α β x q) :=
  (total α β x q).dualRestrict.comp (form β x J q)

theorem dualMap_apply (w : E → Fin q → ℝ) (w' : total α β x q) :
    dualMap α β x J q w w' = form β x J q w w'.val := rfl

variable (α β x q) in
/-- Functionals that vanish on the families at `a`. -/
def vanish (a : A) : Submodule ℝ (Dual ℝ (total α β x q)) where
  carrier := {φ | ∀ w : total α β x q, w.val ∈ star α β x q a → φ w = 0}
  zero_mem' := by intro w _; rfl
  add_mem' := by
    intro φ ψ hφ hψ w hw
    rw [LinearMap.add_apply, hφ w hw, hψ w hw, add_zero]
  smul_mem' := by
    intro c φ hφ w hw
    rw [LinearMap.smul_apply, hφ w hw, smul_zero]

theorem sum_fibers {M ι κ : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M] (g : ι → κ) (F : ι → M) :
    ∑ k, ∑ i with g i = k, F i = ∑ i, F i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

theorem card_offDiagonal [Fintype A] :
    (offDiagonal α β J).card = ∑ a, ∑ b ∈ univ.erase a, (block α β J a b).card := by
  rw [card_eq_sum_card_fiberwise (f := fun ef : E × E => α ef.1) (t := univ) (fun e _ => mem_univ _)]
  apply sum_congr rfl; intro a _
  rw [card_eq_sum_card_fiberwise (f := fun ef : E × E => α ef.2) (t := univ.erase a) (by
    intro ef hef
    simp only [offDiagonal, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hef
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact fun h => hef.1.1 (hef.2.trans h.symm))]
  apply sum_congr rfl; intro b hb
  congr 1
  ext ef
  simp only [offDiagonal, block, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4⟩; exact ⟨⟨h3, h4⟩, h2⟩
  · rintro ⟨⟨h3, h4⟩, h2⟩
    refine ⟨⟨⟨?_, h2⟩, h3⟩, h4⟩
    rw [h3, h4]; exact (mem_erase.mp hb).1.symm

/-- The rank of the whole form. -/
theorem rank_total [Fintype A] [Fintype B] (hx : Function.Injective x) (hq : q < Fintype.card B)
    (hJ : Pairing α β J) :
    finrank ℝ ((total α β x q).map (dualMap α β x J q)) + 2 * (q * (q + 1)) ≤ 2 * (q * Fintype.card B) := by
  let σ : total α β x q →ₗ[ℝ] (B → Fin q → ℝ) :=
    (LinearMap.pi fun b => ∑ e with β e = b, LinearMap.proj e).comp (total α β x q).subtype
  have hσ : ∀ w b, σ w b = ∑ e with β e = b, w.val e := by
    intro w b
    simp [σ]
  let μ : total α β x q →ₗ[ℝ] Dual ℝ (total α β x q) := (dualMap α β x J q).comp (total α β x q).subtype
  have h1 := isotropic_rank μ (LinearMap.ker σ) (by
    intro k hk k' hk'
    exact form_cycle hJ k.val k'.val k.property k'.property
      (fun b => by rw [← hσ, LinearMap.mem_ker.mp hk]; rfl)
      (fun b => by rw [← hσ, LinearMap.mem_ker.mp hk']; rfl))
  have h2 := σ.finrank_range_add_finrank_ker
  have h3 : LinearMap.range σ ≤ moments x q := by
    rintro _ ⟨w, rfl⟩ c hc
    have h4 : ∀ b, x b ^ c • σ w b = ∑ e with β e = b, x (β e) ^ c • w.val e := by
      intro b
      rw [hσ, smul_sum]
      apply sum_congr rfl; intro e he
      rw [(mem_filter.mp he).2]
    simp_rw [h4]
    rw [sum_fibers, ← sum_fibers α]
    exact sum_eq_zero fun a _ => w.property a c hc
  have h4 := Submodule.finrank_mono h3
  have h5 := finrank_moments (q := q) hx hq
  have h6 : (total α β x q).map (dualMap α β x J q) = LinearMap.range μ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h7 : finrank ℝ ((total α β x q).map (dualMap α β x J q)) = finrank ℝ (LinearMap.range μ) := by rw [h6]
  omega

/-- Two different vertices: the rank of the block is at most the number of its nonzero entries. -/
theorem finrank_block (a b : A)
    (hinj : ∀ w ∈ star α β x q a, (∀ w' ∈ star α β x q a, form β x J q w w' = 0) → w = 0) :
    finrank ℝ (star α β x q a) ≤
      finrank ℝ ↥((star α β x q a).map (dualMap α β x J q) ⊓ vanish α β x q b) + (block α β J a b).card := by
  let φ := (dualMap α β x J q).domRestrict (star α β x q a)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    apply hinj w.val w.property
    intro w' hw'
    have := LinearMap.congr_fun hw ⟨w', star_le_total a hw'⟩
    exact this
  let L : star α β x q a →ₗ[ℝ] (block α β J a b → ℝ) :=
    (LinearMap.pi fun ef => (ev q (x (β ef.val.2))).comp (LinearMap.proj ef.val.1)).comp
      (star α β x q a).subtype
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_pi, Fintype.card_coe] at h2
  have h3 : (LinearMap.ker L).map φ ≤ (star α β x q a).map (dualMap α β x J q) ⊓ vanish α β x q b := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨w.val, w.property, rfl⟩, ?_⟩
    intro w' hw'
    change form β x J q w.val w'.val = 0
    rw [form_apply]
    apply sum_eq_zero; intro e _
    apply sum_eq_zero; intro f _
    by_cases he : α e = a
    · by_cases hf : α f = b
      · by_cases hef : β e = β f
        · rw [hef, sub_self, mul_zero, zero_mul]
        · by_cases hj : J e f = 0
          · rw [hj, zero_mul, zero_mul]
          · have := congrFun (LinearMap.mem_ker.mp hw) ⟨(e, f), by simp [block, he, hf, hef, hj]⟩
            have h4 : ev q (x (β f)) (w.val e) = 0 := this
            rw [h4, zero_mul, mul_zero]
      · rw [hw'.1 f hf, map_zero, mul_zero, mul_zero]
    · rw [w.property.1 e he, map_zero, zero_mul, mul_zero]
  have h4 := Submodule.finrank_mono h3
  have h5 := (Submodule.equivMapOfInjective φ hφ (LinearMap.ker L)).finrank_eq
  omega

theorem finrank_map_star (a : A)
    (hinj : ∀ w ∈ star α β x q a, (∀ w' ∈ star α β x q a, form β x J q w w' = 0) → w = 0) :
    finrank ℝ ((star α β x q a).map (dualMap α β x J q)) = finrank ℝ (star α β x q a) := by
  let φ := (dualMap α β x J q).domRestrict (star α β x q a)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    apply hinj w.val w.property
    intro w' hw'
    have := LinearMap.congr_fun hw ⟨w', star_le_total a hw'⟩
    exact this
  rw [← LinearMap.finrank_range_of_inj hφ, LinearMap.range_domRestrict]

/-- The algebraic bound. -/
theorem algebraic_bound [Fintype A] [Fintype B] (hx : Function.Injective x)
    (hβ : ∀ e f, α e = α f → β e = β f → e = f) (r : ∀ a, LinearOrder {e // α e = a})
    (hr : ∀ a, ∀ e f : {e // α e = a}, J e f = halfSign (r a) e f) (hJ : Pairing α β J) (p : ℕ)
    (hq : q < Fintype.card B) :
    2 * (p * q * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B +
      (p + 1) * (q + 1))) ≤ ((offDiagonal α β J).card : ℤ) := by
  have hinj : ∀ a, ∀ w ∈ star α β x q a, (∀ w' ∈ star α β x q a, form β x J q w w' = 0) → w = 0 :=
    fun a w hw h => star_nondegenerate hx hβ a (r a) (hr a) w hw h
  let U : A → Submodule ℝ (Dual ℝ (total α β x q)) := fun a => (star α β x q a).map (dualMap α β x J q)
  have key := subspace_inequality_in ((total α β x q).map (dualMap α β x J q)) U (vanish α β x q)
    (fun a => Submodule.map_mono (star_le_total a)) (by
      intro a
      rw [Submodule.disjoint_def]
      rintro _ ⟨w, hw, rfl⟩ h
      rw [hinj a w hw (fun w' hw' => h ⟨w', star_le_total a hw'⟩ hw'), map_zero]) p
  have hU : ∀ a, finrank ℝ (U a) = finrank ℝ (star α β x q a) := fun a => finrank_map_star a (hinj a)
  simp only [hU] at key
  have hT := rank_total (α := α) (β := β) hx hq hJ
  have hE : (Fintype.card E : ℤ) = ∑ a, ((univ.filter fun e => α e = a).card : ℤ) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := α) (t := univ) (fun e _ => mem_univ _)]
    push_cast; rfl
  have hC : ((offDiagonal α β J).card : ℤ) = ∑ a, ∑ b ∈ univ.erase a, ((block α β J a b).card : ℤ) := by
    rw [card_offDiagonal]; push_cast; rfl
  have h1 : ∀ a, (((Fintype.card A : ℤ) - 1) * finrank ℝ (star α β x q a) -
      ∑ b ∈ univ.erase a, ((block α β J a b).card : ℤ)) ≤
      ∑ b, (finrank ℝ ↥(U a ⊓ vanish α β x q b) : ℤ) := by
    intro a
    have h2 : ∑ b ∈ univ.erase a, ((finrank ℝ (star α β x q a) : ℤ) - ((block α β J a b).card : ℤ)) ≤
        ∑ b ∈ univ.erase a, (finrank ℝ ↥(U a ⊓ vanish α β x q b) : ℤ) := by
      apply sum_le_sum; intro b _
      have := finrank_block a b (hinj a)
      have h3 : ((finrank ℝ (star α β x q a) : ℤ)) ≤
        (finrank ℝ ↥(U a ⊓ vanish α β x q b) : ℤ) + ((block α β J a b).card : ℤ) := by exact_mod_cast this
      linarith
    have h3 : ∑ b ∈ univ.erase a, (finrank ℝ ↥(U a ⊓ vanish α β x q b) : ℤ) ≤
        ∑ b, (finrank ℝ ↥(U a ⊓ vanish α β x q b) : ℤ) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul] at h2
    have h4 : ((Fintype.card A - 1 : ℕ) : ℤ) = (Fintype.card A : ℤ) - 1 := by
      have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    rw [h4] at h2
    linarith
  have h2 := sum_le_sum (s := univ) (fun a _ => h1 a)
  rw [sum_sub_distrib, ← mul_sum, ← hC] at h2
  have h3 : ∀ a, (q : ℤ) * ((univ.filter fun e => α e = a).card : ℤ) ≤
      (finrank ℝ (star α β x q a) : ℤ) + q * (q + 1) := by
    intro a
    exact_mod_cast finrank_star (α := α) (β := β) (x := x) (q := q) a
  have h4 := sum_le_sum (s := univ) (fun a _ => h3 a)
  rw [← mul_sum, ← hE, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h4
  have h5 : (finrank ℝ ((total α β x q).map (dualMap α β x J q)) : ℤ) + 2 * (q * (q + 1)) ≤
      2 * (q * Fintype.card B) := by exact_mod_cast hT
  set Δ : ℤ := ∑ a, (finrank ℝ (star α β x q a) : ℤ) with hΔ
  set t : ℤ := (finrank ℝ ((total α β x q).map (dualMap α β x J q)) : ℤ) with ht
  set c : ℤ := ((offDiagonal α β J).card : ℤ) with hc
  have h6 : 2 * (p : ℤ) * Δ ≤ c + p * (p + 1) * t := by linarith
  have h7 : (p : ℤ) * (p + 1) * t ≤ p * (p + 1) * (2 * (q * Fintype.card B) - 2 * (q * (q + 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h8 : 2 * (p : ℤ) * ((q : ℤ) * Fintype.card E) ≤ 2 * p * (Δ + Fintype.card A * (q * (q + 1))) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith

end CrossingLemma
