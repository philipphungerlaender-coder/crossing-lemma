import CrossingLemma.Star

/-! Rank of the whole form, and the form on families that are cycles. -/

noncomputable section
open Polynomial Finset Module
open scoped BigOperators Classical

namespace CrossingLemma

/-- A form that vanishes on `K × K` has rank at most twice the codimension of `K`. -/
theorem isotropic_rank {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (μ : W →ₗ[ℝ] Dual ℝ W) (K : Submodule ℝ W) (hK : ∀ k ∈ K, ∀ k' ∈ K, μ k k' = 0) :
    finrank ℝ (LinearMap.range μ) + 2 * finrank ℝ K ≤ 2 * finrank ℝ W := by
  have h1 := μ.finrank_range_add_finrank_ker
  have h2 := (μ.domRestrict K).finrank_range_add_finrank_ker
  have h3 : finrank ℝ (LinearMap.ker (μ.domRestrict K)) ≤ finrank ℝ (LinearMap.ker μ) := by
    let i : LinearMap.ker (μ.domRestrict K) →ₗ[ℝ] LinearMap.ker μ :=
      (K.subtype.comp (LinearMap.ker (μ.domRestrict K)).subtype).codRestrict _ (fun v => v.property)
    apply LinearMap.finrank_le_finrank_of_injective (f := i)
    intro v v' h
    have h' : (i v).val = (i v').val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  have h4 : LinearMap.range (μ.domRestrict K) ≤ K.dualAnnihilator := by
    rintro _ ⟨k, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro k' hk'
    exact hK k k.property k' hk'
  have h5 := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  have h6 := Submodule.finrank_mono h4
  omega

variable {E A B : Type*} [Fintype E] {α : E → A} {β : E → B} {x : B → ℝ} {J : E → E → ℝ} {q : ℕ}

/-- Families of polynomials on the second class with the moment conditions. -/
def moments (x : B → ℝ) (q : ℕ) [Fintype B] : Submodule ℝ (B → Fin q → ℝ) where
  carrier := {v | ∀ c ≤ q, ∑ b, x b ^ c • v b = 0}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro v v' hv hv' c hc
    simp only [Pi.add_apply, smul_add, sum_add_distrib, hv c hc, hv' c hc, add_zero]
  smul_mem' := by
    intro r v hv c hc
    simp only [Pi.smul_apply]
    simp_rw [smul_comm _ r]
    rw [← smul_sum, hv c hc, smul_zero]

theorem finrank_moments [Fintype B] (hx : Function.Injective x) (hq : q < Fintype.card B) :
    finrank ℝ (moments x q) + q * (q + 1) ≤ q * Fintype.card B := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset B)) (n := q + 1) (by
    rw [card_univ]; omega)
  let L : moments x q →ₗ[ℝ] ({b // b ∉ S} → Fin q → ℝ) :=
    (LinearMap.pi fun b => LinearMap.proj b.val).comp (moments x q).subtype
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : ∀ b, b ∉ S → v.val b = 0 := fun b hb => congrFun hv ⟨b, hb⟩
    have h1 := Order.small_family (q := q) (fun b : S => x b.val)
      (fun b b' h => Subtype.ext (hx h)) (fun b => pol q (v.val b.val)) (by
        intro c hc
        have h2 := congrArg (pol q) (v.property c hc)
        rw [map_zero, map_sum, ← Finset.sum_subset (Finset.subset_univ S) (by
          intro b _ hb
          rw [h0 b hb, smul_zero, map_zero]), ← Finset.sum_coe_sort] at h2
        rw [← h2]
        apply sum_congr rfl; intro b _
        rw [map_smul, smul_eq_C_mul]) (by rw [Fintype.card_coe, hS])
    apply Subtype.ext
    funext b
    by_cases hb : b ∈ S
    · exact pol_injective q (by rw [h1 ⟨b, hb⟩]; exact (map_zero _).symm)
    · exact h0 b hb
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [finrank_pi_fintype, finrank_self, sum_const, card_univ, smul_eq_mul, mul_one,
    Fintype.card_fin] at h1
  have h2 : Fintype.card {b // b ∉ S} + (q + 1) = Fintype.card B := by
    have := Fintype.card_subtype_compl (fun b => b ∈ S)
    rw [Fintype.card_coe, hS] at this
    have := Finset.card_le_univ S
    omega
  rw [← h2]
  nlinarith

theorem sum_four {ι κ : Type*} [Fintype ι] [Fintype κ] (F : E → E → ι → κ → ℝ) :
    ∑ e, ∑ f, ∑ i, ∑ j, F e f i j = ∑ i, ∑ j, ∑ e, ∑ f, F e f i j := by
  calc ∑ e, ∑ f, ∑ i, ∑ j, F e f i j = ∑ e, ∑ i, ∑ f, ∑ j, F e f i j :=
        sum_congr rfl fun e _ => sum_comm
    _ = ∑ i, ∑ e, ∑ f, ∑ j, F e f i j := sum_comm
    _ = ∑ i, ∑ e, ∑ j, ∑ f, F e f i j :=
        sum_congr rfl fun i _ => sum_congr rfl fun e _ => sum_comm
    _ = ∑ i, ∑ j, ∑ e, ∑ f, F e f i j := sum_congr rfl fun i _ => sum_comm

/-- The pairing hypothesis: `J` vanishes on pairs of cycles of the bipartite graph. -/
def Pairing (α : E → A) (β : E → B) (J : E → E → ℝ) : Prop :=
  ∀ z z' : E → ℝ, (∀ a, ∑ e with α e = a, z e = 0) → (∀ b, ∑ e with β e = b, z e = 0) →
    (∀ a, ∑ e with α e = a, z' e = 0) → (∀ b, ∑ e with β e = b, z' e = 0) →
    ∑ e, ∑ f, J e f * z e * z' f = 0

theorem form_cycle (hJ : Pairing α β J) (w w' : E → Fin q → ℝ) (hw : w ∈ total α β x q)
    (hw' : w' ∈ total α β x q) (hk : ∀ b, ∑ e with β e = b, w e = 0)
    (hk' : ∀ b, ∑ e with β e = b, w' e = 0) : form β x J q w w' = 0 := by
  have chain : ∀ v : E → Fin q → ℝ, v ∈ total α β x q → (∀ b, ∑ e with β e = b, v e = 0) →
      ∀ c ≤ q, ∀ i, (∀ a, ∑ e with α e = a, v e i * x (β e) ^ c = 0) ∧
        ∀ b, ∑ e with β e = b, v e i * x (β e) ^ c = 0 := by
    intro v hv hkv c hc i
    constructor
    · intro a
      have := congrFun (hv a c hc) i
      rw [Finset.sum_apply] at this
      rw [← Pi.zero_apply (M := fun _ => ℝ) i, ← this]
      apply sum_congr rfl; intro e _
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    · intro b
      have := congrFun (hkv b) i
      rw [Finset.sum_apply, Pi.zero_apply] at this
      have h2 : ∑ e with β e = b, v e i * x (β e) ^ c = (∑ e with β e = b, v e i) * x b ^ c := by
        rw [sum_mul]
        apply sum_congr rfl; intro e he
        rw [(mem_filter.mp he).2]
      rw [h2, this, zero_mul]
  have pair : ∀ c ≤ q, ∀ c' ≤ q, ∀ i j,
      ∑ e, ∑ f, J e f * (w e i * x (β e) ^ c) * (w' f j * x (β f) ^ c') = 0 := by
    intro c hc c' hc' i j
    exact hJ _ _ (chain w hw hk c hc i).1 (chain w hw hk c hc i).2 (chain w' hw' hk' c' hc' j).1
      (chain w' hw' hk' c' hc' j).2
  have h1 : form β x J q w w' = ∑ e, ∑ f, ∑ i : Fin q, ∑ j : Fin q,
      (J e f * (w e i * x (β e) ^ ((j : ℕ) + 1)) * (w' f j * x (β f) ^ (i : ℕ)) -
        J e f * (w e i * x (β e) ^ (j : ℕ)) * (w' f j * x (β f) ^ ((i : ℕ) + 1))) := by
    rw [form_apply]
    apply sum_congr rfl; intro e _
    apply sum_congr rfl; intro f _
    rw [ev_apply, ev_apply, sum_mul_sum, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    ring
  rw [h1, sum_four]
  apply sum_eq_zero; intro i _
  apply sum_eq_zero; intro j _
  simp only [sum_sub_distrib]
  rw [pair _ (by omega) _ (by omega), pair _ (by omega) _ (by omega), sub_zero]

end CrossingLemma
