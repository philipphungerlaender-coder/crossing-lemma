import OAI.Combinatorics.CompleteCrossing.CycleIdentity
import CrossingLemma.Corner

/-! Potentials of cycles at the vertices and at the corners of a graph with an intersection form. -/

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170

namespace CrossingLemma

variable {V E : Type}

/-- `e` is an edge at `v`. -/
def At (G : Graph V E) (v : V) (e : E) : Prop := G.src e = v ∨ G.dst e = v

variable [Fintype V] [Fintype E]

/-- Intersection numbers of the edges of a graph and linear orders of the edges at every vertex, such that the
pairing of any two cycles is zero. -/
structure Form (G : Graph V E) where
  I : E → E → ℝ
  order : ∀ v, LinearOrder (G.IncidentEdge v)
  indep : ∀ e f, I e f ≠ 0 → ∀ v, At G v e → ¬At G v f
  swap : ∀ e f, I f e = -I e f

variable {G : Graph V E}

/-- `1` if `f` comes before `e` at `v`. -/
def Form.low (F : Form G) (v : V) (e f : E) : ℝ :=
  if h : At G v e ∧ At G v f then if (F.order v).lt ⟨f, h.2⟩ ⟨e, h.1⟩ then 1 else 0 else 0

/-- The intersection matrix with the contributions of common endpoints. -/
def Form.J (F : Form G) (e f : E) : ℝ :=
  F.I e f + 1 / 2 * ∑ v, endpointSign G v e * endpointSign G v f * (F.low v f e - F.low v e f)

/-- The pairing hypothesis. -/
def Form.Pairs (F : Form G) : Prop :=
  ∀ z z' : E → ℝ, (∀ v, boundary G z v = 0) → (∀ v, boundary G z' v = 0) →
    ∑ e, ∑ f, F.J e f * z e * z' f = 0

omit [Fintype V] in
theorem boundary_eq (z : E → ℝ) (v : V) : boundary G z v = -∑ e, endpointSign G v e * z e := by
  unfold boundary
  rw [← sum_neg_distrib]
  apply sum_congr rfl; intro e _
  rw [endpointSign_eq_sub_indicators]; ring

/-- A generalized inverse of a linear map. -/
theorem exists_section {C D : Type*} [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
    (B : C →ₗ[ℝ] D) : ∃ g : D →ₗ[ℝ] C, ∀ c, B (g (B c)) = B c := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict (LinearMap.range_rangeRestrict B)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend s
  refine ⟨g, fun c => ?_⟩
  have h1 : g (B c) = s ⟨B c, ⟨c, rfl⟩⟩ := LinearMap.congr_fun hg ⟨B c, ⟨c, rfl⟩⟩
  rw [h1]
  have h2 := LinearMap.congr_fun hs ⟨B c, ⟨c, rfl⟩⟩
  exact congrArg Subtype.val h2

omit [Fintype V] in
/-- The pairing with a cycle is the difference of a potential. -/
theorem exists_potential (J : E → E → ℝ) (hJ : ∀ z z' : E → ℝ, (∀ v, boundary G z v = 0) →
    (∀ v, boundary G z' v = 0) → ∑ e, ∑ f, J e f * z e * z' f = 0) :
    ∃ ω : V → ((E → ℝ) →ₗ[ℝ] ℝ), ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) →
      ∑ f, J e f * z f = ω (G.dst e) z - ω (G.src e) z := by
  let B : (E → ℝ) →ₗ[ℝ] (V → ℝ) := boundaryLinear G
  have hB : ∀ z v, B z v = boundary G z v := fun _ _ => rfl
  obtain ⟨g, hg⟩ := exists_section B
  let ω : V → ((E → ℝ) →ₗ[ℝ] ℝ) := fun v => ∑ e, ∑ f, (J e f * g (Pi.single v 1) e) • LinearMap.proj f
  have hω : ∀ v z, ω v z = ∑ e, ∑ f, J e f * g (Pi.single v 1) e * z f := by
    intro v z
    simp only [ω, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine ⟨ω, fun e z hz => ?_⟩
  have h1 : B (Pi.single e 1) = Pi.single (G.dst e) 1 - Pi.single (G.src e) 1 := by
    funext v
    rw [hB]
    unfold boundary
    rw [sum_eq_single e]
    · simp only [Pi.single_eq_same, one_mul, Pi.sub_apply, Pi.single_apply, eq_comm]
    · intro f _ hf; rw [Pi.single_eq_of_ne hf, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have h2 := hJ (Pi.single e 1 - g (B (Pi.single e 1))) z (by
    intro v
    rw [← hB, map_sub, hg, sub_self]; rfl) hz
  have h3 : ∑ e', ∑ f, J e' f * (Pi.single e 1 - g (B (Pi.single e 1)) : E → ℝ) e' * z f =
      ∑ f, J e f * z f - (ω (G.dst e) z - ω (G.src e) z) := by
    rw [hω, hω, h1, map_sub, ← sum_sub_distrib]
    have h4 : ∑ e', ∑ f, J e' f * (Pi.single e 1 : E → ℝ) e' * z f = ∑ f, J e f * z f := by
      rw [sum_eq_single e]
      · simp
      · intro e' _ he'; simp [Pi.single_eq_of_ne he']
      · intro h; exact absurd (mem_univ _) h
    rw [← h4, ← sum_sub_distrib]
    apply sum_congr rfl; intro e' _
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro f _
    simp only [Pi.sub_apply]
    ring
  rw [h3] at h2
  linarith

/-- The potential at the corner before the edge `e` at `v`. -/
def Form.bef (F : Form G) (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (v : V) (e : E) (z : E → ℝ) : ℝ :=
  ω v z - ∑ f, F.low v e f * (endpointSign G v f * z f)

/-- The potential at the corner after the edge `e` at `v`. -/
def Form.aft (F : Form G) (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (v : V) (e : E) (z : E → ℝ) : ℝ :=
  F.bef ω v e z - endpointSign G v e * z e

omit [Fintype V] [Fintype E] in
theorem Form.low_add (F : Form G) {v : V} {e f : E} (he : At G v e) (hf : At G v f) :
    F.low v f e + F.low v e f + (if f = e then 1 else 0) = 1 := by
  unfold Form.low
  rw [dite_eq_left (show At G v f ∧ At G v e from ⟨hf, he⟩), dite_eq_left (show At G v e ∧ At G v f from ⟨he, hf⟩)]
  let _ := F.order v
  rcases lt_trichotomy (⟨e, he⟩ : G.IncidentEdge v) ⟨f, hf⟩ with h | h | h
  · have h1 : f ≠ e := by rintro rfl; exact lt_irrefl _ h
    have h2 : ¬(F.order v).lt ⟨f, hf⟩ ⟨e, he⟩ := not_lt.mpr h.le
    rw [ite_eq_left (show (F.order v).lt ⟨e, he⟩ ⟨f, hf⟩ from h), ite_eq_right h2, ite_eq_right h1]; norm_num
  · have h1 : f = e := (congrArg Subtype.val h).symm
    subst h1
    have h2 : ¬(F.order v).lt ⟨f, hf⟩ ⟨f, he⟩ := lt_irrefl (⟨f, hf⟩ : G.IncidentEdge v)
    rw [ite_eq_right h2, ite_eq_left rfl]; norm_num
  · have h1 : f ≠ e := by rintro rfl; exact lt_irrefl _ h
    have h2 : ¬(F.order v).lt ⟨e, he⟩ ⟨f, hf⟩ := not_lt.mpr h.le
    rw [ite_eq_left (show (F.order v).lt ⟨f, hf⟩ ⟨e, he⟩ from h), ite_eq_right h2, ite_eq_right h1]; norm_num

omit [Fintype V] in
theorem Form.local_sum (F : Form G) {v : V} {e : E} (he : At G v e) (z : E → ℝ) (hz : boundary G z v = 0) :
    ∑ f, endpointSign G v f * (F.low v f e - F.low v e f) * z f =
      -2 * ∑ f, F.low v e f * (endpointSign G v f * z f) - endpointSign G v e * z e := by
  have h1 : ∑ f, endpointSign G v f * z f = 0 := by
    have := boundary_eq (G := G) z v
    rw [hz] at this; linarith
  have h2 : ∀ f, endpointSign G v f * (F.low v f e - F.low v e f) * z f =
      endpointSign G v f * z f - 2 * (F.low v e f * (endpointSign G v f * z f)) -
        (if f = e then endpointSign G v f * z f else 0) := by
    intro f
    by_cases hf : At G v f
    · have h3 := F.low_add he hf
      split_ifs at h3 ⊢ with h4
      · linear_combination (endpointSign G v f * z f) * h3
      · linear_combination (endpointSign G v f * z f) * h3
    · have h3 : endpointSign G v f = 0 := endpointSign_eq_zero G v f hf
      rw [h3]; simp
  simp_rw [h2]
  rw [sum_sub_distrib, sum_sub_distrib, h1, ← mul_sum, sum_ite_eq' univ e, ite_eq_left (mem_univ _)]
  ring

omit [Fintype V] [Fintype E] in
theorem endpointSign_src (e : E) : endpointSign G (G.src e) e = 1 := by simp [endpointSign]

omit [Fintype V] [Fintype E] in
theorem endpointSign_dst (e : E) : endpointSign G (G.dst e) e = -1 := by
  simp [endpointSign, G.loopless e]

/-- Going along an edge the potential changes by the intersections with the other edges. -/
theorem Form.edge_step (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    (e : E) (z : E → ℝ) (hz : ∀ v, boundary G z v = 0) :
    ∑ f, F.I e f * z f = F.aft ω (G.dst e) e z - F.bef ω (G.src e) e z := by
  have h1 := hω e z hz
  have h2 : ∑ f, F.J e f * z f = ∑ f, F.I e f * z f + 1 / 2 * ∑ v, endpointSign G v e *
      ∑ f, endpointSign G v f * (F.low v f e - F.low v e f) * z f := by
    simp only [Form.J, add_mul, sum_add_distrib]
    congr 1
    simp_rw [mul_assoc, ← mul_sum]
    congr 1
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    apply sum_congr rfl; intro f _
    ring
  have h3 : ∑ v, endpointSign G v e * ∑ f, endpointSign G v f * (F.low v f e - F.low v e f) * z f =
      (∑ f, endpointSign G (G.src e) f * (F.low (G.src e) f e - F.low (G.src e) e f) * z f) -
      (∑ f, endpointSign G (G.dst e) f * (F.low (G.dst e) f e - F.low (G.dst e) e f) * z f) :=
    sum_endpointSign (graph := G) e _
  rw [h2, h3, F.local_sum (Or.inl rfl) z (hz _), F.local_sum (Or.inr rfl) z (hz _), endpointSign_src,
    endpointSign_dst] at h1
  unfold Form.aft Form.bef
  rw [endpointSign_dst]
  linarith

/-- If the intersections cancel, the corners on the same side of an edge have the same potential. -/
theorem Form.edge_step_zero (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    (e : E) (z : E → ℝ) (hz : ∀ v, boundary G z v = 0) (h : ∑ f, F.I e f * z f = 0) :
    F.bef ω (G.src e) e z = F.aft ω (G.dst e) e z ∧ F.bef ω (G.dst e) e z = F.aft ω (G.src e) e z := by
  have h1 := F.edge_step hω e z hz
  rw [h] at h1
  refine ⟨by linarith, ?_⟩
  have h2 : F.aft ω (G.dst e) e z = F.bef ω (G.dst e) e z + z e := by
    unfold Form.aft; rw [endpointSign_dst]; ring
  have h3 : F.aft ω (G.src e) e z = F.bef ω (G.src e) e z - z e := by
    unfold Form.aft; rw [endpointSign_src]; ring
  rw [h3]; linarith

end CrossingLemma
