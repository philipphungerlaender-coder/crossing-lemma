import OAI.Combinatorics.CompleteCrossing.CycleIdentity
import OAI.Combinatorics.CompleteCrossing.Normalization
import CrossingLemma.Algebra

/-! The crossing inequality for the edges of an arbitrary graph that cross a cut. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

variable {V E : Type} [Fintype E]

/-- The edges with exactly one endpoint in `S`. -/
def cutEdges (G : Graph V E) (S : Finset V) : Finset E :=
  univ.filter fun e => ¬(G.src e ∈ S ↔ G.dst e ∈ S)

variable {G : Graph V E} {S : Finset V}

theorem mem_cutEdges (e : E) : e ∈ cutEdges G S ↔ ¬(G.src e ∈ S ↔ G.dst e ∈ S) := by
  simp [cutEdges]

/-- The endpoint in `S`. -/
def inner (e : cutEdges G S) : {v // v ∈ S} :=
  if h : G.src e.val ∈ S then ⟨G.src e.val, h⟩
  else ⟨G.dst e.val, by have := (mem_cutEdges e.val).mp e.property; tauto⟩

/-- The endpoint outside `S`. -/
def outer (e : cutEdges G S) : {v // v ∉ S} :=
  if h : G.src e.val ∈ S then ⟨G.dst e.val, by have := (mem_cutEdges e.val).mp e.property; tauto⟩
  else ⟨G.src e.val, h⟩

/-- `1` if the edge points out of `S`, and `-1` otherwise. -/
def sgn (e : cutEdges G S) : ℝ := if G.src e.val ∈ S then 1 else -1

theorem ends (e : cutEdges G S) :
    (G.src e.val = (inner e).val ∧ G.dst e.val = (outer e).val ∧ sgn e = 1) ∨
      (G.dst e.val = (inner e).val ∧ G.src e.val = (outer e).val ∧ sgn e = -1) := by
  unfold inner outer sgn
  by_cases h : G.src e.val ∈ S
  · left; simp [h]
  · right; simp [h]

theorem sgn_sq (e : cutEdges G S) : sgn e * sgn e = 1 := by
  rcases ends e with h | h <;> rw [h.2.2] <;> norm_num

theorem ends_injective (e f : cutEdges G S) (h1 : inner e = inner f) (h2 : outer e = outer f) : e = f := by
  apply Subtype.ext
  apply G.simple
  rcases ends e with he | he <;> rcases ends f with hf | hf
  · left; exact ⟨he.1.trans ((congrArg Subtype.val h1).trans hf.1.symm),
      he.2.1.trans ((congrArg Subtype.val h2).trans hf.2.1.symm)⟩
  · right; exact ⟨he.1.trans ((congrArg Subtype.val h1).trans hf.1.symm),
      he.2.1.trans ((congrArg Subtype.val h2).trans hf.2.1.symm)⟩
  · right; exact ⟨he.2.1.trans ((congrArg Subtype.val h2).trans hf.2.1.symm),
      he.1.trans ((congrArg Subtype.val h1).trans hf.1.symm)⟩
  · left; exact ⟨he.2.1.trans ((congrArg Subtype.val h2).trans hf.2.1.symm),
      he.1.trans ((congrArg Subtype.val h1).trans hf.1.symm)⟩

theorem inner_incident (e : cutEdges G S) :
    G.src e.val = (inner e).val ∨ G.dst e.val = (inner e).val := by
  rcases ends e with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem outer_incident (e : cutEdges G S) :
    G.src e.val = (outer e).val ∨ G.dst e.val = (outer e).val := by
  rcases ends e with h | h
  · exact Or.inr h.2.1
  · exact Or.inl h.2.1

/-- An endpoint of a cut edge is its inner or its outer endpoint. -/
theorem incident_cases (e : cutEdges G S) (v : V) (h : G.src e.val = v ∨ G.dst e.val = v) :
    v = (inner e).val ∨ v = (outer e).val := by
  rcases ends e with he | he <;> rcases h with h | h
  · left; rw [← h, he.1]
  · right; rw [← h, he.2.1]
  · right; rw [← h, he.2.1]
  · left; rw [← h, he.1]

theorem endpointSign_inner (e : cutEdges G S) : endpointSign G (inner e).val e.val = sgn e := by
  unfold endpointSign
  rcases ends e with h | h
  · rw [ite_eq_left h.1, h.2.2]
  · have h1 : G.src e.val ≠ (inner e).val := by
      rw [h.2.1]; intro h2
      exact (outer e).property (h2 ▸ (inner e).property)
    rw [ite_eq_right h1, ite_eq_left h.1, h.2.2]

theorem sum_cut {M : Type*} [AddCommMonoid M] (F : E → M) (hF : ∀ e, e ∉ cutEdges G S → F e = 0) :
    ∑ e, F e = ∑ e : cutEdges G S, F e.val := by
  rw [← Finset.sum_subset (subset_univ (cutEdges G S)) (fun e _ he => hF e he), ← Finset.sum_coe_sort]

/-- A chain on the cut edges, as a chain of the graph. -/
def extend (z : cutEdges G S → ℝ) (e : E) : ℝ :=
  if h : e ∈ cutEdges G S then sgn ⟨e, h⟩ * z ⟨e, h⟩ else 0

theorem extend_val (z : cutEdges G S → ℝ) (e : cutEdges G S) : extend z e.val = sgn e * z e :=
  dite_eq_left e.property

theorem extend_zero (z : cutEdges G S → ℝ) (e : E) (he : e ∉ cutEdges G S) : extend z e = 0 :=
  dite_eq_right he

theorem boundary_extend (z : cutEdges G S → ℝ) (h1 : ∀ a, ∑ e with inner e = a, z e = 0)
    (h2 : ∀ b, ∑ e with outer e = b, z e = 0) (v : V) : boundary G (extend z) v = 0 := by
  unfold boundary
  rw [sum_cut (G := G) (S := S) _ (fun e he => by rw [extend_zero z e he, zero_mul])]
  by_cases hv : v ∈ S
  · have h3 : ∀ e : cutEdges G S, extend z e.val *
        ((if G.dst e.val = v then 1 else 0) - (if G.src e.val = v then 1 else 0)) =
        -(if inner e = ⟨v, hv⟩ then z e else 0) := by
      intro e
      rw [extend_val]
      have h4 : (outer e).val ≠ v := fun h => (outer e).property (h ▸ hv)
      have h5 : (inner e = ⟨v, hv⟩) ↔ (inner e).val = v := Subtype.ext_iff
      rcases ends e with h | h
      · rw [h.1, h.2.1, h.2.2, ite_eq_right h4]
        simp only [h5]
        split_ifs <;> ring
      · rw [h.1, h.2.1, h.2.2, ite_eq_right h4]
        simp only [h5]
        split_ifs <;> ring
    rw [sum_congr rfl (fun e _ => h3 e), sum_neg_distrib, ← sum_filter, h1, neg_zero]
  · have h3 : ∀ e : cutEdges G S, extend z e.val *
        ((if G.dst e.val = v then 1 else 0) - (if G.src e.val = v then 1 else 0)) =
        (if outer e = ⟨v, hv⟩ then z e else 0) := by
      intro e
      rw [extend_val]
      have h4 : (inner e).val ≠ v := fun h => hv (h ▸ (inner e).property)
      have h5 : (outer e = ⟨v, hv⟩) ↔ (outer e).val = v := Subtype.ext_iff
      rcases ends e with h | h
      · rw [h.1, h.2.1, h.2.2, ite_eq_right h4]
        simp only [h5]
        split_ifs <;> ring
      · rw [h.1, h.2.1, h.2.2, ite_eq_right h4]
        simp only [h5]
        split_ifs <;> ring
    rw [sum_congr rfl (fun e _ => h3 e), ← sum_filter, h2]

variable [Fintype V] {N : NormalizedDrawing G}

/-- The signed intersections of the cut edges, all oriented from `S` to its complement. -/
def matrix (O : SpokeOrders N) (S : Finset V) (e f : cutEdges G S) : ℝ :=
  sgn e * sgn f * cycleIntersection O e.val f.val

omit [Fintype V] in
/-- The edges at a vertex of `S`, as incident edges. -/
def toIncident (v : {v // v ∈ S}) (e : {e : cutEdges G S // inner e = v}) : G.IncidentEdge v.val :=
  ⟨e.val.val, by have := inner_incident e.val; rwa [e.property] at this⟩

omit [Fintype V] in
theorem toIncident_injective (v : {v // v ∈ S}) :
    Function.Injective (toIncident (G := G) v) := by
  intro e f h
  exact Subtype.ext (Subtype.ext (congrArg (fun i : G.IncidentEdge v.val => i.val) h))

/-- The order of the cut edges at a vertex of `S`. -/
@[instance_reducible]
def order (O : SpokeOrders N) (v : {v // v ∈ S}) : LinearOrder {e : cutEdges G S // inner e = v} :=
  letI := O.order v.val
  LinearOrder.lift' (toIncident v) (toIncident_injective v)

theorem matrix_local (O : SpokeOrders N) (v : {v // v ∈ S}) (e f : {e : cutEdges G S // inner e = v}) :
    matrix O S e.val f.val = halfSign (order O v) e f := by
  have he : G.src e.val.val = v.val ∨ G.dst e.val.val = v.val := (toIncident v e).property
  have hf : G.src f.val.val = v.val ∨ G.dst f.val.val = v.val := (toIncident v f).property
  have hcomp : spokeComparison O v.val e.val.val f.val.val = 2 * halfSign (order O v) e f := by
    unfold spokeComparison halfSign
    rw [dite_eq_left he, dite_eq_left hf]
    change (if (O.order v.val).lt (toIncident v e) (toIncident v f) then (1 : ℝ) else
      if (O.order v.val).lt (toIncident v f) (toIncident v e) then -1 else 0) =
      2 * (if (O.order v.val).lt (toIncident v e) (toIncident v f) then 1 / 2 else
      if (O.order v.val).lt (toIncident v f) (toIncident v e) then -(1 / 2) else 0)
    split_ifs <;> norm_num
  by_cases hef : e.val.val = f.val.val
  · have h1 : e = f := Subtype.ext (Subtype.ext hef)
    subst h1
    have h0 : halfSign (order O v) e e = 0 := by
      unfold halfSign
      have h2 : ¬(order O v).lt e e := @lt_irrefl _ (order O v).toPreorder e
      rw [ite_eq_right h2, ite_eq_right h2]
    have h3 : ∀ w, spokeComparison O w e.val.val e.val.val = 0 := by
      intro w
      unfold spokeComparison
      split_ifs with h4 h5
      · exact absurd h5 (@lt_irrefl _ (O.order w).toPreorder _)
      · rfl
      · rfl
    have h4 : interiorIntersection N e.val.val e.val.val = 0 := by simp [interiorIntersection]
    rw [h0]
    simp only [matrix, cycleIntersection, h3, h4, mul_zero, sum_const_zero, add_zero]
  · unfold matrix
    rw [cycleIntersection_incident N O _ _ hef v.val he hf, hcomp]
    have h1 := endpointSign_inner e.val
    have h2 := endpointSign_inner f.val
    rw [e.property] at h1
    rw [f.property] at h2
    rw [h1, h2]
    linear_combination (halfSign (order O v) e f) * (sgn f.val * sgn f.val * sgn_sq e.val + sgn_sq f.val)

theorem matrix_pairing (O : SpokeOrders N) : Pairing (inner (G := G) (S := S)) outer (matrix O S) := by
  intro z z' h1 h2 h1' h2'
  have h := cycle_pairing G N O (extend z) (extend z')
    (boundary_extend z (fun a => by convert h1 a) (fun b => by convert h2 b))
    (boundary_extend z' (fun a => by convert h1' a) (fun b => by convert h2' b))
  unfold edgePairing at h
  rw [sum_cut (G := G) (S := S) _ (fun e he => by
    apply sum_eq_zero; intro f _; rw [extend_zero z e he, zero_mul, zero_mul])] at h
  rw [← h]
  apply sum_congr rfl; intro e _
  rw [sum_cut (G := G) (S := S) _ (fun f hf => by rw [extend_zero z' f hf, mul_zero, zero_mul])]
  apply sum_congr rfl; intro f _
  rw [extend_val, extend_val, matrix]
  ring

theorem matrix_ne_zero (O : SpokeOrders N) (e f : cutEdges G S) (h1 : inner e ≠ inner f)
    (h2 : outer e ≠ outer f) (h : matrix O S e f ≠ 0) :
    1 ≤ (pairCrossings N.toAdmissibleDrawing e.val f.val).card := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  apply interiorIntersection_ne_zero_crossing
  intro h0
  apply h
  have h3 : ∀ v, endpointSign G v e.val * endpointSign G v f.val = 0 := by
    intro v
    by_cases he : G.src e.val = v ∨ G.dst e.val = v
    · by_cases hf : G.src f.val = v ∨ G.dst f.val = v
      · exfalso
        rcases incident_cases e v he with he' | he' <;> rcases incident_cases f v hf with hf' | hf'
        · exact h1 (Subtype.ext (he'.symm.trans hf'))
        · exact (outer f).property (by rw [← hf', he']; exact (inner e).property)
        · exact (outer e).property (by rw [← he', hf']; exact (inner f).property)
        · exact h2 (Subtype.ext (he'.symm.trans hf'))
      · rw [endpointSign_eq_zero G v f.val hf, mul_zero]
    · rw [endpointSign_eq_zero G v e.val he, zero_mul]
  simp only [matrix, cycleIntersection, h0, h3, zero_mul, sum_const_zero, mul_zero, add_zero]

theorem card_offDiagonal_le (O : SpokeOrders N) :
    (offDiagonal (inner (G := G) (S := S)) outer (matrix O S)).card ≤
      ∑ e ∈ cutEdges G S, ∑ f ∈ cutEdges G S, (pairCrossings N.toAdmissibleDrawing e f).card := by
  rw [offDiagonal, card_filter, Fintype.sum_prod_type, ← Finset.sum_coe_sort (cutEdges G S)]
  apply sum_le_sum; intro e _
  rw [← Finset.sum_coe_sort (cutEdges G S)]
  apply sum_le_sum; intro f _
  split_ifs with h
  · exact matrix_ne_zero O e f h.1 h.2.1 h.2.2
  · exact Nat.zero_le _

theorem cut_crossings_right (N : NormalizedDrawing G) (S : Finset V) (p q : ℕ) (hq : q < Sᶜ.card) :
    2 * (p * q * (((cutEdges G S).card : ℤ) - (q + 1) * S.card - (p + 1) * Sᶜ.card + (p + 1) * (q + 1))) ≤
      ∑ e ∈ cutEdges G S, ∑ f ∈ cutEdges G S, ((pairCrossings N.toAdmissibleDrawing e f).card : ℤ) := by
  obtain ⟨O⟩ := spoke_orders_exist G N
  have hB : Fintype.card {v // v ∉ S} = Sᶜ.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v; simp
  let x : {v // v ∉ S} → ℝ := fun b => ((Fintype.equivFin {v // v ∉ S} b : ℕ) : ℝ)
  have hx : Function.Injective x := by
    intro b b' h
    exact (Fintype.equivFin {v // v ∉ S}).injective (Fin.ext (Nat.cast_injective h))
  have h := algebraic_bound (α := inner (G := G) (S := S)) (β := outer) (J := matrix O S) (q := q) hx
    ends_injective (order O) (matrix_local O) (matrix_pairing O) p (by rw [hB]; exact hq)
  rw [hB, Fintype.card_coe] at h
  have hA : Fintype.card {v // v ∈ S} = S.card := Fintype.card_coe S
  rw [hA] at h
  refine h.trans ?_
  exact_mod_cast card_offDiagonal_le O

theorem cutEdges_compl : cutEdges G Sᶜ = cutEdges G S := by
  ext e
  rw [mem_cutEdges, mem_cutEdges, mem_compl, mem_compl]
  tauto

/-- The crossing inequality for a cut. The right-hand side counts every crossing of two cut edges twice. -/
theorem cut_crossings (N : NormalizedDrawing G) (S : Finset V) (p q : ℕ) (h : p < S.card ∨ q < Sᶜ.card) :
    2 * (p * q * (((cutEdges G S).card : ℤ) - (q + 1) * S.card - (p + 1) * Sᶜ.card + (p + 1) * (q + 1))) ≤
      ∑ e ∈ cutEdges G S, ∑ f ∈ cutEdges G S, ((pairCrossings N.toAdmissibleDrawing e f).card : ℤ) := by
  rcases h with h | h
  · have h1 := cut_crossings_right N Sᶜ q p (by rwa [compl_compl])
    rw [cutEdges_compl, compl_compl] at h1
    refine le_trans (le_of_eq ?_) h1
    ring
  · exact cut_crossings_right N S p q h

end CrossingLemma
