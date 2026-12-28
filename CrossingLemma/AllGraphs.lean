import CrossingLemma.Count
import OAI.Combinatorics.CompleteCrossing.Normalization

/-! The crossing inequality for all graphs. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry CrossingLemma.Lines

namespace CrossingLemma

variable {V E : Type} [Fintype V] [Fintype E]

/-- The edges with both endpoints in `S`. -/
abbrev Inside (G : Graph V E) (S : Finset V) := {e : E // G.src e ∈ S ∧ G.dst e ∈ S}

/-- The induced subgraph. -/
def induced (G : Graph V E) (S : Finset V) : Graph {v // v ∈ S} (Inside G S) where
  src e := ⟨G.src e.val, e.property.1⟩
  dst e := ⟨G.dst e.val, e.property.2⟩
  loopless e h := G.loopless e.val (congrArg Subtype.val h)
  simple e f h := by
    apply Subtype.ext
    apply G.simple
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · right; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

variable {G : Graph V E} {S : Finset V}

theorem induced_at (v : {v // v ∈ S}) (e : Inside G S) : At (induced G S) v e ↔ At G v.val e.val := by
  unfold At
  constructor
  · rintro (h | h)
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

theorem induced_sign (v : {v // v ∈ S}) (e : Inside G S) :
    endpointSign (induced G S) v e = endpointSign G v.val e.val := by
  unfold endpointSign
  have h1 : (induced G S).src e = v ↔ G.src e.val = v.val := Subtype.ext_iff
  have h2 : (induced G S).dst e = v ↔ G.dst e.val = v.val := Subtype.ext_iff
  simp only [h1, h2]

/-- An edge at a vertex of the subgraph as an edge at the vertex of the graph. -/
def incidentUp (v : {v // v ∈ S}) (e : (induced G S).IncidentEdge v) : G.IncidentEdge v.val :=
  ⟨e.val.val, (induced_at v e.val).mp e.property⟩

theorem incidentUp_injective (v : {v // v ∈ S}) : Function.Injective (incidentUp (G := G) v) := by
  intro e f h
  exact Subtype.ext (Subtype.ext (congrArg (fun i : G.IncidentEdge v.val => i.val) h))

variable {N : NormalizedDrawing G}

/-- The intersection form of the induced subgraph. -/
def subForm (O : SpokeOrders N) (S : Finset V) : Form (induced G S) where
  I e f := interiorIntersection N e.val f.val
  order v :=
    letI := O.order v.val
    LinearOrder.lift' (incidentUp v) (incidentUp_injective v)
  indep := by
    intro e f h v he hf
    apply h
    by_cases hef : e.val = f.val
    · rw [hef]; simp [interiorIntersection]
    · exact adjacent_interiorIntersection_eq_zero N e.val f.val hef v.val ((induced_at v e).mp he)
        ((induced_at v f).mp hf)
  swap e f := interiorIntersection_swap N e.val f.val

theorem subForm_low (O : SpokeOrders N) (v : {v // v ∈ S}) (e f : Inside G S) :
    (subForm O S).low v f e - (subForm O S).low v e f = spokeComparison O v.val e.val f.val := by
  unfold Form.low spokeComparison
  by_cases he : At (induced G S) v e
  · by_cases hf : At (induced G S) v f
    · have he' := (induced_at v e).mp he
      have hf' := (induced_at v f).mp hf
      rw [dite_eq_left (show At (induced G S) v f ∧ At (induced G S) v e from ⟨hf, he⟩),
        dite_eq_left (show At (induced G S) v e ∧ At (induced G S) v f from ⟨he, hf⟩),
        dite_eq_left (show G.src e.val = v.val ∨ G.dst e.val = v.val from he'),
        dite_eq_left (show G.src f.val = v.val ∨ G.dst f.val = v.val from hf')]
      change (if (O.order v.val).lt ⟨e.val, he'⟩ ⟨f.val, hf'⟩ then (1 : ℝ) else 0) -
        (if (O.order v.val).lt ⟨f.val, hf'⟩ ⟨e.val, he'⟩ then 1 else 0) =
        if (O.order v.val).lt ⟨e.val, he'⟩ ⟨f.val, hf'⟩ then 1 else
          if (O.order v.val).lt ⟨f.val, hf'⟩ ⟨e.val, he'⟩ then -1 else 0
      let _ := O.order v.val
      by_cases h1 : (O.order v.val).lt ⟨e.val, he'⟩ ⟨f.val, hf'⟩
      · have h2 : ¬(O.order v.val).lt ⟨f.val, hf'⟩ ⟨e.val, he'⟩ := fun h => lt_asymm h1 h
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, sub_zero]
      · rw [ite_eq_right h1, ite_eq_right h1]
        split_ifs <;> norm_num
    · have hf' := fun h => hf ((induced_at v f).mpr h)
      rw [dite_eq_right (fun h => hf h.1), dite_eq_right (fun h => hf h.2)]
      split_ifs with h1 h2
      · exact absurd h2 hf'
      · exact absurd h2 hf'
      · exact absurd h2 hf'
      · norm_num
      · norm_num
  · have he' := fun h => he ((induced_at v e).mpr h)
    rw [dite_eq_right (fun h => he h.2), dite_eq_right (fun h => he h.1),
      dite_eq_right (show ¬(G.src e.val = v.val ∨ G.dst e.val = v.val) from he'), sub_zero]

theorem subForm_J (O : SpokeOrders N) (e f : Inside G S) :
    (subForm O S).J e f = cycleIntersection O e.val f.val := by
  unfold Form.J cycleIntersection
  congr 2
  have h0 : ∀ v, v ∉ S → endpointSign G v e.val * endpointSign G v f.val * spokeComparison O v e.val f.val = 0 := by
    intro v hv
    rw [endpointSign_eq_zero G v e.val (by
      rintro (h | h)
      · exact hv (h ▸ e.property.1)
      · exact hv (h ▸ e.property.2))]
    ring
  rw [← Finset.sum_subset (subset_univ S) (fun v _ hv => h0 v hv), ← Finset.sum_coe_sort S]
  apply sum_congr rfl; intro v _
  rw [subForm_low, induced_sign, induced_sign]

/-- A chain of the subgraph as a chain of the graph. -/
def up (z : Inside G S → ℝ) (e : E) : ℝ := if h : G.src e ∈ S ∧ G.dst e ∈ S then z ⟨e, h⟩ else 0

theorem sum_up {M : Type*} [AddCommMonoid M] (A : E → M) (hA : ∀ e, ¬(G.src e ∈ S ∧ G.dst e ∈ S) → A e = 0) :
    ∑ e, A e = ∑ e : Inside G S, A e.val := by
  rw [← Finset.sum_subtype (univ.filter fun e => G.src e ∈ S ∧ G.dst e ∈ S) (by simp) A, sum_filter]
  apply sum_congr rfl; intro e _
  split_ifs with h
  · rfl
  · exact hA e h

theorem up_val (z : Inside G S → ℝ) (e : Inside G S) : up z e.val = z e := dite_eq_left e.property

theorem up_zero (z : Inside G S → ℝ) (e : E) (h : ¬(G.src e ∈ S ∧ G.dst e ∈ S)) : up z e = 0 := dite_eq_right h

theorem boundary_up (z : Inside G S → ℝ) (hz : ∀ v, boundary (induced G S) z v = 0) (v : V) :
    boundary G (up z) v = 0 := by
  rw [boundary_eq, neg_eq_zero, sum_up (G := G) (S := S) _ (fun e h => by rw [up_zero z e h, mul_zero])]
  by_cases hv : v ∈ S
  · have h1 := boundary_eq (G := induced G S) z ⟨v, hv⟩
    rw [hz] at h1
    have h2 : ∑ e : Inside G S, endpointSign G v e.val * up z e.val =
        ∑ e, endpointSign (induced G S) ⟨v, hv⟩ e * z e := by
      apply sum_congr rfl; intro e _
      rw [up_val, induced_sign]
    rw [h2]; linarith
  · apply sum_eq_zero; intro e _
    rw [endpointSign_eq_zero G v e.val (by
      rintro (h | h)
      · exact hv (h ▸ e.property.1)
      · exact hv (h ▸ e.property.2)), zero_mul]

theorem subForm_pairs (O : SpokeOrders N) (S : Finset V) : (subForm O S).Pairs := by
  intro z z' hz hz'
  have h := cycle_pairing G N O (up z) (up z') (boundary_up z hz) (boundary_up z' hz')
  unfold edgePairing at h
  rw [sum_up (G := G) (S := S) _ (fun e he => by
    apply sum_eq_zero; intro f _; rw [up_zero z e he, zero_mul, zero_mul])] at h
  rw [← h]
  apply sum_congr rfl; intro e _
  rw [sum_up (G := G) (S := S) _ (fun f hf => by rw [up_zero z' f hf, mul_zero, zero_mul])]
  apply sum_congr rfl; intro f _
  rw [up_val, up_val, subForm_J]
  ring

/-- The number of ordered pairs of edges with a nonzero intersection number. -/
def pairsOf (N : NormalizedDrawing G) : ℕ := (univ.filter fun ef : E × E => interiorIntersection N ef.1 ef.2 ≠ 0).card

theorem card_subForm_le (O : SpokeOrders N) (S : Finset V) :
    Fintype.card (subForm O S).Pairing ≤ pairsOf N := by
  rw [Fintype.card_subtype]
  apply card_le_card_of_injOn (fun ef => (ef.1.val, ef.2.val))
  · intro ef hef
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hef ⊢
    exact hef
  · intro ef _ ef' _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem pairsOf_le (N : NormalizedDrawing G) : pairsOf N ≤ 2 * crossingCount N.toAdmissibleDrawing := by
  rw [← sum_pairCrossings_card, pairsOf, card_filter, Fintype.sum_prod_type]
  apply sum_le_sum; intro e _
  apply sum_le_sum; intro f _
  split_ifs with h
  · obtain ⟨x, hx⟩ := interiorIntersection_ne_zero_crossing N e f h
    exact card_pos.mpr ⟨x, hx⟩
  · exact Nat.zero_le _

/-- Deleting a vertex. -/
theorem card_inside_erase (S : Finset V) (v : {v // v ∈ S}) :
    Fintype.card (Inside G S) ≤ Fintype.card (Inside G (S.erase v.val)) +
      Fintype.card ((induced G S).IncidentEdge v) := by
  rw [← Fintype.card_sum]
  let g : Inside G S → Inside G (S.erase v.val) ⊕ (induced G S).IncidentEdge v := fun e =>
    if h : At (induced G S) v e then Sum.inr ⟨e, h⟩ else Sum.inl ⟨e.val, by
      rw [induced_at] at h
      unfold At at h
      push Not at h
      exact ⟨mem_erase.mpr ⟨h.1, e.property.1⟩, mem_erase.mpr ⟨h.2, e.property.2⟩⟩⟩
  apply Fintype.card_le_of_injective g
  intro e f h
  simp only [g] at h
  split_ifs at h with h1 h2 h2
  · exact congrArg Subtype.val (Sum.inr_injective h)
  · exact Subtype.ext (congrArg (fun i : Inside G (S.erase v.val) => i.val) (Sum.inl_injective h))

theorem choose_identity (r : ℕ) : ((r + 1).choose 2 : ℤ) - (r + 1) * (r + 1) + ((r + 2).choose 2 : ℕ) = 0 := by
  have h1 : (r + 2).choose 2 = (r + 1) + (r + 1).choose 2 := by
    rw [Nat.choose_succ_succ' (r + 1) 1, Nat.choose_one_right]
  have h2 : 2 * (r + 1).choose 2 = (r + 1) * r := by
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (r + 1)), Nat.add_sub_cancel]
  have h3 : 2 * (((r + 1).choose 2 : ℕ) : ℤ) = (r + 1) * r := by exact_mod_cast h2
  rw [h1]; push_cast
  linarith

/-- A simple graph with `n` vertices has at most `n choose 2` edges. -/
theorem card_edges_le' {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    Fintype.card E ≤ (Fintype.card V).choose 2 := by
  rw [← Sym2.card_subtype_not_diag]
  apply Fintype.card_le_of_injective
    (fun e => (⟨s(G.src e, G.dst e), by rw [Sym2.mk_isDiag_iff]; exact G.loopless e⟩ :
      {a : Sym2 V // ¬a.IsDiag}))
  intro e f h
  apply G.simple
  have h1 := congrArg Subtype.val h
  exact Sym2.eq_iff.mp h1

/-- The inequality for induced subgraphs. -/
theorem induced_count (O : SpokeOrders N) (m : ℕ) : ∀ n, ∀ S : Finset V, S.card = n → m + 3 ≤ n →
    2 * (((m + 2).choose 2 : ℕ) * ((Fintype.card (Inside G S) : ℤ) - (m + 3) * S.card + ((m + 4).choose 2 : ℕ))) ≤
      pairsOf N := by
  intro n
  induction n with
  | zero => intro S _ h; omega
  | succ n ih =>
    intro S hS hn
    have hV : Fintype.card {v // v ∈ S} = S.card := Fintype.card_coe S
    rcases Nat.lt_or_ge (m + 3) (n + 1) with h | h
    · by_cases hdeg : ∀ v, m + 2 ≤ Fintype.card ((induced G S).IncidentEdge v)
      · have h1 := (subForm O S).count (subForm_pairs O S) m (fun v => by convert hdeg v) (by rw [hV]; omega)
        rw [hV] at h1
        exact h1.trans (by exact_mod_cast card_subForm_le O S)
      · push Not at hdeg
        obtain ⟨v, hv⟩ := hdeg
        have hc : (S.erase v.val).card = n := by rw [card_erase_of_mem v.property, hS]; rfl
        have h1 := ih (S.erase v.val) hc (by omega)
        have h2 := card_inside_erase (G := G) S v
        refine le_trans ?_ h1
        rw [hc, hS]
        have h3 : (Fintype.card (Inside G S) : ℤ) ≤ Fintype.card (Inside G (S.erase v.val)) + (m + 3) := by
          exact_mod_cast (by omega : Fintype.card (Inside G S) ≤ Fintype.card (Inside G (S.erase v.val)) + (m + 3))
        have h4 : (0 : ℤ) ≤ ((m + 2).choose 2 : ℕ) := Nat.cast_nonneg _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ h4
        push_cast
        linarith
    · have hn' : S.card = m + 3 := by omega
      have h1 := card_edges_le' (induced G S)
      rw [hV, hn'] at h1
      have h2 := choose_identity (m + 2)
      have h3 : (Fintype.card (Inside G S) : ℤ) ≤ ((m + 3).choose 2 : ℕ) := by exact_mod_cast h1
      have h4 : (0 : ℤ) ≤ ((m + 2).choose 2 : ℕ) := Nat.cast_nonneg _
      have h5 : (Fintype.card (Inside G S) : ℤ) - (m + 3) * S.card + ((m + 4).choose 2 : ℕ) ≤ 0 := by
        rw [hn']; push_cast at h2 h3 ⊢; linarith
      have h6 := mul_nonpos_of_nonneg_of_nonpos h4 h5
      have h7 : (0 : ℤ) ≤ pairsOf N := Nat.cast_nonneg _
      linarith

/-- The crossing inequality for all graphs. -/
theorem crossing_number_all (G : Graph V E) (r : ℕ) (h : r < Fintype.card V) :
    ((r.choose 2 : ℕ) : ℤ) * ((Fintype.card E : ℤ) - (r + 1) * Fintype.card V + ((r + 2).choose 2 : ℕ)) ≤
      ordinaryCrossingNumber G := by
  match r, h with
  | 0, _ => simp
  | 1, _ => simp
  | m + 2, h =>
    obtain ⟨N, hN⟩ := normalized_minimum_exists G
    obtain ⟨O⟩ := spoke_orders_exist G N
    have h1 := induced_count O m (Fintype.card V) univ card_univ (by omega)
    have h2 : (pairsOf N : ℤ) ≤ 2 * ordinaryCrossingNumber G := by
      rw [← hN]; exact_mod_cast pairsOf_le N
    have h3 : Fintype.card (Inside G univ) = Fintype.card E :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv (fun e => ⟨mem_univ _, mem_univ _⟩))
    rw [h3, card_univ] at h1
    push_cast at h1 h2 ⊢
    linarith

end CrossingLemma
