import CrossingLemma.Cut

/-! Averaging over all cuts of a graph. -/

noncomputable section
open Finset
open scoped BigOperators Classical symmDiff
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

omit [Fintype V] in
/-- Moving one vertex to the other side. -/
theorem mem_toggle (S : Finset V) (u v : V) : v ∈ S ∆ {u} ↔ ¬(v ∈ S ↔ v = u) := by
  rw [mem_symmDiff, mem_singleton]
  tauto

omit [Fintype V] in
theorem mem_cut_toggle_of (S : Finset V) (e : E) (u : V) (h : G.src e = u ∨ G.dst e = u) :
    e ∈ cutEdges G (S ∆ {u}) ↔ e ∉ cutEdges G S := by
  have hl := G.loopless e
  rw [mem_cutEdges, mem_cutEdges, mem_toggle, mem_toggle]
  rcases h with rfl | rfl
  · have h1 : ¬ G.dst e = G.src e := fun h => hl h.symm
    simp only [h1]
    tauto
  · simp only [hl]
    tauto

omit [Fintype V] in
theorem mem_cut_toggle_of_not (S : Finset V) (e : E) (u : V) (h1 : G.src e ≠ u) (h2 : G.dst e ≠ u) :
    e ∈ cutEdges G (S ∆ {u}) ↔ e ∈ cutEdges G S := by
  rw [mem_cutEdges, mem_cutEdges, mem_toggle, mem_toggle]
  simp only [h1, h2]
  tauto

/-- Toggling a vertex exchanges two families of cuts. -/
theorem card_toggle (u : V) (P Q : Finset V → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ S, P S ↔ Q (S ∆ {u})) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply card_nbij' (fun S => S ∆ {u}) (fun S => S ∆ {u})
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
    exact (h S).mp hS
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
    rw [h, symmDiff_symmDiff_cancel_right]
    exact hS
  · intro S _; exact symmDiff_symmDiff_cancel_right _ _
  · intro S _; exact symmDiff_symmDiff_cancel_right _ _

/-- Every edge is in half of all cuts. -/
theorem card_cuts (e : E) : 2 * (univ.filter fun S : Finset V => e ∈ cutEdges G S).card = 2 ^ Fintype.card V := by
  have h1 := card_toggle (G.src e) (fun S => e ∈ cutEdges G S) (fun S => ¬ e ∈ cutEdges G S) (by
    intro S
    rw [mem_cut_toggle_of S e _ (Or.inl rfl), not_not])
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Finset V))) (fun S => e ∈ cutEdges G S)
  rw [card_univ, Fintype.card_finset] at h2
  omega

/-- Two edges without a common endpoint are both in a quarter of all cuts. -/
theorem card_cuts_two (e f : E) (h1 : G.src e ≠ G.src f) (h2 : G.src e ≠ G.dst f) :
    4 * (univ.filter fun S : Finset V => e ∈ cutEdges G S ∧ f ∈ cutEdges G S).card = 2 ^ Fintype.card V := by
  have h3 := card_toggle (G.src e) (fun S => e ∈ cutEdges G S ∧ f ∈ cutEdges G S)
    (fun S => ¬ e ∈ cutEdges G S ∧ f ∈ cutEdges G S) (by
      intro S
      rw [mem_cut_toggle_of S e _ (Or.inl rfl), mem_cut_toggle_of_not S f _ (Ne.symm h1) (Ne.symm h2), not_not])
  have h4 := card_filter_add_card_filter_not (s := univ.filter fun S : Finset V => f ∈ cutEdges G S)
    (fun S => e ∈ cutEdges G S)
  rw [filter_filter, filter_filter] at h4
  have h5 := card_cuts (G := G) f
  simp only [and_comm (a := f ∈ _)] at h4
  omega

/-- Every vertex is in half of all sets. -/
theorem card_sides (v : V) : 2 * (univ.filter fun S : Finset V => v ∈ S).card = 2 ^ Fintype.card V := by
  have h1 := card_toggle v (fun S => v ∈ S) (fun S => ¬ v ∈ S) (by
    intro S
    rw [mem_toggle]; tauto)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Finset V))) (fun S => v ∈ S)
  rw [card_univ, Fintype.card_finset] at h2
  omega

theorem sum_card_cut : 2 * ∑ S : Finset V, (cutEdges G S).card = Fintype.card E * 2 ^ Fintype.card V := by
  have h1 : ∀ S : Finset V, (cutEdges G S).card = ∑ e : E, if e ∈ cutEdges G S then 1 else 0 := by
    intro S; rw [← card_filter]; congr 1; ext e; simp
  simp_rw [h1]
  rw [sum_comm, mul_sum]
  simp_rw [← card_filter, card_cuts]
  rw [sum_const, card_univ, smul_eq_mul]

theorem sum_card_side : 2 * ∑ S : Finset V, S.card = Fintype.card V * 2 ^ Fintype.card V := by
  have h1 : ∀ S : Finset V, S.card = ∑ v : V, if v ∈ S then 1 else 0 := by
    intro S; rw [← card_filter]; congr 1; ext e; simp
  simp_rw [h1]
  rw [sum_comm, mul_sum]
  simp_rw [← card_filter, card_sides]
  rw [sum_const, card_univ, smul_eq_mul]

/-- The crossings of two cut edges, summed over all cuts. -/
theorem sum_crossings (N : NormalizedDrawing G) :
    4 * ∑ S : Finset V, ∑ e ∈ cutEdges G S, ∑ f ∈ cutEdges G S, (pairCrossings N.toAdmissibleDrawing e f).card =
      2 ^ Fintype.card V * (2 * crossingCount N.toAdmissibleDrawing) := by
  have h1 : ∀ S : Finset V, ∑ e ∈ cutEdges G S, ∑ f ∈ cutEdges G S, (pairCrossings N.toAdmissibleDrawing e f).card =
      ∑ e, ∑ f, if e ∈ cutEdges G S ∧ f ∈ cutEdges G S then (pairCrossings N.toAdmissibleDrawing e f).card else 0 := by
    intro S
    rw [← sum_subset (subset_univ (cutEdges G S))]
    · apply sum_congr rfl; intro e he
      rw [← sum_subset (subset_univ (cutEdges G S))]
      · apply sum_congr rfl; intro f hf
        rw [ite_eq_left ⟨he, hf⟩]
      · intro f _ hf
        rw [ite_eq_right (fun h => hf h.2)]
    · intro e _ he
      apply sum_eq_zero; intro f _
      rw [ite_eq_right (fun h => he h.1)]
  simp_rw [h1]
  rw [← sum_pairCrossings_card, sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl; intro e _
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl; intro f _
  rw [← sum_filter, sum_const, smul_eq_mul, ← mul_assoc]
  by_cases h : (pairCrossings N.toAdmissibleDrawing e f).card = 0
  · rw [h, mul_zero, mul_zero]
  · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨-, hef, hxe, hxf⟩ := mem_filter.mp hx
    have hadj : ¬(G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f) :=
      fun ha => Set.disjoint_left.mp (N.no_adjacent e f hef ha) hxe hxf
    rw [card_cuts_two e f (fun h => hadj (Or.inl h)) (fun h => hadj (Or.inr (Or.inl h)))]

end CrossingLemma
