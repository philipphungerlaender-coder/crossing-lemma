import CrossingLemma.GridCount
import CrossingLemma.AllGraphs

/-! The crossing inequality for bipartite graphs. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170 OAI.Paper170Geometry

namespace CrossingLemma

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {S : Finset V} {N : NormalizedDrawing G}

/-- The number of vertices of a class in `S`. -/
def classCard (c : V → Bool) (S : Finset V) (σ : Bool) : ℕ := (S.filter fun v => c v = σ).card

theorem card_class_coe (c : V → Bool) (S : Finset V) (σ : Bool) :
    (univ.filter fun v : {v // v ∈ S} => c v.val = σ).card = classCard c S σ := by
  unfold classCard
  rw [← card_map (Function.Embedding.subtype fun v => v ∈ S)]
  congr 1
  ext v
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right]
  tauto

/-- A bipartite graph has at most `m n` edges. -/
theorem card_inside_le {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (S : Finset V) :
    Fintype.card (Inside G S) ≤ classCard c S true * classCard c S false := by
  unfold classCard
  rw [← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun e => (Grid.ea G c e.val true, Grid.ea G c e.val false))
  · intro e _
    have h1 : ∀ σ, Grid.ea G c e.val σ ∈ S := by
      intro σ; unfold Grid.ea; split_ifs
      · exact e.property.1
      · exact e.property.2
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter]
    exact ⟨⟨h1 _, Grid.ea_class hc _ _⟩, ⟨h1 _, Grid.ea_class hc _ _⟩⟩
  · intro e _ f _ h
    have h1 : Grid.ea G c e.val true = Grid.ea G c f.val true := congrArg Prod.fst h
    have h2 : Grid.ea G c e.val false = Grid.ea G c f.val false := congrArg Prod.snd h
    apply Subtype.ext
    apply G.simple
    have he := hc e.val
    have hf := hc f.val
    unfold Grid.ea at h1 h2
    cases he1 : c (G.src e.val) <;> cases hf1 : c (G.src f.val) <;> rw [he1, hf1] at h1 h2 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at h1 h2
    · left; exact ⟨h2, h1⟩
    · right; exact ⟨h2, h1⟩
    · right; exact ⟨h1, h2⟩
    · left; exact ⟨h1, h2⟩

theorem classCard_erase (c : V → Bool) (S : Finset V) {v : V} (hv : v ∈ S) (σ : Bool) :
    classCard c (S.erase v) σ + (if c v = σ then 1 else 0) = classCard c S σ := by
  unfold classCard
  rw [filter_erase]
  split_ifs with h
  · have h1 : v ∈ S.filter fun v => c v = σ := mem_filter.mpr ⟨hv, h⟩
    rw [card_erase_of_mem h1]
    have := card_pos.mpr ⟨v, h1⟩
    omega
  · have h1 : v ∉ S.filter fun v => c v = σ := fun h' => h (mem_filter.mp h').2
    rw [erase_eq_of_notMem h1, add_zero]

/-- The inequality for induced subgraphs. -/
theorem induced_bipartite (O : SpokeOrders N) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (p q : ℕ) :
    ∀ n, ∀ S : Finset V, S.card = n → p + 2 ≤ classCard c S true → q + 2 ≤ classCard c S false →
    2 * (((p + 1 : ℕ) * (q + 1 : ℕ) : ℤ) * ((Fintype.card (Inside G S) : ℤ) - (q + 2) * classCard c S true -
      (p + 2) * classCard c S false + (p + 2) * (q + 2))) ≤ pairsOf N := by
  intro n
  induction n with
  | zero =>
    intro S hS h _
    have : classCard c S true = 0 := by
      unfold classCard; rw [card_eq_zero.mp hS]; simp
    omega
  | succ n ih =>
    intro S hS hT hF
    have hC : (0 : ℤ) ≤ ((p + 1 : ℕ) * (q + 1 : ℕ) : ℤ) := by positivity
    have hE : (Fintype.card (Inside G S) : ℤ) ≤ classCard c S true * classCard c S false := by
      exact_mod_cast card_inside_le hc S
    have hN : (0 : ℤ) ≤ pairsOf N := Nat.cast_nonneg _
    rcases hT.eq_or_lt with h1 | h1
    · have h2 : ((classCard c S true : ℕ) : ℤ) = p + 2 := by exact_mod_cast h1.symm
      have h3 : (Fintype.card (Inside G S) : ℤ) - (q + 2) * classCard c S true -
          (p + 2) * classCard c S false + (p + 2) * (q + 2) ≤ 0 := by rw [h2] at hE ⊢; linarith
      have := mul_nonpos_of_nonneg_of_nonpos hC h3
      linarith
    rcases hF.eq_or_lt with h2 | h2
    · have h2 : ((classCard c S false : ℕ) : ℤ) = q + 2 := by exact_mod_cast h2.symm
      have h3 : (Fintype.card (Inside G S) : ℤ) - (q + 2) * classCard c S true -
          (p + 2) * classCard c S false + (p + 2) * (q + 2) ≤ 0 := by rw [h2] at hE ⊢; linarith
      have := mul_nonpos_of_nonneg_of_nonpos hC h3
      linarith
    let c' : {v // v ∈ S} → Bool := fun v => c v.val
    have hc' : ∀ e, c' ((induced G S).src e) ≠ c' ((induced G S).dst e) := fun e => hc e.val
    by_cases hdeg : ∀ v, (if c' v = true then q + 2 else p + 2) ≤ Fintype.card ((induced G S).IncidentEdge v)
    · have h3 := Grid.count (subForm O S) (subForm_pairs O S) hc' p q
        (fun v hv => by have := hdeg v; rw [ite_eq_left hv] at this; convert this)
        (fun v hv => by have := hdeg v; rw [hv, ite_eq_right (by simp)] at this; convert this)
        (by rw [card_class_coe]; omega)
      rw [card_class_coe, card_class_coe] at h3
      exact h3.trans (by exact_mod_cast card_subForm_le O S)
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      have hcard : (S.erase v.val).card = n := by rw [card_erase_of_mem v.property, hS]; rfl
      have h3 := classCard_erase c S v.property true
      have h4 := classCard_erase c S v.property false
      have h5 := card_inside_erase (G := G) S v
      have h6 := ih (S.erase v.val) hcard (by split_ifs at h3 <;> omega) (by split_ifs at h4 <;> omega)
      refine le_trans ?_ h6
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hC
      have h7 : c' v = c v.val := rfl
      rw [h7] at hv
      cases hcv : c v.val with
      | true =>
        rw [hcv] at h3 h4 hv
        simp only [reduceIte, Bool.true_eq_false, add_zero] at h3 h4 hv
        have h8 : (Fintype.card (Inside G S) : ℤ) ≤ Fintype.card (Inside G (S.erase v.val)) + (q + 2) := by
          exact_mod_cast (by omega : Fintype.card (Inside G S) ≤ Fintype.card (Inside G (S.erase v.val)) + (q + 2))
        rw [← h3, ← h4]; push_cast; linarith
      | false =>
        rw [hcv] at h3 h4 hv
        simp only [reduceIte, Bool.false_eq_true, add_zero] at h3 h4 hv
        have h8 : (Fintype.card (Inside G S) : ℤ) ≤ Fintype.card (Inside G (S.erase v.val)) + (p + 2) := by
          exact_mod_cast (by omega : Fintype.card (Inside G S) ≤ Fintype.card (Inside G (S.erase v.val)) + (p + 2))
        rw [← h3, ← h4]; push_cast; linarith

/-- Bipartite graphs, given by a function that tells the class of every vertex. -/
theorem crossing_number_classes (G : Graph V E) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (p q : ℕ)
    (h : p < classCard c univ true ∨ q < classCard c univ false) :
    ((p : ℤ) * q) * ((Fintype.card E : ℤ) - (q + 1) * classCard c univ true - (p + 1) * classCard c univ false +
      (p + 1) * (q + 1)) ≤ ordinaryCrossingNumber G := by
  have hcr : (0 : ℤ) ≤ ordinaryCrossingNumber G := Nat.cast_nonneg _
  have hE' : Fintype.card (Inside G univ) = Fintype.card E :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun e => ⟨mem_univ _, mem_univ _⟩))
  have hE : (Fintype.card E : ℤ) ≤ classCard c univ true * classCard c univ false := by
    rw [← hE']; exact_mod_cast card_inside_le hc univ
  set m := classCard c univ true with hm
  set n := classCard c univ false with hn
  by_cases h1 : p + 2 ≤ m ∧ q + 2 ≤ n
  · cases p with
    | zero => simp
    | succ p =>
      cases q with
      | zero => simp
      | succ q =>
        obtain ⟨N, hN⟩ := normalized_minimum_exists G
        obtain ⟨O⟩ := spoke_orders_exist G N
        have h2 := induced_bipartite O hc p q (univ : Finset V).card univ rfl (by rw [← hm]; omega) (by rw [← hn]; omega)
        have h3 : (pairsOf N : ℤ) ≤ 2 * ordinaryCrossingNumber G := by
          rw [← hN]; exact_mod_cast pairsOf_le N
        rw [hE', ← hm, ← hn] at h2
        push_cast at h2 ⊢
        have h4 : ((p : ℤ) + 1) * (q + 1) * ((Fintype.card E : ℤ) - (q + 1 + 1) * m - (p + 1 + 1) * n +
            (p + 1 + 1) * (q + 1 + 1)) = (p + 1) * (q + 1) * ((Fintype.card E : ℤ) - (q + 2) * m - (p + 2) * n +
            (p + 2) * (q + 2)) := by ring
        rw [h4]
        linarith
  · -- the right-hand side is not positive
    have h2 : ((m : ℤ) - p - 1) * (n - q - 1) ≤ 0 := by
      rcases Nat.lt_or_ge m (p + 2) with h3 | h3
      · rcases Nat.lt_or_ge q n with h4 | h4
        · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        · have h5 : (m : ℤ) - p - 1 = 0 := by omega
          rw [h5, zero_mul]
      · have h4 : n < q + 2 := by
          by_contra h5; exact h1 ⟨h3, by omega⟩
        rcases Nat.lt_or_ge p m with h5 | h5
        · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        · omega
    have h3 : (Fintype.card E : ℤ) - (q + 1) * m - (p + 1) * n + (p + 1) * (q + 1) ≤ 0 := by nlinarith
    have h4 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ (p : ℤ) * q by positivity) h3
    linarith

/-- The crossing inequality for a bipartite graph with classes `A` and `B`. -/
theorem crossing_number_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B) :
    p * q * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B + (p + 1) * (q + 1)) ≤
      ordinaryCrossingNumber G := by
  have h1 : classCard (V := A ⊕ B) Sum.isLeft univ true = Fintype.card A := by
    have h0 : (univ.filter fun v : A ⊕ B => v.isLeft = true) = univ.map Function.Embedding.inl := by
      ext v; cases v <;> simp
    unfold classCard
    rw [h0, card_map, card_univ]
  have h2 : classCard (V := A ⊕ B) Sum.isLeft univ false = Fintype.card B := by
    have h0 : (univ.filter fun v : A ⊕ B => v.isLeft = false) = univ.map Function.Embedding.inr := by
      ext v; cases v <;> simp
    unfold classCard
    rw [h0, card_map, card_univ]
  have h3 := crossing_number_classes G (c := Sum.isLeft) hG p q (by rw [h1, h2]; exact h)
  rw [h1, h2] at h3
  exact h3

end CrossingLemma
