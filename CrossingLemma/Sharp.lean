import CrossingLemma.Consequences
import OAI.Combinatorics.Crossing.AxisCrossingOrder

/-! The crossing number of a complete bipartite graph without one edge. The drawing is the one of Zarankiewicz;
its construction in Lean is part of OpenAI's proof for complete bipartite graphs. -/

noncomputable section
open Finset
open scoped Classical
open OAI OAI.Paper170
open OAI.Zarankiewicz (BalancedAxisRealization axisSegmentPoint balancedRayPairs mem_balancedRayPairs axisPairs)

namespace CrossingLemma

variable {A B E : Type} {m n : ℕ}

/-- The endpoints of the edges of a bipartite graph. -/
def Ends (G : Graph (A ⊕ B) E) (φ : E → A × B) : Prop :=
  ∀ e, (G.src e = Sum.inl (φ e).1 ∧ G.dst e = Sum.inr (φ e).2) ∨
    (G.src e = Sum.inr (φ e).2 ∧ G.dst e = Sum.inl (φ e).1)

theorem exists_ends (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) :
    ∃ φ : E → A × B, Function.Injective φ ∧ Ends G φ := by
  have h : ∀ e, ∃ ab : A × B, (G.src e = Sum.inl ab.1 ∧ G.dst e = Sum.inr ab.2) ∨
      (G.src e = Sum.inr ab.2 ∧ G.dst e = Sum.inl ab.1) := by
    intro e
    have h1 := hG e
    rcases h2 : G.src e with a | b <;> rcases h3 : G.dst e with a' | b' <;> rw [h2, h3] at h1
    · exact absurd rfl h1
    · exact ⟨(a, b'), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(a', b), Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl h1
  choose φ hφ using h
  refine ⟨φ, ?_, hφ⟩
  intro e f hef
  apply G.simple
  have he := hφ e
  have hf := hφ f
  rw [← hef] at hf
  rcases he with he | he <;> rcases hf with hf | hf
  · left; exact ⟨he.1.trans hf.1.symm, he.2.trans hf.2.symm⟩
  · right; exact ⟨he.1.trans hf.2.symm, he.2.trans hf.1.symm⟩
  · right; exact ⟨he.1.trans hf.2.symm, he.2.trans hf.1.symm⟩
  · left; exact ⟨he.1.trans hf.1.symm, he.2.trans hf.2.symm⟩

/-- The vertices of one class are on the vertical axis, the vertices of the other class on the horizontal axis. -/
def axisPoint (R : BalancedAxisRealization m n) (α : A → Fin m) (β : B → Fin n) : A ⊕ B → Plane
  | .inl a => (0, R.vertical (α a))
  | .inr b => (R.horizontal (β b), 0)

theorem segment_apply (x y : Plane) (t : unitInterval) :
    Path.segment x y t = Zarankiewicz.segmentPoint x y t := by
  change AffineMap.lineMap x y t.val = _
  simp only [AffineMap.lineMap_apply_module, Zarankiewicz.segmentPoint]

variable (R : BalancedAxisRealization m n) {α : A → Fin m} {β : B → Fin n} {G : Graph (A ⊕ B) E} {φ : E → A × B}

theorem edge_apply (hφ : Ends G φ) (e : E) :
    (∀ t : unitInterval, Path.segment (axisPoint R α β (G.src e)) (axisPoint R α β (G.dst e)) t =
      axisSegmentPoint (R.vertical (α (φ e).1)) (R.horizontal (β (φ e).2)) t) ∨
    (∀ t : unitInterval, Path.segment (axisPoint R α β (G.src e)) (axisPoint R α β (G.dst e)) t =
      axisSegmentPoint (R.vertical (α (φ e).1)) (R.horizontal (β (φ e).2)) (1 - t)) := by
  rcases hφ e with h | h
  · left; intro t; rw [segment_apply, h.1, h.2]; rfl
  · right; intro t; rw [segment_apply, h.1, h.2]
    exact (Zarankiewicz.segmentPoint_reverse _ _ _).symm

/-- The straight-line drawing of a bipartite graph with its vertices on the two axes. -/
def axisDrawing (hα : Function.Injective α) (hβ : Function.Injective β) (hφ : Ends G φ) : ContinuousDrawing G where
  vertex := axisPoint R α β
  vertex_injective := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (hα (R.vertical_injective (congrArg Prod.snd h)))
    · exact (R.vertical_ne_zero _ (congrArg Prod.snd h)).elim
    · exact (R.vertical_ne_zero _ (congrArg Prod.snd h).symm).elim
    · exact congrArg Sum.inr (hβ (R.horizontal_injective (congrArg Prod.fst h)))
  edge e := Path.segment _ _
  edge_injective := by
    intro e t u h
    apply Subtype.ext
    rcases edge_apply R (α := α) (β := β) hφ e with he | he
    · rw [he, he] at h
      exact Zarankiewicz.axisSegmentPoint_injective _ _ (R.horizontal_ne_zero _) h
    · rw [he, he] at h
      have := Zarankiewicz.axisSegmentPoint_injective _ _ (R.horizontal_ne_zero _) h
      linarith
  interior_avoids_vertices := by
    intro e t ht v h
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    obtain ⟨s, hs, h2⟩ : ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        axisSegmentPoint (R.vertical (α (φ e).1)) (R.horizontal (β (φ e).2)) s = axisPoint R α β v := by
      rcases edge_apply R (α := α) (β := β) hφ e with he | he
      · exact ⟨t, ⟨ht0, ht1⟩, (he t).symm.trans h⟩
      · exact ⟨1 - t, ⟨by linarith, by linarith⟩, (he t).symm.trans h⟩
    have h3 := Zarankiewicz.axisSegmentPoint_interior_off_axes _ _ s (R.vertical_ne_zero (α (φ e).1))
      (R.horizontal_ne_zero (β (φ e).2)) hs
    rw [h2] at h3
    rcases v with a | b
    · exact h3.1 rfl
    · exact h3.2 rfl

theorem axisDrawing_interior (hα : Function.Injective α) (hβ : Function.Injective β) (hφ : Ends G φ) (e : E) :
    edgeInterior (axisDrawing R hα hβ hφ) e =
      Zarankiewicz.edgeInterior R.drawing.toContinuousDrawing (α (φ e).1, β (φ e).2) := by
  rw [R.drawing_edgeInterior]
  ext x
  constructor
  · rintro ⟨t, ht, h⟩
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    rcases edge_apply R (α := α) (β := β) hφ e with he | he
    · exact ⟨t, ⟨ht0, ht1⟩, (he t).symm.trans h⟩
    · exact ⟨1 - t, ⟨by linarith, by linarith⟩, (he t).symm.trans h⟩
  · rintro ⟨t, ht, h⟩
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : t < 1 := ht.2
    rcases edge_apply R (α := α) (β := β) hφ e with he | he
    · exact ⟨⟨t, ht0.le, ht1.le⟩, ⟨ht0, ht1⟩, (he _).trans h⟩
    · refine ⟨⟨1 - t, by linarith, by linarith⟩, ⟨?_, ?_⟩, (he _).trans ?_⟩
      · change (0 : ℝ) < 1 - t; linarith
      · change 1 - t < (1 : ℝ); linarith
      · change axisSegmentPoint _ _ (1 - (1 - t)) = x
        rw [sub_sub_cancel]; exact h

theorem pair_injective (hα : Function.Injective α) (hβ : Function.Injective β) (hinj : Function.Injective φ) :
    Function.Injective (fun e => (α (φ e).1, β (φ e).2)) := by
  intro e f h
  exact hinj (Prod.ext (hα (congrArg Prod.fst h)) (hβ (congrArg Prod.snd h)))

def axisAdmissible (hα : Function.Injective α) (hβ : Function.Injective β) (hφ : Ends G φ)
    (hinj : Function.Injective φ) : AdmissibleDrawing G where
  toContinuousDrawing := axisDrawing R hα hβ hφ
  crossings_finite := by
    apply R.drawing.crossings_finite.subset
    rintro x ⟨e, f, hef, he, hf⟩
    rw [axisDrawing_interior] at he hf
    exact ⟨_, _, (pair_injective hα hβ hinj).ne hef, he, hf⟩
  crossings_proper := by
    intro e f hef x he hf
    rw [axisDrawing_interior] at he hf
    rw [axisDrawing_interior, axisDrawing_interior]
    exact ⟨R.drawing.crossings_proper _ _ ((pair_injective hα hβ hinj).ne hef) x he hf⟩
  no_triples := by
    intro e f g hef heg hfg
    rw [axisDrawing_interior, axisDrawing_interior, axisDrawing_interior]
    exact R.drawing.no_triples _ _ _ ((pair_injective hα hβ hinj).ne hef) ((pair_injective hα hβ hinj).ne heg)
      ((pair_injective hα hβ hinj).ne hfg)

/-- The number of crossings of the drawing on two axes. Every crossing belongs to two vertices on a half of one axis
and two vertices on a half of the other axis, that is, to one element `v` of the set `S`. -/
theorem crossing_number_le (hα : Function.Injective α) (hβ : Function.Injective β) (hφ : Ends G φ)
    (hinj : Function.Injective φ) :
    ∃ S ⊆ balancedRayPairs m ×ˢ balancedRayPairs n, ordinaryCrossingNumber G ≤ S.card ∧ ∀ v ∈ S,
      (∃ e, (α (φ e).1, β (φ e).2) = (v.1.1, v.2.2)) ∧ ∃ f, (α (φ f).1, β (φ f).2) = (v.1.2, v.2.1) := by
  obtain ⟨R⟩ := Zarankiewicz.nonempty_balancedAxisRealization m n
  refine ⟨(balancedRayPairs m ×ˢ balancedRayPairs n).filter fun v =>
    (∃ e, (α (φ e).1, β (φ e).2) = (v.1.1, v.2.2)) ∧ ∃ f, (α (φ f).1, β (φ f).2) = (v.1.2, v.2.1),
    filter_subset _ _, ?_, fun v hv => (mem_filter.mp hv).2⟩
  have h0 : ordinaryCrossingNumber G ≤ crossingCount (axisAdmissible R hα hβ hφ hinj) := Nat.sInf_le ⟨_, rfl⟩
  refine h0.trans ?_
  have h : ∀ x ∈ crossingPoints (axisDrawing R hα hβ hφ), ∃ v ∈ (balancedRayPairs m ×ˢ balancedRayPairs n).filter
      fun v => (∃ e, (α (φ e).1, β (φ e).2) = (v.1.1, v.2.2)) ∧ ∃ f, (α (φ f).1, β (φ f).2) = (v.1.2, v.2.1),
      x ∈ Zarankiewicz.edgeInterior R.drawing.toContinuousDrawing (v.1.1, v.2.2) ∧
      x ∈ Zarankiewicz.edgeInterior R.drawing.toContinuousDrawing (v.1.2, v.2.1) := by
    rintro x ⟨e, f, hef, he, hf⟩
    rw [axisDrawing_interior] at he hf
    have hne := (pair_injective hα hβ hinj).ne hef
    have hind := Zarankiewicz.axisContinuousDrawing_meeting_independent R.vertical R.horizontal R.vertical_injective
      R.horizontal_injective R.vertical_ne_zero R.horizontal_ne_zero _ _ hne x he hf
    rcases lt_or_gt_of_ne hind.1 with hlt | hgt
    · have hc := R.meeting_balanced_pairs _ _ _ _ hlt x he hf
      exact ⟨((α (φ e).1, α (φ f).1), (β (φ f).2, β (φ e).2)),
        mem_filter.mpr ⟨mem_product.mpr hc, ⟨e, rfl⟩, ⟨f, rfl⟩⟩, he, hf⟩
    · have hc := R.meeting_balanced_pairs _ _ _ _ hgt x hf he
      exact ⟨((α (φ f).1, α (φ e).1), (β (φ e).2, β (φ f).2)),
        mem_filter.mpr ⟨mem_product.mpr hc, ⟨f, rfl⟩, ⟨e, rfl⟩⟩, hf, he⟩
  choose v hv hx1 hx2 using h
  have hmem : ∀ x, x ∈ (axisAdmissible R hα hβ hφ hinj).crossings_finite.toFinset ↔
      x ∈ crossingPoints (axisDrawing R hα hβ hφ) := fun x => Set.Finite.mem_toFinset _
  rw [crossingCount, ← card_attach]
  apply card_le_card_of_injOn fun x => v x.1 ((hmem _).mp x.2)
  · intro x _
    exact hv x.1 ((hmem _).mp x.2)
  · intro x _ y _ hxy
    apply Subtype.ext
    have hx' := (hmem _).mp x.2
    have hy' := (hmem _).mp y.2
    have h1 := (mem_product.mp (mem_filter.mp (hv x.1 hx')).1).1
    have h2 : (v x.1 hx').1.1 < (v x.1 hx').1.2 := ((mem_balancedRayPairs m _ _).mp h1).1
    have hsub := Zarankiewicz.axisContinuousDrawing_pair_subsingleton R.vertical R.horizontal R.vertical_injective
      R.horizontal_injective R.vertical_ne_zero R.horizontal_ne_zero ((v x.1 hx').1.1, (v x.1 hx').2.2)
      ((v x.1 hx').1.2, (v x.1 hx').2.1) (fun h => h2.ne (congrArg Prod.fst h))
    have hxy' : v x.1 hx' = v y.1 hy' := hxy
    refine hsub ⟨hx1 x.1 hx', hx2 x.1 hx'⟩ ⟨?_, ?_⟩
    · rw [hxy']; exact hx1 y.1 hy'
    · rw [hxy']; exact hx2 y.1 hy'

/-- A bijection to `Fin r` with a given value at one point. -/
theorem exists_equiv_fin [Fintype A] (h : Fintype.card A = m) (a : A) (i : Fin m) :
    ∃ α : A ≃ Fin m, α a = i := by
  let γ := Fintype.equivFinOfCardEq h
  exact ⟨γ.trans (Equiv.swap (γ a) i), by simp⟩

/-- The complete bipartite graph `K_{m,n}` without one edge, that is, a bipartite graph with `m n - 1` edges. -/
theorem crossing_number_minus_edge {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (m n : ℕ) (hA : Fintype.card A = m)
    (hB : Fintype.card B = n) (hE : Fintype.card E + 1 = m * n) :
    ordinaryCrossingNumber G + (m - 1) / 2 * ((n - 1) / 2) = m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) := by
  have hmn : 0 < m * n := by omega
  have hm : 0 < m := Nat.pos_of_mul_pos_right hmn
  have hn : 0 < n := Nat.pos_of_mul_pos_left hmn
  apply le_antisymm
  · -- the drawing
    obtain ⟨φ, hinj, hφ⟩ := exists_ends G hG
    obtain ⟨⟨a, b⟩, hab⟩ : ∃ ab : A × B, ∀ e, φ e ≠ ab := by
      by_contra hcon
      push Not at hcon
      have h1 := Fintype.card_le_of_surjective φ hcon
      rw [Fintype.card_prod, hA, hB] at h1
      omega
    obtain ⟨α, hα⟩ := exists_equiv_fin hA a ⟨m - 1, by omega⟩
    obtain ⟨β, hβ⟩ := exists_equiv_fin hB b ⟨n / 2, by omega⟩
    obtain ⟨S, hS, h1, hS'⟩ := crossing_number_le α.injective β.injective hφ hinj
    let T : Finset ((Fin m × Fin m) × (Fin n × Fin n)) :=
      (univ : Finset (Fin ((m - 1) / 2) × Fin ((n - 1) / 2))).image fun ij =>
        ((⟨m / 2 + ij.1, by omega⟩, ⟨m - 1, by omega⟩), (⟨n / 2, by omega⟩, ⟨n / 2 + 1 + ij.2, by omega⟩))
    have hT : T.card = (m - 1) / 2 * ((n - 1) / 2) := by
      rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq, and_true, true_and] at h
      have h3 : i = i' := Fin.ext (by omega)
      have h4 : j = j' := Fin.ext (by omega)
      rw [h3, h4]
    have hST : Disjoint S T := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨ij, _, rfl⟩ := mem_image.mp hv'
      obtain ⟨f, hf⟩ := (hS' _ hv).2
      apply hab f
      refine Prod.ext (α.injective ?_) (β.injective ?_)
      · exact (congrArg Prod.fst hf).trans hα.symm
      · exact (congrArg Prod.snd hf).trans hβ.symm
    have hsub : S ∪ T ⊆ balancedRayPairs m ×ˢ balancedRayPairs n := by
      apply union_subset hS
      intro v hv
      obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hv
      have hi := i.2
      have hj := j.2
      rw [mem_product, mem_balancedRayPairs, mem_balancedRayPairs, Fin.mk_lt_mk, Fin.mk_lt_mk]
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩ <;> constructor <;> intro h <;> simp only at h ⊢ <;> omega
    have h2 := card_le_card hsub
    rw [card_union_of_disjoint hST, card_product, Zarankiewicz.balancedRayPairs_card,
      Zarankiewicz.balancedRayPairs_card, hT] at h2
    exact (Nat.add_le_add_right h1 _).trans h2
  · -- the inequality for bipartite graphs
    have h1 := crossing_number_bipartite G hG ((m - 1) / 2) ((n - 1) / 2) (Or.inl (by omega))
    rw [hA, hB] at h1
    obtain ⟨p, hp⟩ : ∃ p, p = (m - 1) / 2 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (n - 1) / 2 := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' = m / 2 := ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q', q' = n / 2 := ⟨_, rfl⟩
    rw [← hp, ← hq] at h1 ⊢
    rw [← hp', ← hq']
    have h2 : (m : ℤ) = p + p' + 1 := by omega
    have h3 : (n : ℤ) = q + q' + 1 := by omega
    have h4 : (Fintype.card E : ℤ) + 1 = m * n := by exact_mod_cast hE
    have h5 : (Fintype.card E : ℤ) = (p + p' + 1) * (q + q' + 1) - 1 := by rw [← h2, ← h3]; linarith
    rw [h5, h2, h3] at h1
    zify
    nlinarith [h1]

end CrossingLemma
