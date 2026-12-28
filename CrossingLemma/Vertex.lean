import CrossingLemma.Potential

/-! The local argument at a vertex of a graph. -/

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170 CrossingLemma.Lines

namespace CrossingLemma

variable {V E : Type} {G : Graph V E}

/-- The other endpoint of an edge at `v`. -/
def other (G : Graph V E) (v : V) (e : E) : V := if G.src e = v then G.dst e else G.src e

theorem other_ne (v : V) (e : E) : other G v e ≠ v := by
  unfold other
  split_ifs with h
  · intro h'; exact G.loopless e (h.trans h'.symm)
  · exact h

theorem other_inj {v : V} {e f : E} (he : At G v e) (hf : At G v f) (h : other G v e = other G v f) : e = f := by
  unfold other at h
  apply G.simple
  split_ifs at h with h1 h2 h2
  · left; exact ⟨h1.trans h2.symm, h⟩
  · right; exact ⟨h1.trans (hf.resolve_left h2).symm, h⟩
  · right; exact ⟨h, (he.resolve_left h1).trans h2.symm⟩
  · left; exact ⟨h, (he.resolve_left h1).trans (hf.resolve_left h2).symm⟩

/-- The value of a function of two variables at an edge. -/
def ev (G : Graph V E) (t : V → ℝ) (g : Fun) (e : E) : ℝ := g (t (G.src e)) (t (G.dst e))

theorem ev_at {t : V → ℝ} {k : ℕ} {g : Fun} (hg : g ∈ Sy k) {v : V} {e : E} (he : At G v e) :
    ev G t g e = g (t v) (t (other G v e)) := by
  unfold ev other
  split_ifs with h
  · rw [h]
  · rw [he.resolve_left h, symm_of_mem hg]

theorem ev_ell_mul {t : V → ℝ} {v : V} {e : E} (he : At G v e) (k : Fun) : ev G t (ell (t v) * k) e = 0 := by
  unfold ev
  simp only [Pi.mul_apply, ell]
  rcases he with h | h <;> rw [h] <;> simp

/-- The chain of the family `φ` at `(x, u)`, multiplied by `g`. -/
def chain (G : Graph V E) (t : V → ℝ) (φ : E → Fun) (g : Fun) (x u : ℝ) : E → ℝ := fun f => ev G t g f * φ f x u

theorem chain_add (t : V → ℝ) (φ : E → Fun) (g g' : Fun) (x u : ℝ) :
    chain G t φ (g + g') x u = chain G t φ g x u + chain G t φ g' x u := by
  funext f; simp only [chain, ev, Pi.add_apply]; ring

theorem chain_smul (t : V → ℝ) (φ : E → Fun) (c : ℝ) (g : Fun) (x u : ℝ) :
    chain G t φ (c • g) x u = c • chain G t φ g x u := by
  funext f; simp only [chain, ev, Pi.smul_apply, smul_eq_mul]; ring

/-- `chain` as a linear map in `g`. -/
def chainL (G : Graph V E) (t : V → ℝ) (φ : E → Fun) (x u : ℝ) : Fun →ₗ[ℝ] (E → ℝ) where
  toFun g := chain G t φ g x u
  map_add' g g' := chain_add t φ g g' x u
  map_smul' c g := chain_smul t φ c g x u

theorem chainL_apply (t : V → ℝ) (φ : E → Fun) (x u : ℝ) (g : Fun) : chainL G t φ x u g = chain G t φ g x u := rfl

variable [Fintype E]

/-- A linear functional of the chains depends on `u` like the family. -/
theorem functional_mem {t : V → ℝ} {φ : E → Fun} {m : ℕ} (h1 : ∀ f, φ f ∈ Sy m) (ℓ : (E → ℝ) →ₗ[ℝ] ℝ) (g : Fun)
    (x : ℝ) : (fun u => ℓ (chain G t φ g x u)) ∈ Pol m := by
  have h : (fun u => ℓ (chain G t φ g x u)) =
      ∑ f, (ev G t g f * ℓ (fun j => if f = j then 1 else 0)) • (φ f x) := by
    funext u
    rw [LinearMap.pi_apply_eq_sum_univ ℓ, Finset.sum_apply]
    apply sum_congr rfl; intro f _
    simp only [chain, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (right_mem (h1 f) x)

/-- `bef` as a linear map. -/
def Form.befL (F : Form G) (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (v : V) (e : E) : (E → ℝ) →ₗ[ℝ] ℝ :=
  ω v - ∑ f, (F.low v e f * endpointSign G v f) • LinearMap.proj f

theorem Form.befL_apply (F : Form G) (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (v : V) (e : E) (z : E → ℝ) :
    F.befL ω v e z = F.bef ω v e z := by
  simp only [Form.befL, Form.bef, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, mul_assoc]

theorem Form.bef_of_zero (F : Form G) (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (v : V) (e : E) (z : E → ℝ)
    (h : ∀ f, At G v f → z f = 0) : F.bef ω v e z = ω v z := by
  unfold Form.bef
  rw [sum_eq_zero, sub_zero]
  intro f _
  by_cases hf : At G v f
  · rw [h f hf]; ring
  · rw [endpointSign_eq_zero G v f hf]; ring

theorem Form.aft_of_zero (F : Form G) (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (v : V) (e : E) (z : E → ℝ)
    (h : ∀ f, At G v f → z f = 0) : F.aft ω v e z = ω v z := by
  unfold Form.aft
  rw [F.bef_of_zero ω v e z h]
  by_cases he : At G v e
  · rw [h e he]; ring
  · rw [endpointSign_eq_zero G v e he]; ring

/-! The edges at a vertex in cyclic order. -/

/-- The edges at `v` in the given order. -/
def Form.place (F : Form G) (v : V) : Fin (Fintype.card (G.IncidentEdge v)) ≃ G.IncidentEdge v :=
  let _ := F.order v
  (Fintype.orderIsoFinOfCardEq (G.IncidentEdge v) rfl).toEquiv

theorem Form.place_lt (F : Form G) (v : V) (i j : Fin (Fintype.card (G.IncidentEdge v))) :
    (F.order v).lt (F.place v i) (F.place v j) ↔ i < j := by
  let _ := F.order v
  exact (Fintype.orderIsoFinOfCardEq (G.IncidentEdge v) rfl).lt_iff_lt

theorem Form.sum_place (F : Form G) (v : V) (a : E → ℝ) (ha : ∀ f, ¬At G v f → a f = 0) :
    ∑ f, a f = ∑ j, a (F.place v j).val := by
  rw [(F.place v).sum_comp (fun f : G.IncidentEdge v => a f.val)]
  rw [← Finset.sum_subtype (univ.filter fun f => At G v f)
    (fun f => by simp only [mem_filter, mem_univ, true_and]; rfl) a, sum_filter]
  apply sum_congr rfl; intro f _
  split_ifs with hf
  · rfl
  · exact ha f hf

theorem Form.low_sum (F : Form G) (v : V) (i : Fin (Fintype.card (G.IncidentEdge v))) (a : E → ℝ)
    (ha : ∀ f, ¬At G v f → a f = 0) :
    ∑ f, F.low v (F.place v i).val f * a f = ∑ j with j < i, a (F.place v j).val := by
  rw [F.sum_place v _ (fun f hf => by rw [ha f hf, mul_zero]), sum_filter]
  apply sum_congr rfl; intro j _
  unfold Form.low
  rw [dite_eq_left (show At G v (F.place v i).val ∧ At G v (F.place v j).val from
    ⟨(F.place v i).property, (F.place v j).property⟩)]
  have h := F.place_lt v j i
  by_cases hji : j < i
  · rw [ite_eq_left hji, ite_eq_left (h.mpr hji), one_mul]
  · rw [ite_eq_right hji, ite_eq_right (fun h' => hji (h.mp h')), zero_mul]

/-- The place with the number `l`, read modulo the degree. -/
def idx (d : ℕ) (hd : 0 < d) (l : ℤ) : Fin d :=
  ⟨(l % d).toNat, by have h1 := Int.emod_lt_of_pos l (show (0 : ℤ) < d by omega); have h2 := Int.emod_nonneg l (show (d : ℤ) ≠ 0 by omega); omega⟩

theorem idx_val (d : ℕ) (hd : 0 < d) (l : ℤ) : ((idx d hd l : ℕ) : ℤ) = l % d :=
  Int.toNat_of_nonneg (Int.emod_nonneg l (by omega))

/-- The edge with the number `l` at `v`. -/
def Form.edge (F : Form G) (v : V) (hd : 0 < Fintype.card (G.IncidentEdge v)) (l : ℤ) : E :=
  (F.place v (idx _ hd l)).val

theorem Form.edge_at (F : Form G) (v : V) (hd : 0 < Fintype.card (G.IncidentEdge v)) (l : ℤ) :
    At G v (F.edge v hd l) := (F.place v (idx _ hd l)).property

theorem Form.exists_edge (F : Form G) (v : V) (hd : 0 < Fintype.card (G.IncidentEdge v)) {e : E} (he : At G v e) :
    ∃ l, F.edge v hd l = e := by
  let i := (F.place v).symm ⟨e, he⟩
  refine ⟨(i : ℕ), ?_⟩
  have h : idx _ hd ((i : ℕ) : ℤ) = i := by
    apply Fin.ext
    have h1 := idx_val _ hd ((i : ℕ) : ℤ)
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)] at h1
    omega
  unfold Form.edge
  rw [h]
  simp [i]

theorem Form.edge_ne (F : Form G) (v : V) (hd : 0 < Fintype.card (G.IncidentEdge v)) {a b : ℤ} (h1 : a < b)
    (h2 : b < a + Fintype.card (G.IncidentEdge v)) : F.edge v hd a ≠ F.edge v hd b := by
  intro h
  have h3 := (F.place v).injective (Subtype.ext h)
  have h4 : a % (Fintype.card (G.IncidentEdge v) : ℤ) = b % (Fintype.card (G.IncidentEdge v) : ℤ) := by
    rw [← idx_val _ hd a, ← idx_val _ hd b, h3]
  have h6 : (Fintype.card (G.IncidentEdge v) : ℤ) ∣ b - a := Int.ModEq.dvd h4
  have h7 := Int.le_of_dvd (by omega) h6
  omega

theorem Form.bef_next (F : Form G) (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (v : V)
    (hd : 0 < Fintype.card (G.IncidentEdge v)) (l : ℤ) (z : E → ℝ) (hz : boundary G z v = 0) :
    F.bef ω v (F.edge v hd (l + 1)) z = F.aft ω v (F.edge v hd l) z := by
  set d := Fintype.card (G.IncidentEdge v) with hdd
  let a : E → ℝ := fun f => endpointSign G v f * z f
  have ha : ∀ f, ¬At G v f → a f = 0 := fun f hf => by simp only [a]; rw [endpointSign_eq_zero G v f hf, zero_mul]
  have h0 : ∑ j, a (F.place v j).val = 0 := by
    rw [← F.sum_place v a ha]
    have := boundary_eq (G := G) z v
    rw [hz] at this; simp only [a]; linarith
  have h1 : ∀ k, F.bef ω v (F.edge v hd k) z = ω v z - ∑ j with j < idx d hd k, a (F.place v j).val := by
    intro k
    unfold Form.bef
    rw [← F.low_sum v _ a ha]; rfl
  unfold Form.aft
  rw [h1, h1, sub_sub]
  congr 1
  have h2 : endpointSign G v (F.edge v hd l) * z (F.edge v hd l) = a (F.place v (idx d hd l)).val := rfl
  have e1 := idx_val d hd l
  have e2 := idx_val d hd (l + 1)
  have hd' : (0 : ℤ) < d := by omega
  have e3 := Int.emod_lt_of_pos l hd'
  have e4 := Int.emod_nonneg l (show (d : ℤ) ≠ 0 by omega)
  have e5 : (l + 1) % d = (l % d + 1) % d := by rw [Int.emod_add_emod]
  have h3 : ∑ j with j < idx d hd l, a (F.place v j).val + a (F.place v (idx d hd l)).val =
      ∑ j with j ≤ idx d hd l, a (F.place v j).val := by
    rw [show (univ.filter fun j => j ≤ idx d hd l) = insert (idx d hd l) (univ.filter fun j => j < idx d hd l) by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]; exact le_iff_eq_or_lt,
      sum_insert (by simp), add_comm]
  rw [h2, h3]
  by_cases h : l % d + 1 < d
  · rw [Int.emod_eq_of_lt (by omega) h] at e5
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]
    omega
  · have h4 : l % d + 1 = d := by omega
    rw [h4, Int.emod_self] at e5
    have h5 : (univ.filter fun j : Fin d => j < idx d hd (l + 1)) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, notMem_empty, iff_false]; omega
    have h6 : (univ.filter fun j : Fin d => j ≤ idx d hd l) = univ := by
      ext j; simp only [mem_filter, mem_univ, true_and, Fin.le_def, iff_true]; have := j.isLt; omega
    rw [h5, h6, sum_empty, h0]

end CrossingLemma
