import CrossingLemma.GridCorner
import CrossingLemma.Vertex

/-! Bipartite graphs: a family that vanishes at all crossings and has trivial motions is zero. -/

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170

namespace CrossingLemma.Grid

open CrossingLemma.Lines (Pol Pol_le Pol_mul Pol_zero Pol_zero_of_finite)

variable {V E : Type} {G : Graph V E}

/-- The point that belongs to an edge: the two numbers at its endpoints, in the coordinates of their classes. -/
def pt (G : Graph V E) (c : V → Bool) (t : V → ℝ) (e : E) : Bool → ℝ :=
  mk (c (G.src e)) (t (G.src e)) (t (G.dst e))

theorem pt_at {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → ℝ) {v : V} {e : E} (he : At G v e) :
    pt G c t e = mk (c v) (t v) (t (other G v e)) := by
  unfold pt other
  split_ifs with h
  · rw [h]
  · have h1 := he.resolve_left h
    have h2 : c (G.src e) = !(c (G.dst e)) := Bool.eq_not_of_ne (hc e)
    rw [h2, mk_not, h1]

theorem other_class {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {v : V} {e : E} (he : At G v e) :
    c (other G v e) = !(c v) := by
  unfold other
  split_ifs with h
  · rw [← h]; exact Bool.eq_not_of_ne (hc e).symm
  · rw [← he.resolve_left h]; exact Bool.eq_not_of_ne (hc e)

/-- The chain of the family `φ` at the point `P`, multiplied by `g`. -/
def chain (G : Graph V E) (c : V → Bool) (t : V → ℝ) (φ : E → Fun) (g : Fun) (P : Bool → ℝ) : E → ℝ :=
  fun f => g (pt G c t f) * φ f P

/-- `chain` as a linear map in `g`. -/
def chainL (G : Graph V E) (c : V → Bool) (t : V → ℝ) (φ : E → Fun) (P : Bool → ℝ) : Fun →ₗ[ℝ] (E → ℝ) where
  toFun g := chain G c t φ g P
  map_add' g g' := by funext f; simp only [chain, Pi.add_apply]; ring
  map_smul' a g := by funext f; simp only [chain, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem chainL_apply (c : V → Bool) (t : V → ℝ) (φ : E → Fun) (P : Bool → ℝ) (g : Fun) :
    chainL G c t φ P g = chain G c t φ g P := rfl

theorem chain_ell {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → ℝ) (φ : E → Fun) (P : Bool → ℝ)
    {v : V} {e : E} (he : At G v e) (k : Fun) : chain G c t φ (ell (c v) (t v) * k) P e = 0 := by
  simp only [chain, Pi.mul_apply, ell]
  rw [pt_at hc t he, mk_self, sub_self, zero_mul, zero_mul]

/-- The numbers at the two ends of an edge, in the first and in the second coordinate. -/
def ea (G : Graph V E) (c : V → Bool) (e : E) (σ : Bool) : V := if c (G.src e) = σ then G.src e else G.dst e

theorem ea_at (c : V → Bool) (e : E) (σ : Bool) : At G (ea G c e σ) e := by
  unfold ea; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ea_class {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (e : E) (σ : Bool) : c (ea G c e σ) = σ := by
  unfold ea; split_ifs with h
  · exact h
  · have := hc e
    revert h this
    cases c (G.src e) <;> cases c (G.dst e) <;> cases σ <;> simp

theorem pt_ea {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → ℝ) (e : E) (σ : Bool) :
    pt G c t e σ = t (ea G c e σ) := by
  have h := pt_at hc t (ea_at (G := G) c e σ)
  rw [ea_class hc] at h
  rw [h, mk_self]

/-- The chains of a family and of its quotient by the two linear factors. -/
theorem chain_quotient {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} {φ φ' : E → Fun}
    (h : ∀ f, φ f = ell true (t (ea G c f true)) * (ell false (t (ea G c f false)) * φ' f)) (h' : Fun)
    (P : Bool → ℝ) :
    chain G c t φ' (ell true (P true) * (ell false (P false) * h')) P = chain G c t φ h' P := by
  funext f
  simp only [chain, h f, Pi.mul_apply, ell]
  rw [pt_ea hc t f true, pt_ea hc t f false]
  ring

variable [Fintype E]

theorem functional_mem {c : V → Bool} {t : V → ℝ} {φ : E → Fun} {σ : Bool} {a b : ℕ} (h1 : ∀ f, φ f ∈ Gr σ a b)
    (ℓ : (E → ℝ) →ₗ[ℝ] ℝ) (g : Fun) (s : ℝ) : (fun u => ℓ (chain G c t φ g (mk σ s u))) ∈ Pol b := by
  have h : (fun u => ℓ (chain G c t φ g (mk σ s u))) =
      ∑ f, (g (pt G c t f) * ℓ (fun j => if f = j then 1 else 0)) • (fun u => φ f (mk σ s u)) := by
    funext u
    rw [LinearMap.pi_apply_eq_sum_univ ℓ, Finset.sum_apply]
    apply sum_congr rfl; intro f _
    simp only [chain, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (other_mem (h1 f) s)

/-- The potential at `v` of a chain with the factor that belongs to `v`. -/
theorem potential_factor {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)} {c : V → Bool} {t : V → ℝ} {φ : E → Fun} {W : Fun →ₗ[ℝ] Fun}
    {v : V} {σ : Bool} {a b : ℕ} (h1 : ∀ f, φ f ∈ Gr σ a b) (hW : ∀ g ∈ Gr σ (a + 1) (b + 1), W g ∈ Gr σ a b)
    (h4 : ∀ u, ∀ h ∈ Gr σ a b, ω v (chain G c t φ (ell σ (t v) * (ell (!σ) u * h)) (mk σ (t v) u)) =
      W (ell σ (t v) * (ell (!σ) u * h)) (mk σ (t v) u)) (u : ℝ) {k : Fun} (hk : k ∈ Gr σ a (b + 1)) :
    ω v (chain G c t φ (ell σ (t v) * k) (mk σ (t v) u)) = W (ell σ (t v) * k) (mk σ (t v) u) := by
  let ρ : Fun →ₗ[ℝ] (ℝ → ℝ) := LinearMap.pi fun u =>
    ((ω v).comp (chainL G c t φ (mk σ (t v) u)) -
      (LinearMap.proj (R := ℝ) (φ := fun _ : Bool → ℝ => ℝ) (mk σ (t v) u)).comp W).comp
        (LinearMap.mulLeft ℝ (ell σ (t v)))
  have hρ : ∀ k u, ρ k u = ω v (chain G c t φ (ell σ (t v) * k) (mk σ (t v) u)) - W (ell σ (t v) * k) (mk σ (t v) u) :=
    fun _ _ => rfl
  have key := zero_count σ (a := a) (b := b) ρ (by
    intro k hk
    have e1 : ρ k = (fun u => ω v (chain G c t φ (ell σ (t v) * k) (mk σ (t v) u))) -
        (fun u => W (ell σ (t v) * k) (mk σ (t v) u)) := rfl
    rw [e1]
    exact Submodule.sub_mem _ (functional_mem h1 _ _ _) (other_mem (hW _ (ell_mul_self σ _ hk)) _)) (by
    intro u h hh
    rw [hρ, h4 u h hh, sub_self]) k hk
  have := congrFun key u
  rw [hρ] at this
  exact sub_eq_zero.mp this

variable [Fintype V]

/-- The values of the family at the edges of `v`, and the potential at `v`. -/
theorem vertex_zero (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} (ht : Function.Injective t) {φ : E → Fun}
    {W : Fun →ₗ[ℝ] Fun} (v : V) {σ : Bool} (hσ : c v = σ) {a b : ℕ} (h1 : ∀ f, φ f ∈ Gr σ a b)
    (h2 : ∀ g ∈ Gr σ (a + 1) (b + 1), ∀ P v, boundary G (chain G c t φ g P) v = 0)
    (h3 : ∀ e f, F.I e f ≠ 0 → φ f (pt G c t e) = 0) (hW : ∀ g ∈ Gr σ (a + 1) (b + 1), W g ∈ Gr σ a b)
    (hopp : ∀ w, c w = !σ → ∀ u, ∀ k ∈ Gr (!σ) b (a + 1),
      ω w (chain G c t φ (ell (!σ) (t w) * k) (mk (!σ) (t w) u)) = W (ell (!σ) (t w) * k) (mk (!σ) (t w) u))
    (hdeg : b + 2 ≤ Fintype.card (G.IncidentEdge v)) :
    (∀ e, At G v e → ∀ u, φ e (mk σ (t v) u) = 0) ∧
      ∀ g ∈ Gr σ (a + 1) (b + 1), ∀ u, ω v (chain G c t φ g (mk σ (t v) u)) = W g (mk σ (t v) u) := by
  have hd : 0 < Fintype.card (G.IncidentEdge v) := by omega
  set d := Fintype.card (G.IncidentEdge v) with hdd
  let R : ℤ → (Fun →ₗ[ℝ] (ℝ → ℝ)) := fun l => LinearMap.pi fun u =>
    (F.befL ω v (F.edge v hd l)).comp (chainL G c t φ (mk σ (t v) u)) -
      (LinearMap.proj (R := ℝ) (φ := fun _ : Bool → ℝ => ℝ) (mk σ (t v) u)).comp W
  have hR : ∀ l g u, R l g u = F.bef ω v (F.edge v hd l) (chain G c t φ g (mk σ (t v) u)) - W g (mk σ (t v) u) := by
    intro l g u
    rw [← F.befL_apply]; rfl
  let x : ℤ → ℝ := fun l => t (other G v (F.edge v hd l))
  have hx : ∀ l, pt G c t (F.edge v hd l) = mk σ (t v) (x l) := by
    intro l; rw [pt_at hc t (F.edge_at v hd l), hσ]
  let ψ : ℤ → ℝ → ℝ := fun l u => endpointSign G v (F.edge v hd l) * φ (F.edge v hd l) (mk σ (t v) u)
  have hj : ∀ l, ∀ g ∈ Gr σ (a + 1) (b + 1), R l g - R (l + 1) g = g (mk σ (t v) (x l)) • ψ l := by
    intro l g hg
    funext u
    rw [Pi.sub_apply, hR, hR, F.bef_next ω v hd l _ (h2 g hg _ _)]
    unfold Form.aft
    simp only [Pi.smul_apply, smul_eq_mul, ψ, chain]
    rw [hx]
    ring
  have key := corner_zero (σ := σ) (a := a) (b := b) (d := d) (x := x) (s := t v) (R := R) (φ := ψ) hdeg
    (by
      intro i j h5 h6 h7
      exact F.edge_ne v hd h5 h6 (other_inj (F.edge_at v hd i) (F.edge_at v hd j) (ht h7)))
    (by
      intro l g hg
      have e1 : R l g = (fun u => F.befL ω v (F.edge v hd l) (chain G c t φ g (mk σ (t v) u))) -
          (fun u => W g (mk σ (t v) u)) := rfl
      rw [e1]
      exact Submodule.sub_mem _ (functional_mem h1 _ _ _) (other_mem (hW _ hg) _))
    (by
      intro l k hk
      have he := F.edge_at v hd l
      set e := F.edge v hd l with hee
      have hg : ell (!σ) (x l) * k ∈ Gr σ (a + 1) (b + 1) := ell_mul_other σ _ hk
      set w := other G v e with hww
      have hw : c w = !σ := by rw [hww, other_class hc he, hσ]
      have hP : mk σ (t v) (x l) = pt G c t e := (hx l).symm
      have h5 : ∑ f, F.I e f * chain G c t φ (ell (!σ) (x l) * k) (mk σ (t v) (x l)) f = 0 := by
        apply sum_eq_zero; intro f _
        by_cases hI : F.I e f = 0
        · rw [hI, zero_mul]
        · simp only [chain]; rw [hP, h3 e f hI, mul_zero, mul_zero]
      have h6 := F.edge_step_zero hω e _ (h2 _ hg (mk σ (t v) (x l))) h5
      -- the corner on the other side of the edge
      have h7 : F.bef ω v e (chain G c t φ (ell (!σ) (x l) * k) (mk σ (t v) (x l))) =
          F.aft ω w e (chain G c t φ (ell (!σ) (x l) * k) (mk σ (t v) (x l))) := by
        rcases he with h | h
        · have h8 : w = G.dst e := by rw [hww]; unfold other; rw [ite_eq_left h]
          rw [h8]; have := h6.1; rwa [h] at this
        · have h8 : w = G.src e := by
            rw [hww]; unfold other; rw [ite_eq_right (fun h' => G.loopless e (h'.trans h.symm))]
          rw [h8]; have := h6.2; rwa [h] at this
      have h8 : mk σ (t v) (x l) = mk (!σ) (t w) (t v) := (mk_not σ (t v) (t w)).symm
      rw [hR, h7, F.aft_of_zero ω _ _ _ (fun f hf => by
        have := chain_ell hc t φ (mk σ (t v) (x l)) hf k
        rw [hw] at this; exact this), h8]
      have h9 := hopp w hw (t v) k (by rwa [Gr_not])
      exact sub_eq_zero.mpr h9)
    hj
  have hφ : ∀ e, At G v e → ∀ u, φ e (mk σ (t v) u) = 0 := by
    intro e he u
    obtain ⟨l, rfl⟩ := F.exists_edge v hd he
    have h5 := congrFun (hj l 1 (one_mem _ _ _)) u
    rw [key l 1 (one_mem _ _ _), key (l + 1) 1 (one_mem _ _ _)] at h5
    simp only [sub_self, Pi.zero_apply, Pi.one_apply, one_smul, ψ] at h5
    have h6 := endpointSign_sq G v _ (F.edge_at v hd l)
    have h7 : endpointSign G v (F.edge v hd l) ≠ 0 := by
      intro h; rw [h] at h6; norm_num at h6
    exact (mul_eq_zero.mp h5.symm).resolve_left h7
  refine ⟨hφ, fun g hg u => ?_⟩
  have h5 := congrFun (key 0 g hg) u
  rw [hR, F.bef_of_zero ω v _ _ (fun f hf => by simp only [chain]; rw [hφ f hf, mul_zero])] at h5
  exact sub_eq_zero.mp h5

/-- Division by the two factors of an edge. -/
theorem exists_div_two {s s' : ℝ} {p q : ℕ} {f : Fun} (hf : f ∈ Gr true (p + 1) (q + 1))
    (ha : ∀ u, f (mk true s u) = 0) (hb : ∀ u, f (mk false s' u) = 0) :
    ∃ f' ∈ Gr true p q, f = ell true s * (ell false s' * f') := by
  obtain ⟨f', hf', rfl⟩ := exists_div true s hf ha
  have hf'' : f' ∈ Gr false (q + 1) p := by rw [← Gr_not false]; exact hf'
  have h1 : (fun u => f' (mk false s' u)) = 0 := by
    apply Pol_zero_of_finite (other_mem hf'' s') {s}
    intro u hu
    rw [mem_singleton] at hu
    have h2 := hb u
    simp only [Pi.mul_apply, ell] at h2
    rw [show mk false s' u true = u from mk_other false s' u] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hu))
  obtain ⟨f'', hf2, rfl⟩ := exists_div false s' hf'' (fun u => congrFun h1 u)
  exact ⟨f'', by rw [← Gr_not true]; exact hf2, rfl⟩

/-- The vertices of both classes. -/
theorem both_classes (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} (ht : Function.Injective t) {p q : ℕ}
    {φ : E → Fun} (h1 : ∀ f, φ f ∈ Gr true p q)
    (h2 : ∀ g ∈ Gr true (p + 1) (q + 1), ∀ P v, boundary G (chain G c t φ g P) v = 0)
    (h3 : ∀ e f, F.I e f ≠ 0 → φ f (pt G c t e) = 0) {W : Fun →ₗ[ℝ] Fun}
    (hW : ∀ g ∈ Gr true (p + 1) (q + 1), W g ∈ Gr true p q)
    (h4 : ∀ v u, ∀ h ∈ Gr true p q,
      ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h))
        (mk (c v) (t v) u)) =
      W (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u))
    (hdt : ∀ v, c v = true → q + 2 ≤ Fintype.card (G.IncidentEdge v))
    (hdf : ∀ v, c v = false → p + 2 ≤ Fintype.card (G.IncidentEdge v)) (v : V) :
    (∀ e, At G v e → ∀ u, φ e (mk (c v) (t v) u) = 0) ∧
      ∀ g ∈ Gr true (p + 1) (q + 1), ∀ u, ω v (chain G c t φ g (mk (c v) (t v) u)) = W g (mk (c v) (t v) u) := by
  have e1 : ∀ a b, Gr false b a = Gr true a b := fun a b => Gr_not true a b
  -- the potentials of the chains with the factor of the vertex
  have hT : ∀ w, c w = true → ∀ u, ∀ k ∈ Gr true p (q + 1),
      ω w (chain G c t φ (ell true (t w) * k) (mk true (t w) u)) = W (ell true (t w) * k) (mk true (t w) u) := by
    intro w hw u k hk
    apply potential_factor (σ := true) (a := p) (b := q) h1 hW _ u hk
    intro u h hh
    have := h4 w u h hh
    rwa [hw] at this
  have hF : ∀ w, c w = false → ∀ u, ∀ k ∈ Gr false q (p + 1),
      ω w (chain G c t φ (ell false (t w) * k) (mk false (t w) u)) = W (ell false (t w) * k) (mk false (t w) u) := by
    intro w hw u k hk
    apply potential_factor (σ := false) (a := q) (b := p) (fun f => by rw [e1]; exact h1 f)
      (fun g hg => by rw [e1] at hg ⊢; exact hW g hg) _ u hk
    intro u h hh
    have := h4 w u h (by rwa [e1] at hh)
    rw [hw, mul_left_comm] at this
    exact this
  cases hv : c v with
  | true =>
    exact vertex_zero F hω hc ht v hv (a := p) (b := q) h1 h2 h3 hW (fun w hw => hF w hw) (hdt v hv)
  | false =>
    have := vertex_zero F hω hc ht v hv (a := q) (b := p) (φ := φ) (W := W) (fun f => by rw [e1]; exact h1 f)
      (fun g hg => h2 g (by rwa [e1] at hg)) h3 (fun g hg => by rw [e1] at hg ⊢; exact hW g hg)
      (fun w hw => hT w hw) (hdf v hv)
    exact ⟨this.1, fun g hg => this.2 g (by rwa [e1])⟩

theorem ell_pair (σ : Bool) (P : Bool → ℝ) (h : Fun) :
    ell σ (P σ) * (ell (!σ) (P (!σ)) * h) = ell true (P true) * (ell false (P false) * h) := by
  cases σ
  · exact mul_left_comm _ _ _
  · rfl

/-- A family that vanishes at all crossings and has trivial motions is zero. -/
theorem family_zero (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} (ht : Function.Injective t) (p : ℕ) :
    ∀ q, ∀ φ : E → Fun, (∀ f, φ f ∈ Gr true p q) →
    (∀ g ∈ Gr true (p + 1) (q + 1), ∀ P v, boundary G (chain G c t φ g P) v = 0) →
    (∀ e f, F.I e f ≠ 0 → φ f (pt G c t e) = 0) →
    (∃ H : Fun →ₗ[ℝ] Fun, (∀ h ∈ Gr true p q, H h ∈ Gr true (p + 1) (q + 1)) ∧ ∀ v u, ∀ h ∈ Gr true p q,
      ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h))
        (mk (c v) (t v) u)) = H h (mk (c v) (t v) u)) →
    (∀ v, c v = true → q + 2 ≤ Fintype.card (G.IncidentEdge v)) →
    (∀ v, c v = false → p + 2 ≤ Fintype.card (G.IncidentEdge v)) → ∀ f, φ f = 0 := by
  have main : ∀ p q, ∀ φ : E → Fun, (∀ f, φ f ∈ Gr true p q) →
      (∀ g ∈ Gr true (p + 1) (q + 1), ∀ P v, boundary G (chain G c t φ g P) v = 0) →
      (∀ e f, F.I e f ≠ 0 → φ f (pt G c t e) = 0) →
      (∃ H : Fun →ₗ[ℝ] Fun, (∀ h ∈ Gr true p q, H h ∈ Gr true (p + 1) (q + 1)) ∧ ∀ v u, ∀ h ∈ Gr true p q,
        ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h))
          (mk (c v) (t v) u)) = H h (mk (c v) (t v) u)) →
      (∀ v, c v = true → q + 2 ≤ Fintype.card (G.IncidentEdge v)) →
      (∀ v, c v = false → p + 2 ≤ Fintype.card (G.IncidentEdge v)) →
      ∃ W : Fun →ₗ[ℝ] Fun, (∀ g ∈ Gr true (p + 1) (q + 1), W g ∈ Gr true p q) ∧ ∀ v,
        (∀ e, At G v e → ∀ u, φ e (mk (c v) (t v) u) = 0) ∧
        ∀ g ∈ Gr true (p + 1) (q + 1), ∀ u, ω v (chain G c t φ g (mk (c v) (t v) u)) = W g (mk (c v) (t v) u) := by
    intro p q φ h1 h2 h3 h4 hdt hdf
    obtain ⟨H, hH, h4⟩ := h4
    obtain ⟨W, hW, hWH⟩ := exchange_surj true H hH
    refine ⟨W, hW, both_classes F hω hc ht h1 h2 h3 hW (fun v u h hh => ?_) hdt hdf⟩
    rw [h4 v u h hh]
    exact (hWH (mk (c v) (t v) u) h hh).symm
  have hends : ∀ (φ : E → Fun), (∀ v, ∀ e, At G v e → ∀ u, φ e (mk (c v) (t v) u) = 0) → ∀ f σ u,
      φ f (mk σ (t (ea G c f σ)) u) = 0 := by
    intro φ h f σ u
    have := h (ea G c f σ) f (ea_at c f σ) u
    rwa [ea_class hc] at this
  induction p with
  | zero =>
    intro q φ h1 h2 h3 h4 hdt hdf
    obtain ⟨W, hW, hv⟩ := main 0 q φ h1 h2 h3 h4 hdt hdf
    exact fun f => eq_zero_of_zero true _ (h1 f) (hends φ (fun v => (hv v).1) f true)
  | succ p ih =>
    intro q φ h1 h2 h3 h4 hdt hdf
    obtain ⟨W, hW, hv⟩ := main (p + 1) q φ h1 h2 h3 h4 hdt hdf
    have hz := hends φ (fun v => (hv v).1)
    cases q with
    | zero =>
      exact fun f => eq_zero_of_zero false _ (by rw [← Gr_not false]; exact h1 f) (hz f false)
    | succ q =>
      choose φ' hφ' hq using fun f => exists_div_two (h1 f) (hz f true) (hz f false)
      have hle : Gr true p q ≤ Gr true (p + 1 + 1) (q + 1 + 1) := Gr_le true (by omega) (by omega)
      have h0 := ih q φ' hφ' (by
        intro g hg P v
        let W' : Fun →ₗ[ℝ] Fun := LinearMap.pi fun P =>
          (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v).comp ((boundaryLinear G).comp (chainL G c t φ' P))
        have hW' : ∀ g P, W' g P = boundary G (chain G c t φ' g P) v := fun _ _ => rfl
        have h5 := exchange_inj true W' (by
          intro g _
          have h6 : W' g = ∑ f, (g (pt G c t f) *
              ((if G.dst f = v then 1 else 0) - (if G.src f = v then 1 else 0))) • φ' f := by
            funext P
            rw [hW', Finset.sum_apply]
            unfold boundary
            apply sum_congr rfl; intro f _
            simp only [chain, Pi.smul_apply, smul_eq_mul]; ring
          rw [h6]
          exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (hφ' f)) (by
          intro P h hh
          rw [hW']
          exact (congrArg (fun z => boundary G z v) (chain_quotient hc hq h P)).trans (h2 h (hle hh) P v)) g hg
        rw [← hW', h5]; rfl) (by
        intro e f hI
        have h5 := h3 e f hI
        have h6 := F.indep e f hI
        rw [hq f] at h5
        simp only [Pi.mul_apply, ell, pt_ea hc] at h5
        have h7 : ∀ σ, t (ea G c f σ) - t (ea G c e σ) ≠ 0 := by
          intro σ h8
          have h9 : ea G c f σ = ea G c e σ := ht (sub_eq_zero.mp h8)
          exact h6 (ea G c e σ) (ea_at c e σ) (h9 ▸ ea_at c f σ)
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left (h7 true))).resolve_left (h7 false)))
        ⟨W, fun h hh => hW h (hle hh), fun v u h hh => by
          rw [chain_quotient hc hq]
          exact (hv v).2 h (hle hh) u⟩ (fun v hc' => by have := hdt v hc'; omega)
        (fun v hc' => by have := hdf v hc'; omega)
      intro f
      rw [hq f, h0 f, mul_zero, mul_zero]

end CrossingLemma.Grid
