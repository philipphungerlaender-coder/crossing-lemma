import CrossingLemma.Vertex

/-! A family that vanishes at all crossings and has trivial motions is zero. -/

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170 CrossingLemma.Lines

namespace CrossingLemma

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E]

section Local

variable (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
  (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
  {t : V → ℝ} (ht : Function.Injective t) {m : ℕ} {φ : E → Fun} (h1 : ∀ f, φ f ∈ Sy m)
  (h2 : ∀ g ∈ Sy (m + 2), ∀ x u v, boundary G (chain G t φ g x u) v = 0)
  (h3 : ∀ e f, F.I e f ≠ 0 → φ f (t (G.src e)) (t (G.dst e)) = 0)
  {W : Fun →ₗ[ℝ] Fun} (hW : ∀ g ∈ Sy (m + 2), W g ∈ Sy m)
  (h4 : ∀ v u, ∀ h ∈ Sy m, ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) =
    W (ell (t v) * (ell u * h)) (t v) u)

omit [Fintype V] in
include h1 hW h4 in
theorem potential_factor (v : V) (u : ℝ) {k : Fun} (hk : k ∈ Sy (m + 1)) :
    ω v (chain G t φ (ell (t v) * k) (t v) u) = W (ell (t v) * k) (t v) u := by
  let ρ : Fun →ₗ[ℝ] (ℝ → ℝ) := LinearMap.pi fun u =>
    ((ω v).comp (chainL G t φ (t v) u) - (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) u).comp
      ((LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ → ℝ) (t v)).comp W)).comp (LinearMap.mulLeft ℝ (ell (t v)))
  have hρ : ∀ k u, ρ k u = ω v (chain G t φ (ell (t v) * k) (t v) u) - W (ell (t v) * k) (t v) u := fun _ _ => rfl
  have key := zero_count (m := m) ρ (by
    intro k hk
    have e1 : ρ k = (fun u => ω v (chain G t φ (ell (t v) * k) (t v) u)) - W (ell (t v) * k) (t v) := rfl
    rw [e1]
    exact Submodule.sub_mem _ (functional_mem h1 _ _ _) (right_mem (hW _ (ell_mul_mem _ hk)) _)) (by
    intro u h hh
    rw [hρ, h4 v u h hh, sub_self]) k hk
  have := congrFun key u
  rw [hρ] at this
  exact sub_eq_zero.mp this

include hω ht h1 h2 h3 hW h4 in
/-- The values of the family at the edges of `v`, and the potential at `v`. -/
theorem vertex_zero (v : V) (hdeg : m + 2 ≤ Fintype.card (G.IncidentEdge v)) :
    (∀ e, At G v e → ∀ u, φ e (t v) u = 0) ∧
      ∀ g ∈ Sy (m + 2), ∀ u, ω v (chain G t φ g (t v) u) = W g (t v) u := by
  have hd : 0 < Fintype.card (G.IncidentEdge v) := by omega
  set d := Fintype.card (G.IncidentEdge v) with hdd
  let R : ℤ → (Fun →ₗ[ℝ] (ℝ → ℝ)) := fun l => LinearMap.pi fun u =>
    (F.befL ω v (F.edge v hd l)).comp (chainL G t φ (t v) u) -
      (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) u).comp
        ((LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ → ℝ) (t v)).comp W)
  have hR : ∀ l g u, R l g u = F.bef ω v (F.edge v hd l) (chain G t φ g (t v) u) - W g (t v) u := by
    intro l g u
    rw [← F.befL_apply]; rfl
  let x : ℤ → ℝ := fun l => t (other G v (F.edge v hd l))
  let ψ : ℤ → ℝ → ℝ := fun l u => endpointSign G v (F.edge v hd l) * φ (F.edge v hd l) (t v) u
  have hj : ∀ l, ∀ g ∈ Sy (m + 2), R l g - R (l + 1) g = g (t v) (x l) • ψ l := by
    intro l g hg
    funext u
    rw [Pi.sub_apply, hR, hR, F.bef_next ω v hd l _ (h2 g hg _ _ _)]
    unfold Form.aft
    simp only [Pi.smul_apply, smul_eq_mul, ψ, x, chain]
    rw [ev_at hg (F.edge_at v hd l)]
    ring
  have key := corner_zero (m := m) (d := d) (x := x) (s := t v) (R := R) (φ := ψ) hdeg
    (by
      intro a b h5 h6 h7
      exact F.edge_ne v hd h5 h6 (other_inj (F.edge_at v hd a) (F.edge_at v hd b) (ht h7)))
    (fun a h => other_ne v _ (ht h))
    (by
      intro l g hg
      have e1 : R l g = (fun u => F.befL ω v (F.edge v hd l) (chain G t φ g (t v) u)) - W g (t v) := rfl
      rw [e1]
      exact Submodule.sub_mem _ (functional_mem h1 _ _ _) (right_mem (hW _ hg) _))
    (by
      intro l k hk
      funext u
      rw [hR, F.bef_of_zero ω v _ _ (fun f hf => by simp only [chain]; rw [ev_ell_mul hf, zero_mul]),
        potential_factor h1 hW h4 v u hk, sub_self]; rfl)
    (by
      intro l k hk
      have he := F.edge_at v hd l
      set e := F.edge v hd l with hee
      have hg : ell (x l) * k ∈ Sy (m + 2) := ell_mul_mem _ hk
      have h5 : ∑ f, F.I e f * chain G t φ (ell (x l) * k) (t v) (x l) f = 0 := by
        apply sum_eq_zero; intro f _
        by_cases hI : F.I e f = 0
        · rw [hI, zero_mul]
        · have h6 := h3 e f hI
          have h7 : φ f (t v) (x l) = 0 := by
            rcases he with h | h
            · have h8 : other G v e = G.dst e := by unfold other; rw [ite_eq_left h]
              simp only [x]; rw [← hee, h8, ← h]; exact h6
            · have h8 : other G v e = G.src e := by
                unfold other; rw [ite_eq_right (fun h' => G.loopless e (h'.trans h.symm))]
              simp only [x]; rw [← hee, h8, ← h, symm_of_mem (h1 f)]; exact h6
          simp only [chain]; rw [h7, mul_zero, mul_zero]
      have h6 := F.edge_step_zero hω e _ (h2 _ hg (t v) (x l)) h5
      -- the corner on the other side of the edge
      have h7 : F.bef ω v e (chain G t φ (ell (x l) * k) (t v) (x l)) =
          F.aft ω (other G v e) e (chain G t φ (ell (x l) * k) (t v) (x l)) := by
        rcases he with h | h
        · have h8 : other G v e = G.dst e := by unfold other; rw [ite_eq_left h]
          rw [h8]; have := h6.1; rwa [h] at this
        · have h8 : other G v e = G.src e := by
            unfold other; rw [ite_eq_right (fun h' => G.loopless e (h'.trans h.symm))]
          rw [h8]; have := h6.2; rwa [h] at this
      have h8 : chain G t φ (ell (x l) * k) (t v) (x l) = chain G t φ (ell (t (other G v e)) * k) (t (other G v e)) (t v) := by
        funext f; simp only [chain]; rw [symm_of_mem (h1 f)]
      rw [hR, h7, F.aft_of_zero ω _ _ _ (fun f hf => by simp only [chain]; rw [ev_ell_mul hf, zero_mul]), h8,
        potential_factor h1 hW h4 _ _ hk, symm_of_mem (hW _ (ell_mul_mem _ hk)), sub_self])
    hj
  have hφ : ∀ e, At G v e → ∀ u, φ e (t v) u = 0 := by
    intro e he u
    obtain ⟨l, rfl⟩ := F.exists_edge v hd he
    have h5 := congrFun (hj l 1 (one_mem _)) u
    rw [key l 1 (one_mem _), key (l + 1) 1 (one_mem _)] at h5
    simp only [sub_self, Pi.zero_apply, Pi.one_apply, one_smul, ψ] at h5
    have h6 := endpointSign_sq G v _ (F.edge_at v hd l)
    have h7 : endpointSign G v (F.edge v hd l) ≠ 0 := by
      intro h; rw [h] at h6; norm_num at h6
    exact (mul_eq_zero.mp h5.symm).resolve_left h7
  refine ⟨hφ, fun g hg u => ?_⟩
  have h5 := congrFun (key 0 g hg) u
  rw [hR, F.bef_of_zero ω v _ _ (fun f hf => by simp only [chain]; rw [hφ f hf, mul_zero])] at h5
  exact sub_eq_zero.mp h5

end Local

theorem vanish_right {a b : ℝ} (hab : a ≠ b) {k : ℕ} {f : Fun} (hf : f ∈ Sy k) (h : ∀ v, (ell a * f) b v = 0) :
    ∀ v, f b v = 0 := by
  have h1 := Pol_zero_of_finite (right_mem hf b) {a} (by
    intro v hv
    rw [mem_singleton] at hv
    have h2 := h v
    simp only [Pi.mul_apply, ell] at h2
    exact (mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr (Ne.symm hv))))
  exact fun v => congrFun h1 v

theorem zero_of_two {a b : ℝ} (hab : a ≠ b) {f : Fun} (hf : f ∈ Sy 1) (ha : ∀ v, f a v = 0)
    (hb : ∀ v, f b v = 0) : f = 0 := by
  obtain ⟨f', hf', rfl⟩ := exists_div a 0 hf ha
  rw [eq_zero_of_zero hf' (vanish_right hab hf' hb), mul_zero]

theorem exists_div_two {a b : ℝ} (hab : a ≠ b) {m : ℕ} {f : Fun} (hf : f ∈ Sy (m + 2)) (ha : ∀ v, f a v = 0)
    (hb : ∀ v, f b v = 0) : ∃ f' ∈ Sy m, f = ell a * (ell b * f') := by
  obtain ⟨f', hf', rfl⟩ := exists_div a (m + 1) hf ha
  obtain ⟨f'', hf'', rfl⟩ := exists_div b m hf' (vanish_right hab hf' hb)
  exact ⟨f'', hf'', rfl⟩

omit [Fintype V] [Fintype E] in
/-- The chains of a family and of its quotient by the two linear factors. -/
theorem chain_quotient {t : V → ℝ} {φ φ' : E → Fun}
    (h : ∀ f, φ f = ell (t (G.src f)) * (ell (t (G.dst f)) * φ' f)) (h' : Fun) (x u : ℝ) :
    chain G t φ' (ell x * (ell u * h')) x u = chain G t φ h' x u := by
  funext f
  simp only [chain, ev, h f, Pi.mul_apply]
  have := ell_swap x u (t (G.src f)) (t (G.dst f))
  linear_combination (h' (t (G.src f)) (t (G.dst f)) * φ' f x u) * this

/-- A family that vanishes at all crossings and has trivial motions is zero. -/
theorem family_zero (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {t : V → ℝ} (ht : Function.Injective t) (m : ℕ) : ∀ φ : E → Fun, (∀ f, φ f ∈ Sy m) →
    (∀ g ∈ Sy (m + 2), ∀ x u v, boundary G (chain G t φ g x u) v = 0) →
    (∀ e f, F.I e f ≠ 0 → φ f (t (G.src e)) (t (G.dst e)) = 0) →
    (∃ H : Fun →ₗ[ℝ] Fun, (∀ h ∈ Sy m, H h ∈ Sy (m + 2)) ∧ ∀ v u, ∀ h ∈ Sy m,
      ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) = H h (t v) u) →
    (∀ v, m + 2 ≤ Fintype.card (G.IncidentEdge v)) → ∀ f, φ f = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro φ h1 h2 h3 h4 hdeg
    obtain ⟨H, hH, h4⟩ := h4
    obtain ⟨W, hW, hWH⟩ := exchange_surj H hH
    have h4' : ∀ v u, ∀ h ∈ Sy m, ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) =
        W (ell (t v) * (ell u * h)) (t v) u := fun v u h hh => by rw [h4 v u h hh, hWH _ _ h hh]
    have hv := fun v => vertex_zero F hω ht h1 h2 h3 hW h4' v (hdeg v)
    have hne : ∀ f, t (G.src f) ≠ t (G.dst f) := fun f h => G.loopless f (ht h)
    have ha : ∀ f v, φ f (t (G.src f)) v = 0 := fun f v => (hv _).1 f (Or.inl rfl) v
    have hb : ∀ f v, φ f (t (G.dst f)) v = 0 := fun f v => (hv _).1 f (Or.inr rfl) v
    match m, ih, h1, h2, h3, hdeg, hW, hv with
    | 0, _, h1, _, _, _, _, _ => exact fun f => eq_zero_of_zero (h1 f) (ha f)
    | 1, _, h1, _, _, _, _, _ => exact fun f => zero_of_two (hne f) (h1 f) (ha f) (hb f)
    | m + 2, ih, h1, h2, h3, hdeg, hW, hv =>
      choose φ' hφ' hq using fun f => exists_div_two (hne f) (h1 f) (ha f) (hb f)
      have hle : Sy m ≤ Sy (m + 2 + 2) := Sy_le (by omega)
      have h0 := ih m (by omega) φ' hφ' (by
        intro g hg x u v
        let W' : Fun →ₗ[ℝ] Fun := LinearMap.pi fun x => LinearMap.pi fun u =>
          (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v).comp ((boundaryLinear G).comp (chainL G t φ' x u))
        have hW' : ∀ g x u, W' g x u = boundary G (chain G t φ' g x u) v := fun _ _ _ => rfl
        have h5 := exchange_inj W' (by
          intro g _
          have h6 : W' g = ∑ f, (ev G t g f *
              ((if G.dst f = v then 1 else 0) - (if G.src f = v then 1 else 0))) • φ' f := by
            funext x u
            rw [hW', Finset.sum_apply, Finset.sum_apply]
            unfold boundary
            apply sum_congr rfl; intro f _
            simp only [chain, Pi.smul_apply, smul_eq_mul]; ring
          rw [h6]
          exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (hφ' f)) (by
          intro x u h hh
          rw [hW', chain_quotient hq]
          exact h2 h (hle hh) x u v) g hg
        rw [← hW', h5]; rfl) (by
        intro e f hI
        have h5 := h3 e f hI
        have h6 := F.indep e f hI
        rw [hq f] at h5
        simp only [Pi.mul_apply] at h5
        have h7 : ∀ a b, At G a f → At G b e → t a - t b ≠ 0 := by
          intro a b h8 h9 h10
          have : a = b := ht (sub_eq_zero.mp h10)
          subst this
          exact h6 a h9 h8
        have h8 : ∀ a, At G a f → ell (t a) (t (G.src e)) (t (G.dst e)) ≠ 0 := fun a h9 =>
          mul_ne_zero (h7 _ _ h9 (Or.inl rfl)) (h7 _ _ h9 (Or.inr rfl))
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left (h8 _ (Or.inl rfl)))).resolve_left
          (h8 _ (Or.inr rfl))))
        ⟨W, fun h hh => hW h (hle hh), fun v u h hh => by
          rw [chain_quotient hq]
          exact (hv v).2 h (hle hh) u⟩ (fun v => by have := hdeg v; omega)
      intro f
      rw [hq f, h0 f, mul_zero, mul_zero]

end CrossingLemma
