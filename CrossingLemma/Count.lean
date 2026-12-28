import CrossingLemma.Motions

/-! The number of crossings of a graph with minimum degree at least `r`. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170 CrossingLemma.Lines

namespace CrossingLemma

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E]

/-- The family of functions that belongs to `N` admissible chains. -/
def family (G : Graph V E) (t : V → ℝ) (r : ℕ) {N : ℕ} (b : Fin N → Fun) :
    (Fin N → adm G t r) →ₗ[ℝ] (E → Fun) where
  toFun P f := ∑ j, (P j).val f • b j
  map_add' P Q := by
    funext f; simp only [Pi.add_apply, Submodule.coe_add, add_smul, sum_add_distrib]
  map_smul' c P := by
    funext f; simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

theorem family_apply (t : V → ℝ) (r : ℕ) {N : ℕ} (b : Fin N → Fun) (P : Fin N → adm G t r) (f : E) (x u : ℝ) :
    family G t r b P f x u = ∑ j, (P j).val f * b j x u := by
  change (∑ j, (P j).val f • b j) x u = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem family_mem {t : V → ℝ} {r m : ℕ} {N : ℕ} {b : Fin N → Fun} (hb : ∀ j, b j ∈ Sy m)
    (P : Fin N → adm G t r) (f : E) : family G t r b P f ∈ Sy m := by
  change (∑ j, (P j).val f • b j) ∈ Sy m
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb j)

theorem family_boundary {t : V → ℝ} {r : ℕ} {N : ℕ} (b : Fin N → Fun) (P : Fin N → adm G t r) {g : Fun}
    (hg : g ∈ Sy r) (x u : ℝ) (v : V) : boundary G (chain G t (family G t r b P) g x u) v = 0 := by
  have h1 : ∀ f, chain G t (family G t r b P) g x u f = ∑ j, b j x u * (ev G t g f * (P j).val f) := by
    intro f
    simp only [chain, family_apply, mul_sum]
    apply sum_congr rfl; intro j _; ring
  have h2 : boundary G (chain G t (family G t r b P) g x u) v =
      ∑ j, b j x u * boundary G (fun f => ev G t g f * (P j).val f) v := by
    unfold boundary
    simp_rw [h1, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro f _
    ring
  rw [h2]
  exact sum_eq_zero fun j _ => by rw [boundary_of_adm (P j).property hg, mul_zero]

/-- The factor that vanishes exactly for edges with a common endpoint. -/
def coll (G : Graph V E) (t : V → ℝ) (e f : E) : ℝ := ev G t (ell (t (G.src e)) * ell (t (G.dst e))) f

theorem coll_eq (t : V → ℝ) (e f : E) : coll G t e f = ∑ k, ev G t (facA k) e * ev G t (facB k) f :=
  ell_mul_ell_apply _ _ _ _

theorem coll_common {t : V → ℝ} {e f : E} {v : V} (he : At G v e) (hf : At G v f) : coll G t e f = 0 := by
  unfold coll
  rcases he with h | h
  · rw [h]; exact ev_ell_mul hf _
  · rw [h, mul_comm]; exact ev_ell_mul hf _

theorem coll_ne {t : V → ℝ} (ht : Function.Injective t) {e f : E} (h : ∀ v, At G v e → ¬At G v f) :
    coll G t e f ≠ 0 := by
  unfold coll ev
  simp only [Pi.mul_apply, ell]
  have h1 : ∀ a b, At G a e → At G b f → t a - t b ≠ 0 := by
    intro a b ha hb hab
    have : a = b := ht (sub_eq_zero.mp hab)
    subst this
    exact h a ha hb
  exact mul_ne_zero (mul_ne_zero (h1 _ _ (Or.inl rfl) (Or.inl rfl)) (h1 _ _ (Or.inl rfl) (Or.inr rfl)))
    (mul_ne_zero (h1 _ _ (Or.inr rfl) (Or.inl rfl)) (h1 _ _ (Or.inr rfl) (Or.inr rfl)))

theorem Form.J_coll (F : Form G) (t : V → ℝ) (e f : E) : F.J e f * coll G t e f = F.I e f * coll G t e f := by
  unfold Form.J
  by_cases h : ∃ v, At G v e ∧ At G v f
  · obtain ⟨v, he, hf⟩ := h
    rw [coll_common he hf, mul_zero, mul_zero]
  · push Not at h
    rw [sum_eq_zero, mul_zero, add_zero]
    intro v _
    by_cases he : At G v e
    · rw [endpointSign_eq_zero G v f (h v he)]; ring
    · rw [endpointSign_eq_zero G v e he]; ring

theorem ev_family (t : V → ℝ) (r : ℕ) {N : ℕ} (b : Fin N → Fun) (P : Fin N → adm G t r) (e f : E) :
    ev G t (family G t r b P f) e = ∑ j, (P j).val f * ev G t (b j) e := family_apply t r b P f _ _

/-- The families are isotropic. -/
theorem Form.isotropic (F : Form G) (hP : F.Pairs) {t : V → ℝ} {m N : ℕ} {b : Fin N → Fun} (hb : ∀ j, b j ∈ Sy m)
    (P P' : Fin N → adm G t (m + 2)) :
    ∑ e, ∑ f, F.I e f * coll G t e f * (ev G t (family G t (m + 2) b P f) e * ev G t (family G t (m + 2) b P' e) f)
      = 0 := by
  have h1 : ∀ k i j, ∑ e, ∑ f, F.J e f * (ev G t (facA k * b i) e * (P' j).val e) *
      (ev G t (facB k * b j) f * (P i).val f) = 0 := by
    intro k i j
    apply hP
    · intro v
      exact boundary_of_adm (P' j).property (by rw [add_comm]; exact mul_mem (facA_mem k) (hb i)) v
    · intro v
      exact boundary_of_adm (P i).property (by rw [add_comm]; exact mul_mem (facB_mem k) (hb j)) v
  have h2 : ∀ e f, F.I e f * coll G t e f *
      (ev G t (family G t (m + 2) b P f) e * ev G t (family G t (m + 2) b P' e) f) =
      ∑ k, ∑ i, ∑ j, F.J e f * (ev G t (facA k * b i) e * (P' j).val e) *
        (ev G t (facB k * b j) f * (P i).val f) := by
    intro e f
    rw [← F.J_coll, coll_eq, ev_family, ev_family, sum_mul_sum, mul_assoc, sum_mul, mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro j _
    simp only [ev, Pi.mul_apply]
    ring
  simp_rw [h2]
  calc ∑ e, ∑ f, ∑ k, ∑ i, ∑ j, F.J e f * (ev G t (facA k * b i) e * (P' j).val e) *
        (ev G t (facB k * b j) f * (P i).val f)
      = ∑ k, ∑ i, ∑ j, ∑ e, ∑ f, F.J e f * (ev G t (facA k * b i) e * (P' j).val e) *
        (ev G t (facB k * b j) f * (P i).val f) := by
        simp_rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin 6))),
          sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin N)))]
    _ = 0 := by
        apply sum_eq_zero; intro k _
        apply sum_eq_zero; intro i _
        apply sum_eq_zero; intro j _
        exact h1 k i j

/-- The ordered pairs of edges with a nonzero intersection number. -/
abbrev Form.Pairing (F : Form G) := {ef : E × E // F.I ef.1 ef.2 ≠ 0}

/-- The values of a family at these pairs. -/
def Form.eval (F : Form G) (t : V → ℝ) (r : ℕ) {N : ℕ} (b : Fin N → Fun) :
    (Fin N → adm G t r) →ₗ[ℝ] (F.Pairing → ℝ) where
  toFun P ef := ev G t (family G t r b P ef.val.2) ef.val.1
  map_add' P Q := by funext ef; simp only [ev, map_add, Pi.add_apply]
  map_smul' c P := by funext ef; simp only [ev, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- The image has at most half of the dimension. -/
theorem Form.finrank_eval (F : Form G) (hP : F.Pairs) {t : V → ℝ} (ht : Function.Injective t) {m N : ℕ}
    {b : Fin N → Fun} (hb : ∀ j, b j ∈ Sy m) :
    2 * finrank ℝ (LinearMap.range (F.eval t (m + 2) b)) ≤ Fintype.card F.Pairing := by
  let sw : F.Pairing → F.Pairing := fun ef => ⟨(ef.val.2, ef.val.1), by
    rw [F.swap]; exact neg_ne_zero.mpr ef.property⟩
  let c : F.Pairing → ℝ := fun ef => F.I ef.val.1 ef.val.2 * coll G t ef.val.1 ef.val.2
  have hc : ∀ ef, c ef ≠ 0 := fun ef => mul_ne_zero ef.property (coll_ne ht (F.indep _ _ ef.property))
  let τ : (F.Pairing → ℝ) →ₗ[ℝ] (F.Pairing → ℝ) :=
    { toFun := fun a ef => c ef * a (sw ef)
      map_add' := by intro a a'; funext ef; simp only [Pi.add_apply, mul_add]
      map_smul' := by intro s a; funext ef; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hτ : Function.Injective τ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    funext ef
    have h1 := congrFun ha (sw ef)
    exact (mul_eq_zero.mp h1).resolve_left (hc _)
  set R := LinearMap.range (F.eval t (m + 2) b) with hR
  have hdis : Disjoint R (R.map τ) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨P, rfl⟩ ⟨_, ⟨P', rfl⟩, hx⟩
    have h1 : ∑ ef : F.Pairing, F.eval t (m + 2) b P ef * F.eval t (m + 2) b P ef = 0 := by
      have h2 := F.isotropic hP hb P P'
      rw [← Fintype.sum_prod_type (f := fun ef : E × E => F.I ef.1 ef.2 * coll G t ef.1 ef.2 *
        (ev G t (family G t (m + 2) b P ef.2) ef.1 * ev G t (family G t (m + 2) b P' ef.1) ef.2))] at h2
      refine Eq.trans ?_ h2
      have h3 : ∀ ef : F.Pairing, F.eval t (m + 2) b P ef * F.eval t (m + 2) b P ef =
          F.I ef.val.1 ef.val.2 * coll G t ef.val.1 ef.val.2 *
          (ev G t (family G t (m + 2) b P ef.val.2) ef.val.1 *
            ev G t (family G t (m + 2) b P' ef.val.1) ef.val.2) := by
        intro ef
        have h4 : F.eval t (m + 2) b P ef = c ef * F.eval t (m + 2) b P' (sw ef) := (congrFun hx ef).symm
        calc _ = F.eval t (m + 2) b P ef * (c ef * F.eval t (m + 2) b P' (sw ef)) := by rw [← h4]
          _ = c ef * (F.eval t (m + 2) b P ef * F.eval t (m + 2) b P' (sw ef)) := by ring
          _ = _ := rfl
      simp_rw [h3]
      rw [← Finset.sum_subtype (univ.filter fun ef : E × E => F.I ef.1 ef.2 ≠ 0) (by simp)
        (fun ef : E × E => F.I ef.1 ef.2 * coll G t ef.1 ef.2 *
          (ev G t (family G t (m + 2) b P ef.2) ef.1 * ev G t (family G t (m + 2) b P' ef.1) ef.2)), sum_filter]
      apply sum_congr rfl; intro ef _
      split_ifs with h
      · rfl
      · push Not at h; rw [h]; ring
    funext ef
    have h2 := (sum_eq_zero_iff_of_nonneg (fun ef _ => mul_self_nonneg _)).mp h1 ef (mem_univ _)
    exact mul_self_eq_zero.mp h2
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdis
  rw [← (Submodule.equivMapOfInjective τ hτ R).finrank_eq, finrank_pi] at h1
  omega

/-- The motions that belong to a family. -/
def motion (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (t : V → ℝ) (r : ℕ) {N : ℕ} (b : Fin N → Fun) (h : Fun) :
    (Fin N → adm G t r) →ₗ[ℝ] (V → ℝ → ℝ) where
  toFun P v u := ω v (chain G t (family G t r b P) (ell (t v) * (ell u * h)) (t v) u)
  map_add' P Q := by
    funext v u
    simp only [Pi.add_apply, ← map_add]
    congr 1
    funext f; simp only [chain, map_add, Pi.add_apply]; ring
  map_smul' c P := by
    funext v u
    simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    funext f; simp only [chain, map_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem motion_apply (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (t : V → ℝ) (r : ℕ) {N : ℕ} (b : Fin N → Fun) (h : Fun)
    (P : Fin N → adm G t r) (v : V) (u : ℝ) :
    motion ω t r b h P v u = ω v (chain G t (family G t r b P) (ell (t v) * (ell u * h)) (t v) u) := rfl

/-- The motion that belongs to a family with zeros at the crossings is a motion. -/
theorem motion_mem (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {t : V → ℝ} {m N : ℕ} {b : Fin N → Fun} (hb : ∀ j, b j ∈ Sy m) {h : Fun} (hh : h ∈ Sy m)
    (P : Fin N → adm G t (m + 2)) (hP : F.eval t (m + 2) b P = 0) :
    motion ω t (m + 2) b h P ∈ mot G t (m + 2) := by
  set φ := family G t (m + 2) b P with hφ
  have h1 : ∀ f, φ f ∈ Sy m := family_mem hb P
  constructor
  · intro v
    have e1 : motion ω t (m + 2) b h P v = fun u =>
        u ^ 2 * ω v (chain G t φ (ell (t v) * h) (t v) u) - u * ω v (chain G t φ (ell (t v) * (sig * h)) (t v) u) +
          ω v (chain G t φ (ell (t v) * (pr * h)) (t v) u) := by
      funext u
      have e2 : ell (t v) * (ell u * h) = (u ^ 2) • (ell (t v) * h) + (-u) • (ell (t v) * (sig * h)) +
          ell (t v) * (pr * h) := by
        funext y w
        simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ell, sig, pr]; ring
      rw [motion_apply, ← hφ, e2, chain_add, chain_add, chain_smul, chain_smul, map_add, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e1]
    have hu : (fun u : ℝ => u) ∈ Pol 1 := ⟨Polynomial.X, by simp, by simp⟩
    have hu2 : (fun u : ℝ => u ^ 2) ∈ Pol 2 := ⟨Polynomial.X ^ 2, by simp, by simp⟩
    refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) (Pol_le (by omega) (functional_mem h1 _ _ _))
    · have := Pol_mul hu2 (functional_mem (G := G) (t := t) h1 (ω v) (ell (t v) * h) (t v))
      rw [add_comm] at this; exact this
    · have := Pol_mul hu (functional_mem (G := G) (t := t) h1 (ω v) (ell (t v) * (sig * h)) (t v))
      exact Pol_le (by omega) this
  · intro e
    have hg : ell (t (G.src e)) * (ell (t (G.dst e)) * h) ∈ Sy (m + 2) := ell_mul_mem _ (ell_mul_mem _ hh)
    have h5 : ∑ f, F.I e f * chain G t φ (ell (t (G.src e)) * (ell (t (G.dst e)) * h)) (t (G.src e)) (t (G.dst e)) f
        = 0 := by
      apply sum_eq_zero; intro f _
      by_cases hI : F.I e f = 0
      · rw [hI, zero_mul]
      · have h6 : φ f (t (G.src e)) (t (G.dst e)) = 0 := congrFun hP ⟨(e, f), hI⟩
        simp only [chain]; rw [h6, mul_zero, mul_zero]
    have h6 := (F.edge_step_zero hω e _ (family_boundary b P hg _ _) h5).1
    rw [F.bef_of_zero ω _ _ _ (fun f hf => by simp only [chain]; rw [ev_ell_mul hf, zero_mul]),
      F.aft_of_zero ω _ _ _ (fun f hf => by simp only [chain]; rw [mul_left_comm, ev_ell_mul hf, zero_mul])] at h6
    rw [motion_apply, motion_apply, ← hφ, h6]
    congr 1
    funext f
    simp only [chain]
    rw [symm_of_mem (h1 f), mul_left_comm]

/-- The algebraic form of the crossing inequality for graphs with minimum degree at least `m + 2`. -/
theorem Form.count (F : Form G) (hP : F.Pairs) (m : ℕ) (hdeg : ∀ v, m + 2 ≤ Fintype.card (G.IncidentEdge v))
    (hn : m + 2 < Fintype.card V) :
    2 * (((m + 2).choose 2 : ℕ) * ((Fintype.card E : ℤ) - (m + 3) * Fintype.card V + ((m + 4).choose 2 : ℕ))) ≤
      Fintype.card F.Pairing := by
  -- distinct numbers at the vertices
  let t : V → ℝ := fun v => ((Fintype.equivFin V v : ℕ) : ℝ)
  have ht : Function.Injective t := by
    intro v w h
    exact (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective h))
  obtain ⟨ω, hω⟩ := exists_potential F.J hP
  set N := finrank ℝ (Sy m) with hN
  let B : Basis (Fin N) ℝ (Sy m) := finBasis ℝ (Sy m)
  let b : Fin N → Fun := fun j => (B j).val
  have hb : ∀ j, b j ∈ Sy m := fun j => (B j).property
  let ε := F.eval t (m + 2) b
  let K := LinearMap.ker ε
  let θ : Fin N → (K →ₗ[ℝ] mot G t (m + 2)) := fun j =>
    ((motion ω t (m + 2) b (b j)).comp K.subtype).codRestrict _
      (fun P => motion_mem F hω hb (hb j) P.val (LinearMap.mem_ker.mp P.property))
  let T : Submodule ℝ (mot G t (m + 2)) := (triv t (m + 2)).comap (mot G t (m + 2)).subtype
  have hT : finrank ℝ T = finrank ℝ (Sy (m + 2)) := by
    rw [← finrank_triv ht hn]
    exact (Submodule.comapSubtypeEquivOfLe (triv_le t (m + 2))).finrank_eq
  have hK := finrank_le_of_quotient (K := ↥K) (M := ↥(mot G t (m + 2))) (N := N) θ T (by
    intro P hPT
    have h1 : ∀ j, ∃ H ∈ Sy (m + 2), ∀ v u, motion ω t (m + 2) b (b j) P.val v u = H (t v) u := by
      intro j
      obtain ⟨H, hH, hH'⟩ := hPT j
      exact ⟨H, hH, fun v u => (congrFun (congrFun hH' v) u).symm⟩
    choose H hH hHm using h1
    -- a linear map with these values
    obtain ⟨L, hL⟩ := LinearMap.exists_extend (B.constr ℝ H)
    have hL1 : ∀ h : Sy m, L h.val = B.constr ℝ H h := fun h => LinearMap.congr_fun hL h
    have hL2 : ∀ h : Sy m, L h.val = ∑ j, B.repr h j • H j := by
      intro h; rw [hL1, Basis.constr_apply_fintype]; rfl
    have hz := family_zero F hω ht m (family G t (m + 2) b P.val) (family_mem hb P.val)
      (fun g hg x u v => family_boundary b P.val hg x u v)
      (fun e f hI => congrFun (LinearMap.mem_ker.mp P.property) ⟨(e, f), hI⟩)
      ⟨L, fun h hh => by
        rw [hL2 ⟨h, hh⟩]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hH j), by
        intro v u h hh
        have e1 : h = ∑ j, B.repr ⟨h, hh⟩ j • b j := by
          have := congrArg Subtype.val (B.sum_repr ⟨h, hh⟩)
          rw [Submodule.coe_sum] at this
          exact this.symm
        have e2 : ell (t v) * (ell u * h) = ∑ j, B.repr ⟨h, hh⟩ j • (ell (t v) * (ell u * b j)) := by
          conv_lhs => rw [e1]
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro j _
          rw [mul_smul_comm, mul_smul_comm]
        rw [hL2 ⟨h, hh⟩, ← chainL_apply, e2, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
        apply sum_congr rfl; intro j _
        rw [map_smul, map_smul, chainL_apply, Pi.smul_apply, Pi.smul_apply, ← hHm j v u, motion_apply]⟩ hdeg
    -- the family determines the chains
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext f
    have h2 : ∑ j, (P.val j).val f • B j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hz f
    exact Fintype.linearIndependent_iff.mp B.linearIndependent _ h2 j)
  have h1 := F.finrank_eval hP ht hb
  have h2 := ε.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := finrank_adm (G := G) t (m + 2)
  have h4 := choose_le_finrank m
  have h5 := choose_le_finrank (m + 2)
  rw [hT] at hK
  have h2' : (finrank ℝ (LinearMap.range ε) : ℤ) + finrank ℝ K = N * finrank ℝ (adm G t (m + 2)) := by
    exact_mod_cast h2
  have h1' : 2 * (finrank ℝ (LinearMap.range ε) : ℤ) ≤ Fintype.card F.Pairing := by exact_mod_cast h1
  have h3' : (Fintype.card E : ℤ) + finrank ℝ (mot G t (m + 2)) ≤
      finrank ℝ (adm G t (m + 2)) + (m + 2 + 1) * Fintype.card V := by exact_mod_cast h3
  have hK' : (finrank ℝ K : ℤ) + N * finrank ℝ (Sy (m + 2)) ≤ N * finrank ℝ (mot G t (m + 2)) := by
    exact_mod_cast hK
  have h4' : (((m + 2).choose 2 : ℕ) : ℤ) ≤ N := by exact_mod_cast h4
  have h5' : (((m + 4).choose 2 : ℕ) : ℤ) ≤ finrank ℝ (Sy (m + 2)) := by exact_mod_cast h5
  set X : ℤ := (Fintype.card E : ℤ) - (m + 3) * Fintype.card V + ((m + 4).choose 2 : ℕ) with hX
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg _
  have h6 : (N : ℤ) * X ≤ finrank ℝ (LinearMap.range ε) := by
    have h7 := mul_le_mul_of_nonneg_left h3' hN0
    have h8 := mul_le_mul_of_nonneg_left h5' hN0
    rw [hX]
    nlinarith
  have hC : (0 : ℤ) ≤ ((m + 2).choose 2 : ℕ) := Nat.cast_nonneg _
  rcases le_or_gt 0 X with hX0 | hX0
  · have h7 := mul_le_mul_of_nonneg_right h4' hX0
    linarith
  · have h7 : (((m + 2).choose 2 : ℕ) : ℤ) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC hX0.le
    have h8 : (0 : ℤ) ≤ Fintype.card F.Pairing := Nat.cast_nonneg _
    linarith

end CrossingLemma
