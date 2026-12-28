import CrossingLemma.GridKernel
import CrossingLemma.Motions

/-! Bipartite graphs: the admissible chains, the motions, and the number of crossings. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical
open OAI OAI.Paper170

namespace CrossingLemma.Grid

open CrossingLemma.Lines (Pol Pol_le Pol_mul Pol_zero Pol_zero_of_finite)

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E]

/-- The degree of the polynomials at a vertex. -/
def dg (c : V → Bool) (p q : ℕ) (v : V) : ℕ := if c v then q + 1 else p + 1

theorem at_vertex {c : V → Bool} {p q : ℕ} {g : Fun} (hg : g ∈ Gr true (p + 1) (q + 1)) (v : V) (s : ℝ) :
    (fun u => g (mk (c v) s u)) ∈ Pol (dg c p q v) := by
  unfold dg
  cases c v with
  | true => exact other_mem hg s
  | false =>
    have : g ∈ Gr false (q + 1) (p + 1) := by rw [← Gr_not false]; exact hg
    exact other_mem this s

variable (G) in
/-- The matrix of the moment conditions. -/
def moment (c : V → Bool) (t : V → ℝ) (p q : ℕ) : Matrix (Σ v, Fin (dg c p q v + 1)) E ℝ :=
  fun vk f => endpointSign G vk.1 f * t (other G vk.1 f) ^ (vk.2 : ℕ)

variable (G) in
/-- The chains that satisfy the moment conditions. -/
def adm (c : V → Bool) (t : V → ℝ) (p q : ℕ) : Submodule ℝ (E → ℝ) := LinearMap.ker (moment G c t p q).mulVecLin

theorem boundary_of_adm {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} {p q : ℕ} {z : E → ℝ}
    (hz : z ∈ adm G c t p q) {g : Fun} (hg : g ∈ Gr true (p + 1) (q + 1)) (v : V) :
    boundary G (fun f => g (pt G c t f) * z f) v = 0 := by
  obtain ⟨P, hP, hPe'⟩ := at_vertex (c := c) hg v (t v)
  have hPe : ∀ u, g (mk (c v) (t v) u) = P.eval u := hPe'
  have h1 : ∀ k : Fin (dg c p q v + 1), ∑ f, endpointSign G v f * t (other G v f) ^ (k : ℕ) * z f = 0 :=
    fun k => congrFun (LinearMap.mem_ker.mp hz) ⟨v, k⟩
  have h2 : ∀ f, endpointSign G v f * (g (pt G c t f) * z f) =
      ∑ k : Fin (dg c p q v + 1), P.coeff k * (endpointSign G v f * t (other G v f) ^ (k : ℕ) * z f) := by
    intro f
    by_cases hf : At G v f
    · rw [pt_at hc t hf, hPe, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
        ← Fin.sum_univ_eq_sum_range (fun k => P.coeff k * t (other G v f) ^ k) (dg c p q v + 1), sum_mul, mul_sum]
      apply sum_congr rfl; intro k _
      ring
    · rw [endpointSign_eq_zero G v f hf]; simp
  rw [boundary_eq, neg_eq_zero]
  simp_rw [h2]
  rw [sum_comm]
  apply sum_eq_zero; intro k _
  rw [← mul_sum, h1, mul_zero]

variable (G) in
/-- The motions: polynomials at the vertices that agree on the edges. -/
def mot (c : V → Bool) (t : V → ℝ) (p q : ℕ) : Submodule ℝ (V → ℝ → ℝ) where
  carrier := {X | (∀ v, X v ∈ Pol (dg c p q v)) ∧ ∀ f, X (G.src f) (t (G.dst f)) = X (G.dst f) (t (G.src f))}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun v => Submodule.add_mem _ (h1 v) (h3 v), fun f => by simp only [Pi.add_apply]; rw [h2, h4]⟩
  smul_mem' := by
    rintro a X ⟨h1, h2⟩
    exact ⟨fun v => Submodule.smul_mem _ _ (h1 v), fun f => by simp only [Pi.smul_apply]; rw [h2]⟩

/-- The polynomials at the vertices with given coefficients. -/
def coeffs (c : V → Bool) (p q : ℕ) : ((Σ v, Fin (dg c p q v + 1)) → ℝ) →ₗ[ℝ] (V → ℝ → ℝ) where
  toFun Y v u := ∑ k : Fin (dg c p q v + 1), Y ⟨v, k⟩ * u ^ (k : ℕ)
  map_add' Y Z := by funext v u; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a Y := by funext v u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem mot_le (c : V → Bool) (t : V → ℝ) (p q : ℕ) :
    mot G c t p q ≤ (LinearMap.ker (moment G c t p q).transpose.mulVecLin).map (coeffs c p q) := by
  rintro X ⟨h1, h2⟩
  choose P hP hPe using h1
  let Y : (Σ v, Fin (dg c p q v + 1)) → ℝ := fun vk => (P vk.1).coeff vk.2
  have hY : coeffs c p q Y = X := by
    funext v u
    change ∑ k : Fin (dg c p q v + 1), (P v).coeff k * u ^ (k : ℕ) = X v u
    rw [hPe, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hP v)),
      Fin.sum_univ_eq_sum_range (fun k => (P v).coeff k * u ^ k) (dg c p q v + 1)]
  refine ⟨Y, ?_, hY⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  funext f
  change ∑ vk : (Σ v, Fin (dg c p q v + 1)),
    endpointSign G vk.1 f * t (other G vk.1 f) ^ (vk.2 : ℕ) * Y vk = 0
  rw [Fintype.sum_sigma]
  have h3 : ∀ v, ∑ k : Fin (dg c p q v + 1), endpointSign G v f * t (other G v f) ^ (k : ℕ) * Y ⟨v, k⟩ =
      endpointSign G v f * X v (t (other G v f)) := by
    intro v
    rw [← hY]
    change _ = endpointSign G v f * ∑ k : Fin (dg c p q v + 1), Y ⟨v, k⟩ * t (other G v f) ^ (k : ℕ)
    rw [mul_sum]
    apply sum_congr rfl; intro k _; ring
  simp_rw [h3]
  rw [sum_endpointSign (graph := G) f (fun v => X v (t (other G v f))), other_src, other_dst, h2, sub_self]

instance finite_mot (c : V → Bool) (t : V → ℝ) (p q : ℕ) : Module.Finite ℝ (mot G c t p q) :=
  Submodule.finiteDimensional_of_le (mot_le c t p q)

/-- The dimension of the space of admissible chains. -/
theorem finrank_adm (c : V → Bool) (t : V → ℝ) (p q : ℕ) :
    Fintype.card E + finrank ℝ (mot G c t p q) ≤ finrank ℝ (adm G c t p q) + ∑ v, (dg c p q v + 1) := by
  have h1 := (moment G c t p q).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (moment G c t p q).transpose.mulVecLin.finrank_range_add_finrank_ker
  have h3 : finrank ℝ (LinearMap.range (moment G c t p q).transpose.mulVecLin) =
      finrank ℝ (LinearMap.range (moment G c t p q).mulVecLin) := Matrix.rank_transpose (moment G c t p q)
  have h4 := (Submodule.finrank_mono (mot_le (G := G) c t p q)).trans (Submodule.finrank_map_le _ _)
  rw [finrank_pi] at h1 h2
  rw [Fintype.card_sigma] at h2
  simp only [Fintype.card_fin] at h2
  have h5 : finrank ℝ (adm G c t p q) = finrank ℝ (LinearMap.ker (moment G c t p q).mulVecLin) := rfl
  rw [h5]
  omega

/-- The restriction of a function of two variables to the lines of the vertices. -/
def atVertices (c : V → Bool) (t : V → ℝ) : Fun →ₗ[ℝ] (V → ℝ → ℝ) where
  toFun H v u := H (mk (c v) (t v) u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The trivial motions. -/
def triv (c : V → Bool) (t : V → ℝ) (p q : ℕ) : Submodule ℝ (V → ℝ → ℝ) :=
  (Gr true (p + 1) (q + 1)).map (atVertices c t)

theorem triv_le {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → ℝ) (p q : ℕ) :
    triv c t p q ≤ mot G c t p q := by
  rintro _ ⟨H, hH, rfl⟩
  refine ⟨fun v => at_vertex hH v _, fun f => ?_⟩
  change H (mk _ _ _) = H (mk _ _ _)
  have h2 : c (G.src f) = !(c (G.dst f)) := Bool.eq_not_of_ne (hc f)
  rw [h2, mk_not]

theorem finrank_triv {c : V → Bool} {t : V → ℝ} (ht : Function.Injective t) {p q : ℕ}
    (hp : p + 1 < (univ.filter fun v => c v = true).card) :
    finrank ℝ (triv c t p q) = finrank ℝ (Gr true (p + 1) (q + 1)) := by
  let g := (atVertices c t).domRestrict (Gr true (p + 1) (q + 1))
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro H hH
    apply Subtype.ext
    funext P
    rw [← mk_eta true P]
    have h1 := Pol_zero (self_mem H.property (P (!true))) ((univ.filter fun v => c v = true).image t)
      (by rw [card_image_of_injective _ ht]; exact hp) (by
        intro s hs
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
        have h2 := congrFun (congrFun hH v) (P (!true))
        change H.val (mk (c v) (t v) (P (!true))) = 0 at h2
        rwa [(mem_filter.mp hv).2] at h2)
    exact congrFun h1 (P true)
  have h1 : triv c t p q = LinearMap.range g := by rw [LinearMap.range_domRestrict]; rfl
  rw [h1]
  exact LinearMap.finrank_range_of_inj hinj

/-! The families and their values at the crossings. -/

/-- The family of functions that belongs to `N` admissible chains. -/
def family (G : Graph V E) (c : V → Bool) (t : V → ℝ) (p q : ℕ) {N : ℕ} (b : Fin N → Fun) :
    (Fin N → adm G c t p q) →ₗ[ℝ] (E → Fun) where
  toFun P f := ∑ j, (P j).val f • b j
  map_add' P Q := by
    funext f; simp only [Pi.add_apply, Submodule.coe_add, add_smul, sum_add_distrib]
  map_smul' a P := by
    funext f; simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

theorem family_apply (c : V → Bool) (t : V → ℝ) (p q : ℕ) {N : ℕ} (b : Fin N → Fun) (P : Fin N → adm G c t p q)
    (f : E) (Q : Bool → ℝ) : family G c t p q b P f Q = ∑ j, (P j).val f * b j Q := by
  change (∑ j, (P j).val f • b j) Q = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem family_mem {c : V → Bool} {t : V → ℝ} {p q N : ℕ} {b : Fin N → Fun} (hb : ∀ j, b j ∈ Gr true p q)
    (P : Fin N → adm G c t p q) (f : E) : family G c t p q b P f ∈ Gr true p q := by
  change (∑ j, (P j).val f • b j) ∈ Gr true p q
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb j)

theorem family_boundary {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} {p q N : ℕ}
    (b : Fin N → Fun) (P : Fin N → adm G c t p q) {g : Fun} (hg : g ∈ Gr true (p + 1) (q + 1)) (Q : Bool → ℝ)
    (v : V) : boundary G (chain G c t (family G c t p q b P) g Q) v = 0 := by
  have h1 : ∀ f, chain G c t (family G c t p q b P) g Q f = ∑ j, b j Q * (g (pt G c t f) * (P j).val f) := by
    intro f
    simp only [chain, family_apply, mul_sum]
    apply sum_congr rfl; intro j _; ring
  have h2 : boundary G (chain G c t (family G c t p q b P) g Q) v =
      ∑ j, b j Q * boundary G (fun f => g (pt G c t f) * (P j).val f) v := by
    unfold boundary
    simp_rw [h1, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro f _
    ring
  rw [h2]
  exact sum_eq_zero fun j _ => by rw [boundary_of_adm hc (P j).property hg, mul_zero]

/-- The factor that vanishes exactly for edges with a common endpoint. -/
def coll (G : Graph V E) (c : V → Bool) (t : V → ℝ) (e f : E) : ℝ :=
  (ell true (pt G c t e true) * ell false (pt G c t e false)) (pt G c t f)

theorem coll_eq (c : V → Bool) (t : V → ℝ) (e f : E) :
    coll G c t e f = ∑ k, facA true k (pt G c t e) * facB true k (pt G c t f) :=
  ell_mul_ell_apply true _ _

theorem coll_apply (c : V → Bool) (t : V → ℝ) (e f : E) : coll G c t e f =
    (pt G c t e true - pt G c t f true) * (pt G c t e false - pt G c t f false) := rfl

theorem coll_common {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} {e f : E} {v : V}
    (he : At G v e) (hf : At G v f) : coll G c t e f = 0 := by
  have h1 : pt G c t e (c v) - pt G c t f (c v) = 0 := by
    rw [pt_at hc t he, pt_at hc t hf, mk_self, mk_self, sub_self]
  rw [coll_apply]
  cases hv : c v <;> rw [hv] at h1 <;> rw [h1] <;> simp

theorem coll_ne {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} (ht : Function.Injective t)
    {e f : E} (h : ∀ v, At G v e → ¬At G v f) : coll G c t e f ≠ 0 := by
  rw [coll_apply]
  have h1 : ∀ σ, pt G c t e σ - pt G c t f σ ≠ 0 := by
    intro σ h2
    rw [pt_ea hc, pt_ea hc] at h2
    have h3 := ht (sub_eq_zero.mp h2)
    exact h _ (ea_at c e σ) (h3 ▸ ea_at c f σ)
  exact mul_ne_zero (h1 true) (h1 false)

theorem J_coll (F : Form G) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → ℝ) (e f : E) :
    F.J e f * coll G c t e f = F.I e f * coll G c t e f := by
  unfold Form.J
  by_cases h : ∃ v, At G v e ∧ At G v f
  · obtain ⟨v, he, hf⟩ := h
    rw [coll_common hc he hf, mul_zero, mul_zero]
  · push Not at h
    rw [sum_eq_zero, mul_zero, add_zero]
    intro v _
    by_cases he : At G v e
    · rw [endpointSign_eq_zero G v f (h v he)]; ring
    · rw [endpointSign_eq_zero G v e he]; ring

/-- The families are isotropic. -/
theorem isotropic (F : Form G) (hP : F.Pairs) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ}
    {p q N : ℕ} {b : Fin N → Fun} (hb : ∀ j, b j ∈ Gr true p q) (P P' : Fin N → adm G c t p q) :
    ∑ e, ∑ f, F.I e f * coll G c t e f *
      (family G c t p q b P f (pt G c t e) * family G c t p q b P' e (pt G c t f)) = 0 := by
  have hm : ∀ g ∈ Gr true 1 1, ∀ h ∈ Gr true p q, g * h ∈ Gr true (p + 1) (q + 1) := by
    intro g hg h hh
    have := mul_mem true hg hh
    rwa [add_comm 1 p, add_comm 1 q] at this
  have h1 : ∀ k i j, ∑ e, ∑ f, F.J e f * ((facA true k * b i) (pt G c t e) * (P' j).val e) *
      ((facB true k * b j) (pt G c t f) * (P i).val f) = 0 := by
    intro k i j
    apply hP
    · intro v
      exact boundary_of_adm hc (P' j).property (hm _ (facA_mem true k) _ (hb i)) v
    · intro v
      exact boundary_of_adm hc (P i).property (hm _ (facB_mem true k) _ (hb j)) v
  have h2 : ∀ e f, F.I e f * coll G c t e f *
      (family G c t p q b P f (pt G c t e) * family G c t p q b P' e (pt G c t f)) =
      ∑ k, ∑ i, ∑ j, F.J e f * ((facA true k * b i) (pt G c t e) * (P' j).val e) *
        ((facB true k * b j) (pt G c t f) * (P i).val f) := by
    intro e f
    rw [← J_coll F hc, coll_eq, family_apply, family_apply, sum_mul_sum, mul_assoc, sum_mul, mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro j _
    simp only [Pi.mul_apply]
    ring
  simp_rw [h2]
  calc ∑ e, ∑ f, ∑ k, ∑ i, ∑ j, F.J e f * ((facA true k * b i) (pt G c t e) * (P' j).val e) *
        ((facB true k * b j) (pt G c t f) * (P i).val f)
      = ∑ k, ∑ i, ∑ j, ∑ e, ∑ f, F.J e f * ((facA true k * b i) (pt G c t e) * (P' j).val e) *
        ((facB true k * b j) (pt G c t f) * (P i).val f) := by
        simp_rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin 4))),
          sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin N)))]
    _ = 0 := by
        apply sum_eq_zero; intro k _
        apply sum_eq_zero; intro i _
        apply sum_eq_zero; intro j _
        exact h1 k i j

/-- The values of a family at the pairs of edges with a nonzero intersection number. -/
def eval (F : Form G) (c : V → Bool) (t : V → ℝ) (p q : ℕ) {N : ℕ} (b : Fin N → Fun) :
    (Fin N → adm G c t p q) →ₗ[ℝ] ({ef : E × E // F.I ef.1 ef.2 ≠ 0} → ℝ) where
  toFun P ef := family G c t p q b P ef.val.2 (pt G c t ef.val.1)
  map_add' P Q := by funext ef; simp only [map_add, Pi.add_apply]
  map_smul' a P := by funext ef; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- The image has at most half of the dimension. -/
theorem finrank_eval (F : Form G) (hP : F.Pairs) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ}
    (ht : Function.Injective t) {p q N : ℕ} {b : Fin N → Fun} (hb : ∀ j, b j ∈ Gr true p q) :
    2 * finrank ℝ (LinearMap.range (eval F c t p q b)) ≤ Fintype.card {ef : E × E // F.I ef.1 ef.2 ≠ 0} := by
  let T := {ef : E × E // F.I ef.1 ef.2 ≠ 0}
  let sw : T → T := fun ef => ⟨(ef.val.2, ef.val.1), by
    rw [F.swap]; exact neg_ne_zero.mpr ef.property⟩
  let w : T → ℝ := fun ef => F.I ef.val.1 ef.val.2 * coll G c t ef.val.1 ef.val.2
  have hw : ∀ ef, w ef ≠ 0 := fun ef => mul_ne_zero ef.property (coll_ne hc ht (F.indep _ _ ef.property))
  let τ : (T → ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun a ef => w ef * a (sw ef)
      map_add' := by intro a a'; funext ef; simp only [Pi.add_apply, mul_add]
      map_smul' := by intro s a; funext ef; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hτ : Function.Injective τ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    funext ef
    have h1 := congrFun ha (sw ef)
    exact (mul_eq_zero.mp h1).resolve_left (hw _)
  set R := LinearMap.range (eval F c t p q b) with hR
  have hdis : Disjoint R (R.map τ) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨P, rfl⟩ ⟨_, ⟨P', rfl⟩, hx⟩
    have h1 : ∑ ef : T, eval F c t p q b P ef * eval F c t p q b P ef = 0 := by
      have h2 := isotropic F hP hc hb P P'
      rw [← Fintype.sum_prod_type (f := fun ef : E × E => F.I ef.1 ef.2 * coll G c t ef.1 ef.2 *
        (family G c t p q b P ef.2 (pt G c t ef.1) * family G c t p q b P' ef.1 (pt G c t ef.2)))] at h2
      refine Eq.trans ?_ h2
      have h3 : ∀ ef : T, eval F c t p q b P ef * eval F c t p q b P ef =
          F.I ef.val.1 ef.val.2 * coll G c t ef.val.1 ef.val.2 *
          (family G c t p q b P ef.val.2 (pt G c t ef.val.1) *
            family G c t p q b P' ef.val.1 (pt G c t ef.val.2)) := by
        intro ef
        have h4 : eval F c t p q b P ef = w ef * eval F c t p q b P' (sw ef) := (congrFun hx ef).symm
        calc _ = eval F c t p q b P ef * (w ef * eval F c t p q b P' (sw ef)) := by rw [← h4]
          _ = w ef * (eval F c t p q b P ef * eval F c t p q b P' (sw ef)) := by ring
          _ = _ := rfl
      simp_rw [h3]
      rw [← Finset.sum_subtype (univ.filter fun ef : E × E => F.I ef.1 ef.2 ≠ 0) (by simp)
        (fun ef : E × E => F.I ef.1 ef.2 * coll G c t ef.1 ef.2 *
          (family G c t p q b P ef.2 (pt G c t ef.1) * family G c t p q b P' ef.1 (pt G c t ef.2))), sum_filter]
      apply sum_congr rfl; intro ef _
      split_ifs with h
      · rfl
      · push Not at h; rw [h]; ring
    funext ef
    have h2 := (sum_eq_zero_iff_of_nonneg (fun ef _ => mul_self_nonneg _)).mp h1 ef (mem_univ _)
    exact mul_self_eq_zero.mp h2
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdis
  have h2 : finrank ℝ R = finrank ℝ (R.map τ) := (Submodule.equivMapOfInjective τ hτ R).finrank_eq
  have h3 : finrank ℝ (T → ℝ) = Fintype.card T := finrank_pi ℝ
  rw [← h2, h3] at h1
  change 2 * finrank ℝ R ≤ Fintype.card T
  omega

/-- The motions that belong to a family. -/
def motion (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (c : V → Bool) (t : V → ℝ) (p q : ℕ) {N : ℕ} (b : Fin N → Fun) (h : Fun) :
    (Fin N → adm G c t p q) →ₗ[ℝ] (V → ℝ → ℝ) where
  toFun P v u := ω v (chain G c t (family G c t p q b P)
    (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u))
  map_add' P Q := by
    funext v u
    simp only [Pi.add_apply, ← map_add]
    congr 1
    funext f; simp only [chain, map_add, Pi.add_apply]; ring
  map_smul' a P := by
    funext v u
    simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    funext f; simp only [chain, map_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem motion_apply (ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)) (c : V → Bool) (t : V → ℝ) (p q : ℕ) {N : ℕ} (b : Fin N → Fun)
    (h : Fun) (P : Fin N → adm G c t p q) (v : V) (u : ℝ) :
    motion ω c t p q b h P v u = ω v (chain G c t (family G c t p q b P)
      (ell (c v) (t v) * (ell (!(c v)) u * h)) (mk (c v) (t v) u)) := by
  have h1 := ell_pair (c v) (mk (c v) (t v) u) h
  rw [mk_self, mk_other] at h1
  rw [h1]; rfl

/-- The motion that belongs to a family with zeros at the crossings is a motion. -/
theorem motion_mem (F : Form G) {ω : V → ((E → ℝ) →ₗ[ℝ] ℝ)}
    (hω : ∀ e, ∀ z : E → ℝ, (∀ v, boundary G z v = 0) → ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → ℝ} {p q N : ℕ} {b : Fin N → Fun}
    (hb : ∀ j, b j ∈ Gr true p q) {h : Fun} (hh : h ∈ Gr true p q) (P : Fin N → adm G c t p q)
    (hP : eval F c t p q b P = 0) : motion ω c t p q b h P ∈ mot G c t p q := by
  set φ := family G c t p q b P with hφ
  have h1 : ∀ f, φ f ∈ Gr true p q := family_mem hb P
  constructor
  · intro v
    have e1 : motion ω c t p q b h P v = fun u =>
        u * ω v (chain G c t φ (ell (c v) (t v) * h) (mk (c v) (t v) u)) +
          ω v (chain G c t φ (ell (c v) (t v) * (ell (!(c v)) 0 * h)) (mk (c v) (t v) u)) := by
      funext u
      have e2 : ell (c v) (t v) * (ell (!(c v)) u * h) =
          u • (ell (c v) (t v) * h) + ell (c v) (t v) * (ell (!(c v)) 0 * h) := by
        funext Q
        simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ell]; ring
      rw [motion_apply, ← hφ, e2, ← chainL_apply, map_add, map_smul, map_add, map_smul, smul_eq_mul]
      rfl
    rw [e1]
    have hu : (fun u : ℝ => u) ∈ Pol 1 := ⟨Polynomial.X, by simp, by simp⟩
    -- the degree in the other coordinate
    have hd : ∃ a b, dg c p q v = b + 1 ∧ ∀ f, φ f ∈ Gr (c v) a b := by
      unfold dg
      cases c v with
      | true => exact ⟨p, q, rfl, h1⟩
      | false => exact ⟨q, p, rfl, fun f => by rw [← Gr_not false]; exact h1 f⟩
    obtain ⟨a, b', hd, h1'⟩ := hd
    rw [hd]
    refine Submodule.add_mem _ ?_ (Pol_le (Nat.le_succ b') (functional_mem h1' _ _ _))
    have := Pol_mul hu (functional_mem (G := G) (c := c) (t := t) h1' (ω v) (ell (c v) (t v) * h) (t v))
    rw [add_comm] at this; exact this
  · intro e
    have hg : ell true (pt G c t e true) * (ell false (pt G c t e false) * h) ∈ Gr true (p + 1) (q + 1) :=
      ell_mul_self true _ (ell_mul_other true _ hh)
    have h5 : ∑ f, F.I e f * chain G c t φ (ell true (pt G c t e true) * (ell false (pt G c t e false) * h))
        (pt G c t e) f = 0 := by
      apply sum_eq_zero; intro f _
      by_cases hI : F.I e f = 0
      · rw [hI, zero_mul]
      · have h6 : φ f (pt G c t e) = 0 := congrFun hP ⟨(e, f), hI⟩
        simp only [chain]; rw [h6, mul_zero, mul_zero]
    have hz : ∀ v, At G v e → ∀ f, At G v f →
        chain G c t φ (ell true (pt G c t e true) * (ell false (pt G c t e false) * h)) (pt G c t e) f = 0 := by
      intro v hv f hf
      have h6 := ell_pair (c v) (pt G c t e) h
      have h7 : pt G c t e (c v) = t v := by rw [pt_at hc t hv, mk_self]
      rw [← h6, h7]
      exact chain_ell hc t φ _ hf _
    have h6 := (F.edge_step_zero hω e _ (family_boundary hc b P hg _) h5).1
    rw [F.bef_of_zero ω _ _ _ (hz _ (Or.inl rfl)), F.aft_of_zero ω _ _ _ (hz _ (Or.inr rfl))] at h6
    have h7 : mk (c (G.dst e)) (t (G.dst e)) (t (G.src e)) = pt G c t e := by
      have := pt_at hc t (show At G (G.dst e) e from Or.inr rfl)
      rw [other_dst] at this; exact this.symm
    change ω (G.src e) (chain G c t φ (ell true (pt G c t e true) * (ell false (pt G c t e false) * h)) (pt G c t e)) =
      ω (G.dst e) (chain G c t φ (ell true (mk (c (G.dst e)) (t (G.dst e)) (t (G.src e)) true) *
        (ell false (mk (c (G.dst e)) (t (G.dst e)) (t (G.src e)) false) * h))
        (mk (c (G.dst e)) (t (G.dst e)) (t (G.src e))))
    rw [h7]
    exact h6

/-- The algebraic form of the crossing inequality for bipartite graphs with sufficiently large degrees. -/
theorem count (F : Form G) (hP : F.Pairs) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (p q : ℕ)
    (hdt : ∀ v, c v = true → q + 2 ≤ Fintype.card (G.IncidentEdge v))
    (hdf : ∀ v, c v = false → p + 2 ≤ Fintype.card (G.IncidentEdge v))
    (hn : p + 1 < (univ.filter fun v => c v = true).card) :
    2 * (((p + 1 : ℕ) * (q + 1 : ℕ) : ℤ) * ((Fintype.card E : ℤ) - (q + 2) * (univ.filter fun v => c v = true).card -
      (p + 2) * (univ.filter fun v => c v = false).card + (p + 2) * (q + 2))) ≤
      Fintype.card {ef : E × E // F.I ef.1 ef.2 ≠ 0} := by
  -- distinct numbers at the vertices
  let t : V → ℝ := fun v => ((Fintype.equivFin V v : ℕ) : ℝ)
  have ht : Function.Injective t := by
    intro v w h
    exact (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective h))
  obtain ⟨ω, hω⟩ := exists_potential F.J hP
  set N := finrank ℝ (Gr true p q) with hN
  let B : Basis (Fin N) ℝ (Gr true p q) := finBasis ℝ (Gr true p q)
  let b : Fin N → Fun := fun j => (B j).val
  have hb : ∀ j, b j ∈ Gr true p q := fun j => (B j).property
  let ε := eval F c t p q b
  let K := LinearMap.ker ε
  let θ : Fin N → (K →ₗ[ℝ] mot G c t p q) := fun j =>
    ((motion ω c t p q b (b j)).comp K.subtype).codRestrict _
      (fun P => motion_mem F hω hc hb (hb j) P.val (LinearMap.mem_ker.mp P.property))
  let T : Submodule ℝ (mot G c t p q) := (triv c t p q).comap (mot G c t p q).subtype
  have hT : finrank ℝ T = finrank ℝ (Gr true (p + 1) (q + 1)) := by
    rw [← finrank_triv ht hn]
    exact (Submodule.comapSubtypeEquivOfLe (triv_le hc t p q)).finrank_eq
  have hK := finrank_le_of_quotient (K := ↥K) (M := ↥(mot G c t p q)) (N := N) θ T (by
    intro P hPT
    have h1 : ∀ j, ∃ H ∈ Gr true (p + 1) (q + 1), ∀ v u, motion ω c t p q b (b j) P.val v u =
        H (mk (c v) (t v) u) := by
      intro j
      obtain ⟨H, hH, hH'⟩ := hPT j
      exact ⟨H, hH, fun v u => (congrFun (congrFun hH' v) u).symm⟩
    choose H hH hHm using h1
    -- a linear map with these values
    obtain ⟨L, hL⟩ := LinearMap.exists_extend (B.constr ℝ H)
    have hL1 : ∀ h : Gr true p q, L h.val = B.constr ℝ H h := fun h => LinearMap.congr_fun hL h
    have hL2 : ∀ h : Gr true p q, L h.val = ∑ j, B.repr h j • H j := by
      intro h; rw [hL1, Basis.constr_apply_fintype]; rfl
    have hz := family_zero F hω hc ht p q (family G c t p q b P.val) (family_mem hb P.val)
      (fun g hg Q v => family_boundary hc b P.val hg Q v)
      (fun e f hI => congrFun (LinearMap.mem_ker.mp P.property) ⟨(e, f), hI⟩)
      ⟨L, fun h hh => by
        rw [hL2 ⟨h, hh⟩]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hH j), by
        intro v u h hh
        have e1 : h = ∑ j, B.repr ⟨h, hh⟩ j • b j := by
          have := congrArg Subtype.val (B.sum_repr ⟨h, hh⟩)
          rw [Submodule.coe_sum] at this
          exact this.symm
        have e2 : ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h) =
            ∑ j, B.repr ⟨h, hh⟩ j • (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * b j)) := by
          conv_lhs => rw [e1]
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro j _
          rw [mul_smul_comm, mul_smul_comm]
        rw [hL2 ⟨h, hh⟩, ← chainL_apply, e2, map_sum, map_sum, Finset.sum_apply]
        apply sum_congr rfl; intro j _
        rw [map_smul, map_smul, chainL_apply, Pi.smul_apply, ← hHm j v u]; rfl⟩ hdt hdf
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
  have h1 := finrank_eval F hP hc ht hb
  have h2 := ε.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := finrank_adm (G := G) c t p q
  have h4 := le_finrank true p q
  have h5 := le_finrank true (p + 1) (q + 1)
  rw [hT] at hK
  have h6 : ∑ v, (dg c p q v + 1) = (q + 2) * (univ.filter fun v => c v = true).card +
      (p + 2) * (univ.filter fun v => c v = false).card := by
    have e1 : ∀ v, dg c p q v + 1 = (if c v = true then q + 2 else 0) + (if c v = false then p + 2 else 0) := by
      intro v; unfold dg; cases c v <;> simp
    simp_rw [e1]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    ring
  rw [h6] at h3
  set nT := (univ.filter fun v => c v = true).card with hnT
  set nF := (univ.filter fun v => c v = false).card with hnF
  have h2' : (finrank ℝ (LinearMap.range ε) : ℤ) + finrank ℝ K = N * finrank ℝ (adm G c t p q) := by
    exact_mod_cast h2
  have h1' : 2 * (finrank ℝ (LinearMap.range ε) : ℤ) ≤ Fintype.card {ef : E × E // F.I ef.1 ef.2 ≠ 0} := by
    exact_mod_cast h1
  have h3' : (Fintype.card E : ℤ) + finrank ℝ (mot G c t p q) ≤
      finrank ℝ (adm G c t p q) + ((q + 2) * nT + (p + 2) * nF) := by exact_mod_cast h3
  have hK' : (finrank ℝ K : ℤ) + N * finrank ℝ (Gr true (p + 1) (q + 1)) ≤ N * finrank ℝ (mot G c t p q) := by
    exact_mod_cast hK
  have h4' : (((p + 1 : ℕ) * (q + 1 : ℕ) : ℤ)) ≤ N := by exact_mod_cast h4
  have h5' : (((p : ℤ) + 2) * (q + 2)) ≤ finrank ℝ (Gr true (p + 1) (q + 1)) := by
    have : (p + 2) * (q + 2) ≤ finrank ℝ (Gr true (p + 1) (q + 1)) := h5
    exact_mod_cast this
  set X : ℤ := (Fintype.card E : ℤ) - (q + 2) * nT - (p + 2) * nF + (p + 2) * (q + 2) with hX
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg _
  have h7 : (N : ℤ) * X ≤ finrank ℝ (LinearMap.range ε) := by
    have h8 := mul_le_mul_of_nonneg_left h3' hN0
    have h9 := mul_le_mul_of_nonneg_left h5' hN0
    rw [hX]
    nlinarith
  have hC : (0 : ℤ) ≤ ((p + 1 : ℕ) * (q + 1 : ℕ) : ℤ) := by positivity
  rcases le_or_gt 0 X with hX0 | hX0
  · have h8 := mul_le_mul_of_nonneg_right h4' hX0
    linarith
  · have h8 : ((p + 1 : ℕ) * (q + 1 : ℕ) : ℤ) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC hX0.le
    have h9 : (0 : ℤ) ≤ Fintype.card {ef : E × E // F.I ef.1 ef.2 ≠ 0} := Nat.cast_nonneg _
    linarith

end CrossingLemma.Grid
