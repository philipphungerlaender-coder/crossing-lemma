import CrossingLemma.Grid
import CrossingLemma.Corner

/-! The exchange lemma, the dimension, and the argument at a vertex for the spaces of `Grid.lean`. -/

noncomputable section
open Finset Module
open scoped BigOperators

namespace CrossingLemma.Grid

open CrossingLemma.Lines (Pol Pol_le Pol_mul Pol_zero Pol_zero_of_finite surjective_of_injective card_Ico_int)

/-- The first factors in the decomposition of `ell σ x * ell (!σ) u`. -/
def facA (σ : Bool) : Fin 4 → Fun := ![fun P => P σ * P (!σ), fun P => -P σ, fun P => -P (!σ), 1]

/-- The second factors. -/
def facB (σ : Bool) : Fin 4 → Fun := ![1, fun P => P (!σ), fun P => P σ, fun P => P σ * P (!σ)]

theorem coord_self (σ : Bool) : (fun P => P σ : Fun) ∈ Gr σ 1 1 := by
  have h : (fun P => P σ : Fun) = -(ell σ 0) := by funext P; simp [ell]
  rw [h]; exact Submodule.neg_mem _ (Gr_le σ le_rfl (Nat.zero_le 1) (ell_mem_self σ 0))

theorem coord_other (σ : Bool) : (fun P => P (!σ) : Fun) ∈ Gr σ 1 1 := by
  have h : (fun P => P (!σ) : Fun) = -(ell (!σ) 0) := by funext P; simp [ell]
  rw [h]; exact Submodule.neg_mem _ (Gr_le σ (Nat.zero_le 1) le_rfl (ell_mem_other σ 0))

theorem coord_mul (σ : Bool) : (fun P => P σ * P (!σ) : Fun) ∈ Gr σ 1 1 := by
  have h : (fun P => P σ * P (!σ) : Fun) = ell σ 0 * ell (!σ) 0 := by
    funext P; simp only [Pi.mul_apply, ell]; ring
  rw [h]; exact ell_mul_self σ 0 (ell_mem_other σ 0)

theorem facA_mem (σ : Bool) (j : Fin 4) : facA σ j ∈ Gr σ 1 1 := by
  fin_cases j
  · exact coord_mul σ
  · exact Submodule.neg_mem _ (coord_self σ)
  · exact Submodule.neg_mem _ (coord_other σ)
  · exact one_mem σ 1 1

theorem facB_mem (σ : Bool) (j : Fin 4) : facB σ j ∈ Gr σ 1 1 := by
  fin_cases j
  · exact one_mem σ 1 1
  · exact coord_other σ
  · exact coord_self σ
  · exact coord_mul σ

theorem ell_mul_ell_apply (σ : Bool) (P Q : Bool → ℝ) :
    ell σ (P σ) Q * ell (!σ) (P (!σ)) Q = ∑ j, facA σ j P * facB σ j Q := by
  simp only [Fin.sum_univ_four, facA, facB]
  simp only [Matrix.cons_val, Pi.one_apply, ell]
  ring

theorem ell_mul_ell (σ : Bool) (P : Bool → ℝ) :
    ell σ (P σ) * ell (!σ) (P (!σ)) = ∑ j, facA σ j P • facB σ j := by
  funext Q
  have := ell_mul_ell_apply σ P Q
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

/-- A linear map is determined by the values at `P` of the images of the multiples of
`ell σ (P σ) * ell (!σ) (P (!σ))`. -/
theorem exchange_inj (σ : Bool) {a b : ℕ} (W : Fun →ₗ[ℝ] Fun) (hW : ∀ g ∈ Gr σ (a + 1) (b + 1), W g ∈ Gr σ a b)
    (h0 : ∀ P, ∀ h ∈ Gr σ a b, W (ell σ (P σ) * (ell (!σ) (P (!σ)) * h)) P = 0) :
    ∀ g ∈ Gr σ (a + 1) (b + 1), W g = 0 := by
  have h1 : ∀ x u, ∀ k ∈ Gr σ a (b + 1), W (ell σ x * k) (mk σ x u) = 0 := by
    intro x u k hk
    have := zero_count σ (a := a) (b := b)
      (LinearMap.pi fun u => (LinearMap.proj (R := ℝ) (φ := fun _ : Bool → ℝ => ℝ) (mk σ x u)).comp
        (W.comp (LinearMap.mulLeft ℝ (ell σ x))))
      (fun g hg => other_mem (hW _ (ell_mul_self σ x hg)) x)
      (fun u h hh => by
        have := h0 (mk σ x u) h hh
        rw [mk_self, mk_other] at this
        exact this) k hk
    exact congrFun this u
  intro g hg
  funext P
  rw [← mk_eta σ P]
  have hg' : g ∈ Gr (!σ) (b + 1) (a + 1) := by rwa [Gr_not]
  have := zero_count (!σ) (a := b + 1) (b := a)
    (LinearMap.pi fun x => (LinearMap.proj (R := ℝ) (φ := fun _ : Bool → ℝ => ℝ) (mk σ x (P (!σ)))).comp W)
    (fun g hg => self_mem (hW g (by rwa [Gr_not] at hg)) (P (!σ)))
    (fun x k hk => by
      rw [Bool.not_not]
      exact h1 x (P (!σ)) k (by rwa [Gr_not] at hk)) g hg'
  exact congrFun this (P σ)

/-- Every linear map from `Gr σ a b` to `Gr σ (a + 1) (b + 1)` comes from a linear map in the other direction. -/
theorem exchange_surj (σ : Bool) {a b : ℕ} (H : Fun →ₗ[ℝ] Fun) (hH : ∀ h ∈ Gr σ a b, H h ∈ Gr σ (a + 1) (b + 1)) :
    ∃ W : Fun →ₗ[ℝ] Fun, (∀ g ∈ Gr σ (a + 1) (b + 1), W g ∈ Gr σ a b) ∧
      ∀ P, ∀ h ∈ Gr σ a b, W (ell σ (P σ) * (ell (!σ) (P (!σ)) * h)) P = H h P := by
  have hm : ∀ f ∈ Gr σ 1 1, ∀ h ∈ Gr σ a b, f * h ∈ Gr σ (a + 1) (b + 1) := by
    intro f hf h hh
    have := mul_mem σ hf hh
    rwa [add_comm 1 a, add_comm 1 b] at this
  let μ : Fin 4 → (Gr σ a b →ₗ[ℝ] Gr σ (a + 1) (b + 1)) := fun j =>
    { toFun := fun h => ⟨facB σ j * h.val, hm _ (facB_mem σ j) _ h.property⟩
      map_add' := by intro h h'; apply Subtype.ext; simp [mul_add]
      map_smul' := by intro c h; apply Subtype.ext; simp }
  let ν : Fin 4 → (Gr σ a b →ₗ[ℝ] Gr σ (a + 1) (b + 1)) := fun j =>
    { toFun := fun h => ⟨facA σ j * h.val, hm _ (facA_mem σ j) _ h.property⟩
      map_add' := by intro h h'; apply Subtype.ext; simp [mul_add]
      map_smul' := by intro c h; apply Subtype.ext; simp }
  let Γ : (Gr σ (a + 1) (b + 1) →ₗ[ℝ] Gr σ a b) →ₗ[ℝ] (Gr σ a b →ₗ[ℝ] Gr σ (a + 1) (b + 1)) :=
    { toFun := fun W => ∑ j, (ν j).comp (W.comp (μ j))
      map_add' := by
        intro W W'
        simp only [LinearMap.add_comp, LinearMap.comp_add, sum_add_distrib]
      map_smul' := by
        intro c W
        simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_sum, RingHom.id_apply] }
  have hΓ : ∀ (W : Fun →ₗ[ℝ] Fun) (W' : Gr σ (a + 1) (b + 1) →ₗ[ℝ] Gr σ a b), (∀ g, W g.val = (W' g).val) →
      ∀ P, ∀ h : Gr σ a b, W (ell σ (P σ) * (ell (!σ) (P (!σ)) * h.val)) P = (Γ W' h).val P := by
    intro W W' hWW P h
    have h1 : ell σ (P σ) * (ell (!σ) (P (!σ)) * h.val) = ∑ j, facA σ j P • (facB σ j * h.val) := by
      rw [← mul_assoc, ell_mul_ell, sum_mul]
      apply sum_congr rfl; intro j _
      rw [smul_mul_assoc]
    rw [h1, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (Γ W' h).val = ∑ j, facA σ j * (W' (μ j h)).val := by
      simp only [Γ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, Submodule.coe_sum]
      rfl
    rw [h2]
    simp only [Finset.sum_apply, Pi.mul_apply]
    apply sum_congr rfl; intro j _
    rw [← hWW]; rfl
  have hinj : Function.Injective Γ := by
    rw [injective_iff_map_eq_zero]
    intro W' hW'
    obtain ⟨W, hW⟩ := LinearMap.exists_extend ((Gr σ a b).subtype.comp W')
    have hW1 : ∀ g : Gr σ (a + 1) (b + 1), W g.val = (W' g).val := fun g => LinearMap.congr_fun hW g
    have h1 := exchange_inj σ W (fun g hg => by rw [hW1 ⟨g, hg⟩]; exact (W' ⟨g, hg⟩).property) (by
      intro P h hh
      rw [hΓ W W' hW1 P ⟨h, hh⟩, hW']; rfl)
    ext1 g
    apply Subtype.ext
    rw [← hW1, h1 _ g.property]; rfl
  obtain ⟨W', hW'⟩ := surjective_of_injective Γ hinj (H.restrict hH)
  obtain ⟨W, hW⟩ := LinearMap.exists_extend ((Gr σ a b).subtype.comp W')
  have hW1 : ∀ g : Gr σ (a + 1) (b + 1), W g.val = (W' g).val := fun g => LinearMap.congr_fun hW g
  refine ⟨W, fun g hg => by rw [hW1 ⟨g, hg⟩]; exact (W' ⟨g, hg⟩).property, ?_⟩
  intro P h hh
  rw [hΓ W W' hW1 P ⟨h, hh⟩, hW']
  rfl

/-- The dimension of `Gr σ a b` is at least `(a + 1) (b + 1)`. -/
theorem le_finrank (σ : Bool) (a b : ℕ) : (a + 1) * (b + 1) ≤ finrank ℝ (Gr σ a b) := by
  classical
  let t : ∀ {n : ℕ}, Fin n → ℝ := fun i => ((i : ℕ) : ℝ)
  have ht : ∀ n, Function.Injective (t (n := n)) := fun n i j h => Fin.ext (Nat.cast_injective h)
  let f : Fin (a + 1) × Fin (b + 1) → Gr σ a b := fun p =>
    ⟨(∏ i ∈ univ.erase p.1, ell σ (t i)) * ∏ j ∈ univ.erase p.2, ell (!σ) (t j), by
      have h1 : ∏ i ∈ univ.erase p.1, ell σ (t i) ∈ Gr σ a 0 := by
        have := prod_ell_mem (!σ) (univ.erase p.1) t
        rw [Bool.not_not, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
          Gr_not] at this
        exact this
      have h2 : ∏ j ∈ univ.erase p.2, ell (!σ) (t j) ∈ Gr σ 0 b := by
        have := prod_ell_mem σ (univ.erase p.2) t
        rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
      have := mul_mem σ h1 h2
      rwa [add_zero, zero_add] at this⟩
  have hf : ∀ p q : Fin (a + 1) × Fin (b + 1), (f p).val (mk σ (t q.1) (t q.2)) =
      (∏ i ∈ univ.erase p.1, (t i - t q.1)) * ∏ j ∈ univ.erase p.2, (t j - t q.2) := by
    intro p q
    simp only [f, Pi.mul_apply, Finset.prod_apply, ell, mk_self, mk_other]
  have h0 : ∀ p q : Fin (a + 1) × Fin (b + 1), p ≠ q → (f p).val (mk σ (t q.1) (t q.2)) = 0 := by
    intro p q hpq
    rw [hf]
    by_cases h1 : p.1 = q.1
    · have h2 : q.2 ≠ p.2 := fun h => hpq (Prod.ext h1 h.symm)
      rw [prod_eq_zero (mem_erase.mpr ⟨h2, mem_univ _⟩) (sub_self _), mul_zero]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h1, mem_univ _⟩) (sub_self _), zero_mul]
  have h1 : ∀ p : Fin (a + 1) × Fin (b + 1), (f p).val (mk σ (t p.1) (t p.2)) ≠ 0 := by
    intro p
    rw [hf]
    apply mul_ne_zero <;> apply prod_ne_zero_iff.mpr <;> intro i hi <;>
      exact sub_ne_zero.mpr ((ht _).ne (mem_erase.mp hi).1)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h2 := congrArg (fun g : Gr σ a b => g.val (mk σ (t q.1) (t q.2))) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply] at h2
    rw [sum_eq_single q] at h2
    · exact (mul_eq_zero.mp h2).resolve_right (h1 q)
    · intro p _ hpq; rw [h0 p q hpq, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have h2 := hli.fintype_card_le_finrank
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2

/-! The functions at the corners of a vertex. -/

variable {σ : Bool} {a b d : ℕ} {x : ℤ → ℝ} {s : ℝ} {R : ℤ → (Fun →ₗ[ℝ] (ℝ → ℝ))} {φ : ℤ → ℝ → ℝ}

theorem window_mem {A B : ℤ} {c : ℕ} (h : B = A + c) : (∏ j ∈ Finset.Ico A B, ell (!σ) (x j)) ∈ Gr σ 0 c := by
  have h1 := prod_ell_mem σ (Finset.Ico A B) x
  rwa [card_Ico_int h] at h1

theorem window_zero (hd : b + 2 ≤ d) (hx : ∀ i j : ℤ, i < j → j < i + d → x i ≠ x j)
    (hdeg : ∀ l, ∀ g ∈ Gr σ (a + 1) (b + 1), R l g ∈ Pol b)
    (hb : ∀ l, ∀ k ∈ Gr σ (a + 1) b, R l (ell (!σ) (x l) * k) (x l) = 0)
    (hj : ∀ l, ∀ g ∈ Gr σ (a + 1) (b + 1), R l g - R (l + 1) g = g (mk σ s (x l)) • φ l)
    {A B l : ℤ} (hA : A ≤ l) (hB : l ≤ B) (hAB : B = A + (b + 1 : ℕ)) {k : Fun} (hk : k ∈ Gr σ (a + 1) 0) :
    R l ((∏ j ∈ Finset.Ico A B, ell (!σ) (x j)) * k) = 0 := by
  set g : Fun := (∏ j ∈ Finset.Ico A B, ell (!σ) (x j)) * k with hg
  have hcard := card_Ico_int hAB
  have hgm : g ∈ Gr σ (a + 1) (b + 1) := by
    have h1 := mul_mem σ (window_mem (σ := σ) (x := x) hAB) hk
    rwa [zero_add, add_zero] at h1
  have hvan : ∀ j ∈ Finset.Ico A B, g (mk σ s (x j)) = 0 := by
    intro j hjm
    rw [hg, ← mul_prod_erase _ _ hjm]
    simp only [Pi.mul_apply, ell, mk_other, sub_self, zero_mul]
  have hconst : ∀ n : ℕ, A + n ≤ B → R (A + n) g = R A g := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by push_cast at hn; omega)
      have h2 := hj (A + n) g hgm
      rw [hvan (A + n) (by rw [Finset.mem_Ico]; push_cast at hn; omega), zero_smul, sub_eq_zero] at h2
      rw [← h1, h2]; push_cast; rw [add_assoc]
  have hall : ∀ j, A ≤ j → j ≤ B → R j g = R l g := by
    intro j h1 h2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h1)
    obtain ⟨n', hn'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
    have h3 := hconst n (by omega)
    have h4 := hconst n' (by omega)
    rw [show A + (n : ℤ) = j by omega] at h3
    rw [show A + (n' : ℤ) = l by omega] at h4
    rw [h3, h4]
  have hinj : Set.InjOn x (Finset.Ico A B : Finset ℤ) := by
    intro i hi j hj' hij
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx i j h (by omega) hij
    · exact hx j i h (by omega) hij.symm
  apply Pol_zero (hdeg l g hgm) ((Finset.Ico A B).image x) (by rw [card_image_of_injOn hinj, hcard]; omega)
  intro u hu
  obtain ⟨j, hjm, rfl⟩ := mem_image.mp hu
  have hj' := Finset.mem_Ico.mp hjm
  rw [← hall j hj'.1 hj'.2.le, hg, ← mul_prod_erase _ _ hjm, mul_assoc]
  apply hb
  have h1 := prod_ell_mem σ ((Finset.Ico A B).erase j) x
  rw [card_erase_of_mem hjm, hcard, Nat.add_sub_cancel] at h1
  have h2 := mul_mem σ h1 hk
  rwa [zero_add, add_zero] at h2

/-- The functions at the corners of a vertex vanish. -/
theorem corner_zero (hd : b + 2 ≤ d) (hx : ∀ i j : ℤ, i < j → j < i + d → x i ≠ x j)
    (hdeg : ∀ l, ∀ g ∈ Gr σ (a + 1) (b + 1), R l g ∈ Pol b)
    (hb : ∀ l, ∀ k ∈ Gr σ (a + 1) b, R l (ell (!σ) (x l) * k) (x l) = 0)
    (hj : ∀ l, ∀ g ∈ Gr σ (a + 1) (b + 1), R l g - R (l + 1) g = g (mk σ s (x l)) • φ l) (l : ℤ) :
    ∀ g ∈ Gr σ (a + 1) (b + 1), R l g = 0 := by
  have key : ∀ n c : ℕ, c + n = b + 1 → ∀ A B : ℤ, A ≤ l → l ≤ B → B = A + c → ∀ k ∈ Gr σ (a + 1) n,
      R l ((∏ j ∈ Finset.Ico A B, ell (!σ) (x j)) * k) = 0 := by
    intro n
    induction n with
    | zero =>
      intro c hc A B hA hB hAB k hk
      obtain rfl : c = b + 1 := by omega
      exact window_zero hd hx hdeg hb hj hA hB hAB hk
    | succ n ih =>
      intro c hc A B hA hB hAB
      have h1 := Gr_succ_le σ (a := a + 1) (b := n) (s := x (A - 1)) (s' := x B)
        (hx _ _ (by omega) (by omega))
        (LinearMap.ker ((R l).comp (LinearMap.mulLeft ℝ (∏ j ∈ Finset.Ico A B, ell (!σ) (x j)))))
        (by
          intro g hg
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
          have h2 := ih (c + 1) (by omega) (A - 1) B (by omega) hB (by push_cast; omega) g hg
          have h3 : Finset.Ico (A - 1) B = insert (A - 1) (Finset.Ico A B) := by
            ext j; simp only [Finset.mem_Ico, mem_insert]; omega
          rw [h3, prod_insert (by simp)] at h2
          rw [← h2]
          congr 1
          ring)
        (by
          intro g hg
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
          have h2 := ih (c + 1) (by omega) A (B + 1) hA (by omega) (by push_cast; omega) g hg
          have h3 : Finset.Ico A (B + 1) = insert B (Finset.Ico A B) := by
            ext j; simp only [Finset.mem_Ico, mem_insert]; omega
          rw [h3, prod_insert (by simp)] at h2
          rw [← h2]
          congr 1
          ring)
      exact fun k hk => h1 hk
  intro g hg
  have := key (b + 1) 0 (by omega) l l le_rfl le_rfl (by simp) g hg
  simpa using this

end CrossingLemma.Grid
