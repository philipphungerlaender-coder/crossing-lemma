import CrossingLemma.Exchange

/-! The local argument at a vertex: functions attached to the corners between consecutive edges. -/

noncomputable section
open Finset Module
open scoped BigOperators

namespace CrossingLemma.Lines

variable {m d : ℕ} {x : ℤ → ℝ} {s : ℝ} {R : ℤ → (Fun →ₗ[ℝ] (ℝ → ℝ))} {φ : ℤ → ℝ → ℝ}

theorem card_Ico_int {A B : ℤ} {c : ℕ} (h : B = A + c) : (Finset.Ico A B).card = c := by
  rw [Int.card_Ico, h]; simp

/-- `R l` vanishes on the multiples of a product of `m + 1` consecutive factors next to the corner `l`. -/
theorem window_zero (hd : m + 2 ≤ d) (hx : ∀ a b : ℤ, a < b → b < a + d → x a ≠ x b)
    (hdeg : ∀ l, ∀ g ∈ Sy (m + 2), R l g ∈ Pol m)
    (hb : ∀ l, ∀ k ∈ Sy (m + 1), R l (ell (x l) * k) (x l) = 0)
    (hj : ∀ l, ∀ g ∈ Sy (m + 2), R l g - R (l + 1) g = g s (x l) • φ l)
    {A B l : ℤ} (hA : A ≤ l) (hB : l ≤ B) (hAB : B = A + (m + 1 : ℕ)) {k : Fun} (hk : k ∈ Sy 1) :
    R l ((∏ j ∈ Finset.Ico A B, ell (x j)) * k) = 0 := by
  set g : Fun := (∏ j ∈ Finset.Ico A B, ell (x j)) * k with hg
  have hcard := card_Ico_int hAB
  have hgm : g ∈ Sy (m + 2) := by
    have h1 := prod_ell_mem (Finset.Ico A B) x
    rw [hcard] at h1
    have h2 : g ∈ Sy (m + 1 + 1) := mul_mem h1 hk
    exact h2
  have hvan : ∀ j ∈ Finset.Ico A B, g s (x j) = 0 := by
    intro j hjm
    rw [hg, ← mul_prod_erase _ _ hjm]
    simp only [Pi.mul_apply, ell, sub_self, mul_zero, zero_mul]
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
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h1)
    obtain ⟨b, hb'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
    have h3 := hconst a (by omega)
    have h4 := hconst b (by omega)
    rw [show A + (a : ℤ) = j by omega] at h3
    rw [show A + (b : ℤ) = l by omega] at h4
    rw [h3, h4]
  have hinj : Set.InjOn x (Finset.Ico A B : Finset ℤ) := by
    intro a ha b hb' hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx a b h (by omega) hab
    · exact hx b a h (by omega) hab.symm
  apply Pol_zero (hdeg l g hgm) ((Finset.Ico A B).image x) (by rw [card_image_of_injOn hinj, hcard]; omega)
  intro u hu
  obtain ⟨j, hjm, rfl⟩ := mem_image.mp hu
  have hj' := Finset.mem_Ico.mp hjm
  rw [← hall j hj'.1 hj'.2.le, hg, ← mul_prod_erase _ _ hjm, mul_assoc]
  apply hb
  have h1 := prod_ell_mem ((Finset.Ico A B).erase j) x
  rw [card_erase_of_mem hjm, hcard, Nat.add_sub_cancel] at h1
  exact mul_mem h1 hk

/-- The functions at the corners of a vertex vanish. -/
theorem corner_zero (hd : m + 2 ≤ d) (hx : ∀ a b : ℤ, a < b → b < a + d → x a ≠ x b) (hs : ∀ a, x a ≠ s)
    (hdeg : ∀ l, ∀ g ∈ Sy (m + 2), R l g ∈ Pol m)
    (ha : ∀ l, ∀ k ∈ Sy (m + 1), R l (ell s * k) = 0)
    (hb : ∀ l, ∀ k ∈ Sy (m + 1), R l (ell (x l) * k) (x l) = 0)
    (hj : ∀ l, ∀ g ∈ Sy (m + 2), R l g - R (l + 1) g = g s (x l) • φ l) (l : ℤ) :
    ∀ g ∈ Sy (m + 2), R l g = 0 := by
  have key : ∀ n c : ℕ, c + n = m + 1 → ∀ A B : ℤ, A ≤ l → l ≤ B → B = A + c → ∀ k ∈ Sy (n + 1),
      R l ((∏ j ∈ Finset.Ico A B, ell (x j)) * k) = 0 := by
    intro n
    induction n with
    | zero =>
      intro c hc A B hA hB hAB k hk
      obtain rfl : c = m + 1 := by omega
      exact window_zero hd hx hdeg hb hj hA hB hAB hk
    | succ n ih =>
      intro c hc A B hA hB hAB
      have hGm : (∏ j ∈ Finset.Ico A B, ell (x j)) ∈ Sy c := by
        have h1 := prod_ell_mem (Finset.Ico A B) x
        rwa [card_Ico_int hAB] at h1
      have h1 := Sy_succ_le (k := n + 1) (a := s) (b := x (A - 1)) (c := x B) (hs _).symm (hs _).symm
        (hx _ _ (by omega) (by omega))
        (LinearMap.ker ((R l).comp (LinearMap.mulLeft ℝ (∏ j ∈ Finset.Ico A B, ell (x j)))))
        (by
          intro g hg
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_left_comm]
          apply ha
          have := mul_mem hGm hg
          rwa [show c + (n + 1) = m + 1 by omega] at this)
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
  have := key (m + 1) 0 (by omega) l l le_rfl le_rfl (by simp) g hg
  simpa using this

end CrossingLemma.Lines
