import CrossingLemma.AllGraphs
import Mathlib.Data.Nat.Choose.Cast

/-! Graphs with as many edges as a critical graph: the inequality for all graphs gives at least as many crossings as in
the known drawing of the complete graph with `c` vertices. -/

noncomputable section
open Finset
open scoped BigOperators Classical
open OAI OAI.Paper170

namespace CrossingLemma

/-- Let `c ≥ 9`. A graph with `n ≥ c + 2` vertices and at least `((c - 1) n + c - 3) / 2` edges has at least as many
crossings as the known drawings of the complete graph with `c` vertices. By a theorem of Dirac, every `c`-critical graph
except the complete graph satisfies these conditions. -/
theorem crossing_number_critical {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (c : ℕ) (hc : 9 ≤ c)
    (hn : c + 2 ≤ Fintype.card V) (he : (c - 1) * Fintype.card V + (c - 3) ≤ 2 * Fintype.card E) :
    c / 2 * ((c - 1) / 2) * ((c - 2) / 2) * ((c - 3) / 2) ≤ 4 * ordinaryCrossingNumber G := by
  obtain ⟨j, hj, hcj⟩ : ∃ j, 2 ≤ j ∧ (c = 2 * j + 5 ∨ c = 2 * j + 6) := ⟨(c - 5) / 2, by omega, by omega⟩
  have key := crossing_number_all G (j + 1) (by omega)
  have hA : (2 : ℤ) * (((j + 1).choose 2 : ℕ) : ℤ) = (j + 1) * j := by
    have h2 : 2 * (j + 1).choose 2 = (j + 1) * j := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (j + 1) j]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
    exact_mod_cast h2
  have hB : (2 : ℤ) * (((j + 1 + 2).choose 2 : ℕ) : ℤ) = (j + 3) * (j + 2) := by
    have h2 : 2 * (j + 3).choose 2 = (j + 3) * (j + 2) := by
      rw [Nat.choose_two_right, show j + 3 - 1 = j + 2 by omega, mul_comm (j + 3) (j + 2)]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (j + 2)).two_dvd
    exact_mod_cast h2
  set A : ℤ := (((j + 1).choose 2 : ℕ) : ℤ) with hAd
  set B : ℤ := (((j + 1 + 2).choose 2 : ℕ) : ℤ) with hBd
  set n : ℤ := (Fintype.card V : ℤ) with hnd
  set e : ℤ := (Fintype.card E : ℤ) with hed
  have hA0 : 0 ≤ A := by positivity
  have hjz : (2 : ℤ) ≤ j := by exact_mod_cast hj
  push_cast at key
  rcases hcj with rfl | rfl
  · -- odd `c`
    have he' : ((2 * j + 4 : ℕ) : ℤ) * n + ((2 * j + 2 : ℕ) : ℤ) ≤ 2 * e := by
      have : (2 * j + 4) * Fintype.card V + (2 * j + 2) ≤ 2 * Fintype.card E := by simpa using he
      rw [hnd, hed]
      exact_mod_cast this
    push_cast at he'
    have hx : (j : ℤ) + 1 ≤ e - (j + 1 + 1) * n := by linarith
    have h1 : A * (j + 1 + B) ≤ ordinaryCrossingNumber G :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hA0) key
    have h2 : (4 : ℤ) * (A * (j + 1 + B)) = j * (j + 1) * (j ^ 2 + 7 * j + 8) := by
      have : (4 : ℤ) * (A * (j + 1 + B)) = (2 * A) * (2 * j + 2 + 2 * B) := by ring
      rw [this, hA, hB]; ring
    have h3 : ((j : ℤ) + 2) * (j + 2) * (j + 1) * (j + 1) ≤ 4 * ordinaryCrossingNumber G := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ j + 1 by linarith) (show (0 : ℤ) ≤ 2 * j ^ 2 - 4 by nlinarith)]
    have e1 : (2 * j + 5) / 2 = j + 2 := by omega
    have e2 : (2 * j + 5 - 1) / 2 = j + 2 := by omega
    have e3 : (2 * j + 5 - 2) / 2 = j + 1 := by omega
    have e4 : (2 * j + 5 - 3) / 2 = j + 1 := by omega
    rw [e1, e2, e3, e4]
    exact_mod_cast h3
  · -- even `c`
    have he' : ((2 * j + 5 : ℕ) : ℤ) * n + ((2 * j + 3 : ℕ) : ℤ) ≤ 2 * e := by
      have : (2 * j + 5) * Fintype.card V + (2 * j + 3) ≤ 2 * Fintype.card E := by simpa using he
      rw [hnd, hed]
      exact_mod_cast this
    have hn' : (2 * j + 8 : ℤ) ≤ n := by
      rw [hnd]
      exact_mod_cast (show 2 * j + 8 ≤ Fintype.card V by omega)
    push_cast at he'
    have hx : 2 * (j : ℤ) + 6 ≤ e - (j + 1 + 1) * n := by
      have : 4 * (j : ℤ) + 11 ≤ 2 * (e - (j + 1 + 1) * n) := by linarith
      omega
    have h1 : A * (2 * j + 6 + B) ≤ ordinaryCrossingNumber G :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hA0) key
    have h2 : (4 : ℤ) * (A * (2 * j + 6 + B)) = j * (j + 1) * (j + 3) * (j + 6) := by
      have : (4 : ℤ) * (A * (2 * j + 6 + B)) = (2 * A) * (4 * j + 12 + 2 * B) := by ring
      rw [this, hA, hB]; ring
    have h3 : ((j : ℤ) + 3) * (j + 2) * (j + 2) * (j + 1) ≤ 4 * ordinaryCrossingNumber G := by
      have h4 : ((j : ℤ) + 3) * (j + 2) * (j + 2) * (j + 1) ≤ j * (j + 1) * (j + 3) * (j + 6) := by
        have : (0 : ℤ) ≤ (j + 1) * (j + 3) * (2 * j - 4) := by
          apply mul_nonneg <;> [positivity; linarith]
        nlinarith
      linarith
    have e1 : (2 * j + 6) / 2 = j + 3 := by omega
    have e2 : (2 * j + 6 - 1) / 2 = j + 2 := by omega
    have e3 : (2 * j + 6 - 2) / 2 = j + 2 := by omega
    have e4 : (2 * j + 6 - 3) / 2 = j + 1 := by omega
    rw [e1, e2, e3, e4]
    exact_mod_cast h3

end CrossingLemma
