/-
GSC-FPCA, Appendix C, "Event-time set and estimands":
elementary inequalities for the design quantities N*, h_N and w_N.

Paper: for a window O with n_i = |O_i| ≥ 1 and m_i ≥ 1 pre-treatment observations,
  N* = |O|² / Σ n_i²,  h_N = |O|⁻¹ Σ n_i/m_i,  w_N = |O|⁻² Σ n_i²/m_i,
and the paper states  N* ≤ |O|,  N* ≤ #contributing units,  h_N ≤ 1/m̲,  w_N ≤ (N* m̲)⁻¹.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Finset

namespace GscFpca

variable {ι : Type*} (s : Finset ι) (n m : ι → ℝ)

/-- |O| = Σ n_i. -/
noncomputable def Osz : ℝ := ∑ i ∈ s, n i
/-- N* = |O|² / Σ n_i². -/
noncomputable def Nstar : ℝ := (Osz s n) ^ 2 / ∑ i ∈ s, n i ^ 2
/-- h_N = |O|⁻¹ Σ n_i/m_i. -/
noncomputable def hN : ℝ := (∑ i ∈ s, n i / m i) / Osz s n
/-- w_N = |O|⁻² Σ n_i²/m_i. -/
noncomputable def wN : ℝ := (∑ i ∈ s, n i ^ 2 / m i) / (Osz s n) ^ 2

variable {s n m}

lemma Osz_pos (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) : 0 < Osz s n :=
  Finset.sum_pos (fun i hi => by linarith [hn i hi]) hs

lemma sumsq_pos (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) : 0 < ∑ i ∈ s, n i ^ 2 :=
  Finset.sum_pos (fun i hi => by have := hn i hi; positivity) hs

/-- N* ≤ |O| (uses n_i ≥ 1). -/
theorem Nstar_le_Osz (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) : Nstar s n ≤ Osz s n := by
  have hO := Osz_pos hs hn
  have hS := sumsq_pos hs hn
  have key : Osz s n ≤ ∑ i ∈ s, n i ^ 2 := by
    unfold Osz
    apply Finset.sum_le_sum
    intro i hi
    have := hn i hi
    nlinarith
  unfold Nstar
  rw [div_le_iff₀ hS]
  calc Osz s n ^ 2 = Osz s n * Osz s n := by ring
    _ ≤ Osz s n * ∑ i ∈ s, n i ^ 2 := by gcongr

/-- N* is at most the number of contributing units (Cauchy–Schwarz). -/
theorem Nstar_le_card (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) : Nstar s n ≤ s.card := by
  have hS := sumsq_pos hs hn
  unfold Nstar Osz
  rw [div_le_iff₀ hS]
  exact sq_sum_le_card_mul_sum_sq

/-- h_N ≤ 1/m̲ when every m_i ≥ m̲ > 0. -/
theorem hN_le (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) {mlow : ℝ} (hml : 0 < mlow)
    (hm : ∀ i ∈ s, mlow ≤ m i) : hN s n m ≤ 1 / mlow := by
  have hO := Osz_pos hs hn
  unfold hN
  rw [div_le_iff₀ hO]
  calc ∑ i ∈ s, n i / m i ≤ ∑ i ∈ s, n i / mlow := by
        apply Finset.sum_le_sum
        intro i hi
        have := hn i hi
        exact div_le_div_of_nonneg_left (by linarith) hml (hm i hi)
    _ = 1 / mlow * Osz s n := by
        unfold Osz; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

/-- w_N ≤ (N* m̲)⁻¹ when every m_i ≥ m̲ > 0. -/
theorem wN_le (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) {mlow : ℝ} (hml : 0 < mlow)
    (hm : ∀ i ∈ s, mlow ≤ m i) : wN s n m ≤ 1 / (Nstar s n * mlow) := by
  have hO := Osz_pos hs hn
  have hS := sumsq_pos hs hn
  have h1 : ∑ i ∈ s, n i ^ 2 / m i ≤ (∑ i ∈ s, n i ^ 2) / mlow := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_left (by positivity) hml (hm i hi)
  have e : 1 / (Nstar s n * mlow) = (∑ i ∈ s, n i ^ 2) / mlow / (Osz s n) ^ 2 := by
    unfold Nstar
    field_simp
  rw [e]
  unfold wN
  gcongr

/-- h_N ≤ 1/m̲ is the same as the paper's h_N ≤ m̲⁻¹; and w_N ≤ 1/(N* m̲) ≤ 1/m̲ since N* ≥ 1. -/
theorem one_le_Nstar (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) : 1 ≤ Nstar s n := by
  have hS := sumsq_pos hs hn
  unfold Nstar Osz
  rw [le_div_iff₀ hS, one_mul]
  -- Σ n_i² ≤ (Σ n_i)² for nonnegative n_i
  have hnn : ∀ i ∈ s, 0 ≤ n i := fun i hi => by linarith [hn i hi]
  calc ∑ i ∈ s, n i ^ 2 = ∑ i ∈ s, n i * n i := by simp [sq]
    _ ≤ ∑ i ∈ s, n i * ∑ j ∈ s, n j := by
        apply Finset.sum_le_sum; intro i hi
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn hi) (hnn i hi)
    _ = (∑ i ∈ s, n i) ^ 2 := by rw [← Finset.sum_mul]; ring

end GscFpca
