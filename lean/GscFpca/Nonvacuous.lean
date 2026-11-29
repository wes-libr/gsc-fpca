/-
Sanity check: the hypotheses of the stability lemma are jointly satisfiable, so `stability`
is not vacuous. Instance: k = 1, m = 1, F = F⁰ = 0, D = D⁰ = I, σ² = σ₀² = 1, f̄ = 0,
d_min = 1, κ̄ = 1, r = 1/100 (C_M = 5, so r ≤ (2κ̄C_M)⁻¹ = 1/10).
-/
import GscFpca.Lipschitz

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

example : StabSetting (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 1 1 0 1 1 (1 / 100) := by
  have hq : ∀ v : EuclideanSpace ℝ (Fin 1), 1 * ‖v‖ ^ 2 ≤ ⟪v, act (1 : Matrix (Fin 1) (Fin 1) ℝ) v⟫ := by
    intro v; rw [act_one, real_inner_self_eq_norm_sq, one_mul]
  refine
    { fbar_nn := le_refl 0, dmin_pos := one_pos, σ02_pos := one_pos, σ2_pos := one_pos,
      kap_pos := one_pos, r_pos := by norm_num, r_le_one := by norm_num,
      r_le_dmin := by norm_num, r_le_M := ?_, rows0 := ?_, rowsd := ?_, Dd := ?_, σd := ?_,
      Ds := transpose_one, D0s := transpose_one, D0q := hq, M0q := ?_ }
  · unfold CM CLam; norm_num
  · intro j
    have : (0 : Matrix (Fin 1) (Fin 1) ℝ) j = 0 := rfl
    rw [this, toLp_zero, norm_zero]
  · intro j
    have : ((0 : Matrix (Fin 1) (Fin 1) ℝ) - 0) j = 0 := by rw [sub_zero]; rfl
    rw [this, toLp_zero, norm_zero]; norm_num
  · simp
  · simp
  · intro v
    have := hq v
    simpa [inv_one] using this

end GscFpca
