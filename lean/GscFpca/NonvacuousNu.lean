import GscFpca.NuBounds
open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace GscFpca

-- k = 1, one treated unit with m = 1: F⁰ = [1], D⁰ = [1], σ₀² = 1, so M⁰ = [2], R⁰ = [1/2],
-- G⁰ = [1/2]: Assumption "Pooled pre-period" holds with γ = 1/2, κ̄ = 1, f̄ = 1, d_min = 1.
example : PooledSetting (P := fun _ : Unit => Fin 1) {()} (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    1 1 1 1 1 (1 / 2) := by
  have hR : Rmat (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = (1 / 2 : ℝ) • 1 := by
    unfold Rmat Mmat
    have : ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 + (1:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) =
        (2 : ℝ) • 1 := by
      rw [inv_one, transpose_one, Matrix.one_mul, one_smul, two_smul]
    rw [this, inv_one, one_smul, Matrix.mul_one]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hq1 : ∀ v : EuclideanSpace ℝ (Fin 1), 1 * ‖v‖ ^ 2 ≤ ⟪v, act (1 : Matrix (Fin 1) (Fin 1) ℝ) v⟫ := by
    intro v; rw [act_one, real_inner_self_eq_norm_sq, one_mul]
  refine ⟨fun i _ => ?_, by norm_num, by simp, ?_⟩
  · refine ⟨by norm_num, one_pos, one_pos, one_pos, transpose_one, hq1, ?_⟩
    intro v
    have : act ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 + (1:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) v
        = (2:ℝ) • v := by
      rw [inv_one, transpose_one, Matrix.one_mul, one_smul, act_add, act_one, two_smul]
    rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp; nlinarith [sq_nonneg ‖v‖]
  · intro v
    have : Gmat {()} (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 1 = (1 / 2 : ℝ) • 1 := by
      unfold Gmat; rw [Finset.sum_singleton, hR, inv_one, Matrix.one_mul]
      rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 by
        rw [sub_eq_iff_eq_add, ← add_smul]; norm_num]
    rw [this, act_smul, act_one, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp
end GscFpca
