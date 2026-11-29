/-
GSC-FPCA, Appendix C, Lemma "Oracle expansion": the norm bounds behind (eq:bias) and
(eq:var), per treated unit, at the truth η⁰.

  ‖(M⁰)⁻¹‖ ≤ κ̄/m,  ‖W‖² ≤ κ̄/m,  ‖R‖ ≤ κ̄σ₀²/(d_min m),  ‖c_i‖ ≤ n_i f̄,
  |c_iᵀ R_i ν_i| ≤ (f̄ κ̄ σ₀²/d_min) ν̄ · n_i/m_i,
  c_iᵀ(σ₀² W_iW_iᵀ + R_iΣ_iR_iᵀ)c_i ≤ f̄²(σ₀²κ̄ + Σ̄ κ̄²σ₀⁴/d_min²) · n_i²/m_i   (m_i ≥ 1).
Summing these (GscFpca.Rate) gives |B_N| ≤ C ν̄ h_N and Var(T_2N − T_3N | design) ≤ C w_N.
-/
import GscFpca.Norms

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P] [Nonempty P]

/-- Assumptions at the truth for one unit: rows of F⁰ bounded by f̄, λ_min(D⁰) ≥ d_min,
λ_min(M⁰) ≥ m/κ̄ (Assumption "Informative pre-period"). -/
structure TruthSetting (F0 : Matrix P κ ℝ) (D0 : Matrix κ κ ℝ) (σ02 fbar dmin kap : ℝ) : Prop where
  fbar_nn : 0 ≤ fbar
  dmin_pos : 0 < dmin
  σ02_pos : 0 < σ02
  kap_pos : 0 < kap
  D0s : D0ᵀ = D0
  D0q : ∀ v : EuclideanSpace ℝ κ, dmin * ‖v‖ ^ 2 ≤ ⟪v, act D0 v⟫
  M0q : ∀ v : EuclideanSpace ℝ κ,
    (Fintype.card P / kap) * ‖v‖ ^ 2 ≤ ⟪v, act (F0ᵀ * F0 + σ02 • D0⁻¹) v⟫

namespace TruthSetting

variable {F0 : Matrix P κ ℝ} {D0 : Matrix κ κ ℝ} {σ02 fbar dmin kap : ℝ}
variable (h : TruthSetting F0 D0 σ02 fbar dmin kap)
include h

lemma mR_ge_one : (1 : ℝ) ≤ Fintype.card P := by exact_mod_cast Fintype.card_pos

lemma D0_unit : IsUnit D0.det := isUnit_det_of_quad h.dmin_pos h.D0q
lemma M0_unit : IsUnit (F0ᵀ * F0 + σ02 • D0⁻¹).det := by
  have := h.kap_pos; have := h.mR_ge_one
  exact isUnit_det_of_quad (by positivity) h.M0q

lemma norm_D0inv : ‖D0⁻¹‖ ≤ 1 / dmin := norm_inv_le_of_quad h.dmin_pos h.D0q

lemma norm_M0inv : ‖(F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹‖ ≤ kap / Fintype.card P := by
  have := h.kap_pos; have := h.mR_ge_one
  have := norm_inv_le_of_quad (by positivity) h.M0q
  rwa [one_div_div] at this

lemma Lam0_psd : ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, act (σ02 • D0⁻¹) v⟫ := by
  intro v
  set w := act D0⁻¹ v
  have hw : act D0 w = v := act_inv_cancel h.D0_unit v
  have e : ⟪v, w⟫ = ⟪w, act D0 w⟫ := by rw [hw]; exact real_inner_comm _ _
  have : act (σ02 • D0⁻¹) v = σ02 • w := by simp [w, act_def, smul_mulVec]
  rw [this, real_inner_smul_right, e]
  have := h.D0q w
  have := h.dmin_pos
  have := h.σ02_pos
  apply mul_nonneg this.le
  nlinarith [sq_nonneg ‖w‖]

lemma M0_symm : (F0ᵀ * F0 + σ02 • D0⁻¹)ᵀ = F0ᵀ * F0 + σ02 • D0⁻¹ := by
  rw [transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_nonsing_inv,
    h.D0s]

/-- ‖W‖² ≤ κ̄/m, W = (M⁰)⁻¹F⁰ᵀ. -/
lemma norm_W_sq : ‖(F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ‖ ^ 2 ≤ kap / Fintype.card P :=
  le_trans (norm_W_sq_le F0 (σ02 • D0⁻¹) h.Lam0_psd h.M0_unit h.M0_symm) h.norm_M0inv

/-- ‖R‖ ≤ κ̄σ₀²/(d_min m), R = (M⁰)⁻¹ σ₀²(D⁰)⁻¹. -/
lemma norm_R : ‖(F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹)‖ ≤
    kap * σ02 / (dmin * Fintype.card P) := by
  have := h.kap_pos; have := h.mR_ge_one; have := h.dmin_pos; have := h.σ02_pos
  calc ‖(F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹)‖
      ≤ ‖(F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹‖ * ‖σ02 • D0⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ (kap / Fintype.card P) * (σ02 * (1 / dmin)) := by
        gcongr
        · exact h.norm_M0inv
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos this]
          gcongr; exact h.norm_D0inv
    _ = kap * σ02 / (dmin * Fintype.card P) := by field_simp

/-- Per-unit bias bound: |c_iᵀ R_i ν_i| ≤ (f̄κ̄σ₀²/d_min) ν̄ n_i/m_i, given ‖c_i‖ ≤ n_i f̄. -/
theorem bias_unit (c ν : EuclideanSpace ℝ κ) (ni νbar : ℝ) (hc : ‖c‖ ≤ ni * fbar)
    (hν : ‖ν‖ ≤ νbar) :
    |⟪c, act ((F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹)) ν⟫| ≤
      fbar * kap * σ02 / dmin * νbar * (ni / Fintype.card P) := by
  have := h.kap_pos; have := h.mR_ge_one; have := h.dmin_pos; have := h.σ02_pos
  have hni : 0 ≤ ni * fbar := le_trans (norm_nonneg _) hc
  calc |⟪c, act ((F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹)) ν⟫|
      ≤ ‖c‖ * ‖act ((F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹)) ν‖ := abs_real_inner_le_norm _ _
    _ ≤ (ni * fbar) * ((kap * σ02 / (dmin * Fintype.card P)) * νbar) := by
        gcongr
        exact le_trans (norm_act_le _ _)
          (mul_le_mul h.norm_R hν (norm_nonneg _) (by positivity))
    _ = fbar * kap * σ02 / dmin * νbar * (ni / Fintype.card P) := by field_simp

/-- Per-unit variance bound (eq:var):
c_iᵀ(σ₀² W Wᵀ + R Σ Rᵀ)c_i ≤ f̄²(σ₀²κ̄ + Σ̄κ̄²σ₀⁴/d_min²) · n_i²/m_i, for any Σ with ‖Σ‖ ≤ Σ̄. -/
theorem var_unit (c : EuclideanSpace ℝ κ) (Sig : Matrix κ κ ℝ) (ni Sbar : ℝ)
    (hc : ‖c‖ ≤ ni * fbar) (hSig : ‖Sig‖ ≤ Sbar) :
    let W := (F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ
    let R := (F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹)
    ⟪c, act (σ02 • (W * Wᵀ) + R * Sig * Rᵀ) c⟫ ≤
      fbar ^ 2 * (σ02 * kap + Sbar * kap ^ 2 * σ02 ^ 2 / dmin ^ 2) *
        (ni ^ 2 / Fintype.card P) := by
  intro W R
  have hk := h.kap_pos; have hm := h.mR_ge_one; have hd := h.dmin_pos; have hσ := h.σ02_pos
  have hS0 : 0 ≤ Sbar := le_trans (norm_nonneg _) hSig
  set mR : ℝ := ((Fintype.card P : ℕ) : ℝ) with hmR
  have hW : ‖W * Wᵀ‖ ≤ kap / mR := by
    calc ‖W * Wᵀ‖ ≤ ‖W‖ * ‖Wᵀ‖ := l2_opNorm_mul _ _
      _ = ‖W‖ ^ 2 := by rw [norm_transpose]; ring
      _ ≤ kap / mR := h.norm_W_sq
  have hR := h.norm_R
  have hRSR : ‖R * Sig * Rᵀ‖ ≤ (kap * σ02 / (dmin * mR)) ^ 2 * Sbar := by
    calc ‖R * Sig * Rᵀ‖ ≤ ‖R * Sig‖ * ‖Rᵀ‖ := l2_opNorm_mul _ _
      _ ≤ (‖R‖ * ‖Sig‖) * ‖R‖ := by rw [norm_transpose]; gcongr; exact l2_opNorm_mul _ _
      _ ≤ ((kap * σ02 / (dmin * mR)) * Sbar) * (kap * σ02 / (dmin * mR)) := by gcongr
      _ = (kap * σ02 / (dmin * mR)) ^ 2 * Sbar := by ring
  have hA : ‖σ02 • (W * Wᵀ) + R * Sig * Rᵀ‖ ≤
      σ02 * (kap / mR) + (kap * σ02 / (dmin * mR)) ^ 2 * Sbar := by
    calc ‖σ02 • (W * Wᵀ) + R * Sig * Rᵀ‖ ≤ ‖σ02 • (W * Wᵀ)‖ + ‖R * Sig * Rᵀ‖ := norm_add_le _ _
      _ ≤ σ02 * (kap / mR) + (kap * σ02 / (dmin * mR)) ^ 2 * Sbar := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]; gcongr
  -- (κ̄σ₀²/(d m))² Σ̄ ≤ Σ̄κ̄²σ₀⁴/d² · 1/m since m ≥ 1
  have hm2 : (kap * σ02 / (dmin * mR)) ^ 2 * Sbar ≤ Sbar * kap ^ 2 * σ02 ^ 2 / dmin ^ 2 / mR := by
    have hmpos : 0 < mR := by linarith
    have e1 : (kap * σ02 / (dmin * mR)) ^ 2 * Sbar =
        (Sbar * kap ^ 2 * σ02 ^ 2 / dmin ^ 2) / mR ^ 2 := by
      field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left (by positivity) hmpos (by nlinarith)
  have hc2 : ‖c‖ ^ 2 ≤ (ni * fbar) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have hq := abs_quad_le (σ02 • (W * Wᵀ) + R * Sig * Rᵀ) c
  calc ⟪c, act (σ02 • (W * Wᵀ) + R * Sig * Rᵀ) c⟫
      ≤ ‖σ02 • (W * Wᵀ) + R * Sig * Rᵀ‖ * ‖c‖ ^ 2 := le_trans (le_abs_self _) hq
    _ ≤ (σ02 * (kap / mR) + Sbar * kap ^ 2 * σ02 ^ 2 / dmin ^ 2 / mR) * (ni * fbar) ^ 2 := by
        have hmpos : 0 < mR := by linarith
        exact mul_le_mul (by linarith) hc2 (sq_nonneg _) (by positivity)
    _ = fbar ^ 2 * (σ02 * kap + Sbar * kap ^ 2 * σ02 ^ 2 / dmin ^ 2) * (ni ^ 2 / mR) := by
        field_simp

end TruthSetting

/-- ‖c_i‖ ≤ n_i f̄ for c_i = Σ_{j∈O_i} f⁰(t_ij) when every ‖f⁰(t)‖ ≤ f̄. -/
lemma norm_c_le {J : Type*} (O : Finset J) (φ : J → EuclideanSpace ℝ κ) {fb : ℝ}
    (hφ : ∀ j ∈ O, ‖φ j‖ ≤ fb) : ‖∑ j ∈ O, φ j‖ ≤ O.card * fb := by
  calc ‖∑ j ∈ O, φ j‖ ≤ ∑ j ∈ O, ‖φ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ O, fb := Finset.sum_le_sum hφ
    _ = O.card * fb := by simp

end GscFpca
