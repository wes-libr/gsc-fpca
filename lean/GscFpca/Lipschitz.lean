/-
GSC-FPCA, Appendix C, Lemma "Stability in the components" (lem:lipschitz).

For one treated unit i with m = m_i pre-treatment observations (index type `P`), and one
observation time t, the lemma says: if d(η, η⁰) < r ≤ r₀, then
  |ŷ_i^η(t) − ŷ_i^{η⁰}(t)| ≤ C_L r ζ_i,   ζ_i = 1 + ‖α_i‖ + ‖ε_i^pre‖ m_i^{-1/2},
and v_c(η) ≤ C w_N, with the explicit constants of the paper:
  C_Λ = 2/d_min + 2σ₀²/d_min²,  C_M = 2 f̄ + 1 + C_Λ,
  C_1 = 2κ̄ + 2κ̄^{3/2} C_M,  C_2 = max{(2κ̄)^{1/2}, C_1 f̄, C_1},
  C_3 = κ̄^{1/2} max(f̄, 1) + C_2,  C_L = 1 + C_3 + f̄ C_2,
  r₀ ≤ min(1, d_min/2, (2κ̄ C_M)⁻¹).

Following the paper's proof, we use the representative (f, D) already aligned with
(f⁰, D⁰) (sup_t ‖f(t) − f⁰(t)‖ < r and ‖D − D⁰‖ < r); by Lemma Invariance
(`predictor_invariant` in `GscFpca.Algebra`) the predictor is the same for every
representative, so this is no loss.

Hypotheses as used in the paper's proof:
* rows of F⁰ (i.e. f⁰(t_ij)ᵀ) have norm ≤ f̄, rows of F − F⁰ have norm ≤ r  (sup_t bounds);
* |e_j| ≤ r where e = g^pre − g^{0,pre};  |(g − g⁰)(t)| ≤ r;
* ‖f(t) − f⁰(t)‖ ≤ r and ‖f⁰(t)‖ ≤ f̄;  ‖D − D⁰‖ ≤ r;  |σ² − σ₀²| ≤ r, σ² > 0;
* λ_min(D⁰) ≥ d_min  (Assumption "Regularity of the truth");
* λ_min(M_i⁰) ≥ m_i/κ̄  (Assumption "Informative pre-period");
* u⁰ = u(g⁰) = F⁰ α + ε^pre  (the model), u(g) = u⁰ − e.
-/
import GscFpca.Norms

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

section Constants
variable (fbar dmin σ02 kap : ℝ)
noncomputable def CLam : ℝ := 2 / dmin + 2 * σ02 / dmin ^ 2
noncomputable def CM : ℝ := 2 * fbar + 1 + CLam dmin σ02
noncomputable def C1 : ℝ := 2 * kap + 2 * kap * Real.sqrt kap * CM fbar dmin σ02
noncomputable def C2 : ℝ := max (Real.sqrt (2 * kap)) (max (C1 fbar dmin σ02 kap * fbar)
  (C1 fbar dmin σ02 kap))
noncomputable def C3 : ℝ := Real.sqrt kap * max fbar 1 + C2 fbar dmin σ02 kap
noncomputable def CL : ℝ := 1 + C3 fbar dmin σ02 kap + fbar * C2 fbar dmin σ02 kap
end Constants

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P] [Nonempty P]

/-- The data and hypotheses of the stability lemma for one unit. -/
structure StabSetting (F F0 : Matrix P κ ℝ) (D D0 : Matrix κ κ ℝ) (σ2 σ02 fbar dmin kap r : ℝ)
    : Prop where
  fbar_nn : 0 ≤ fbar
  dmin_pos : 0 < dmin
  σ02_pos : 0 < σ02
  σ2_pos : 0 < σ2
  kap_pos : 0 < kap
  r_pos : 0 < r
  r_le_one : r ≤ 1
  r_le_dmin : r ≤ dmin / 2
  r_le_M : r ≤ 1 / (2 * kap * CM fbar dmin σ02)
  rows0 : ∀ j, ‖(toLp 2 (F0 j) : EuclideanSpace ℝ κ)‖ ≤ fbar
  rowsd : ∀ j, ‖(toLp 2 ((F - F0) j) : EuclideanSpace ℝ κ)‖ ≤ r
  Dd : ‖D - D0‖ ≤ r
  σd : |σ2 - σ02| ≤ r
  Ds : Dᵀ = D
  D0s : D0ᵀ = D0
  D0q : ∀ v : EuclideanSpace ℝ κ, dmin * ‖v‖ ^ 2 ≤ ⟪v, act D0 v⟫
  M0q : ∀ v : EuclideanSpace ℝ κ,
    (Fintype.card P / kap) * ‖v‖ ^ 2 ≤ ⟪v, act (F0ᵀ * F0 + σ02 • D0⁻¹) v⟫

namespace StabSetting

variable {F F0 : Matrix P κ ℝ} {D D0 : Matrix κ κ ℝ} {σ2 σ02 fbar dmin kap r : ℝ}
variable (h : StabSetting F F0 D D0 σ2 σ02 fbar dmin kap r)
include h

lemma CLam_nn : 0 ≤ CLam dmin σ02 := by
  have := h.dmin_pos; have := h.σ02_pos; unfold CLam; positivity

lemma CM_pos : 0 < CM fbar dmin σ02 := by
  have := h.CLam_nn; have := h.fbar_nn; unfold CM; linarith

lemma mR_ge_one : (1 : ℝ) ≤ Fintype.card P := by
  exact_mod_cast Fintype.card_pos

lemma s_ge_one : 1 ≤ Real.sqrt (Fintype.card P) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h.mR_ge_one

lemma s_sq : Real.sqrt (Fintype.card P) ^ 2 = Fintype.card P :=
  Real.sq_sqrt (by positivity)

/-- D is positive definite with λ_min(D) ≥ d_min/2. -/
lemma Dq : ∀ v : EuclideanSpace ℝ κ, (dmin / 2) * ‖v‖ ^ 2 ≤ ⟪v, act D v⟫ := by
  intro v
  have := quad_perturb h.D0q h.Dd v
  have h2 : dmin / 2 ≤ dmin - r := by linarith [h.r_le_dmin]
  nlinarith [sq_nonneg ‖v‖]

lemma D_unit : IsUnit D.det := isUnit_det_of_quad (by linarith [h.dmin_pos]) h.Dq
lemma D0_unit : IsUnit D0.det := isUnit_det_of_quad h.dmin_pos h.D0q

lemma norm_Dinv : ‖D⁻¹‖ ≤ 2 / dmin := by
  have := norm_inv_le_of_quad (by linarith [h.dmin_pos]) h.Dq
  rwa [one_div_div] at this

lemma norm_D0inv : ‖D0⁻¹‖ ≤ 1 / dmin := norm_inv_le_of_quad h.dmin_pos h.D0q

/-- For symmetric positive definite D, D⁻¹ ⪰ 0. -/
lemma inv_psd {A : Matrix κ κ ℝ} {c : ℝ} (hc : 0 < c) (hAs : Aᵀ = A)
    (hq : ∀ v : EuclideanSpace ℝ κ, c * ‖v‖ ^ 2 ≤ ⟪v, act A v⟫) :
    ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, act A⁻¹ v⟫ := by
  intro v
  have hA := isUnit_det_of_quad hc hq
  set w := act A⁻¹ v
  have hw : act A w = v := act_inv_cancel hA v
  have : ⟪v, w⟫ = ⟪w, act A w⟫ := by
    rw [hw]; exact real_inner_comm _ _
  rw [this]
  have := hq w
  nlinarith [sq_nonneg ‖w‖]

lemma Lam_psd : ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, act (σ2 • D⁻¹) v⟫ := by
  intro v
  have h1 := h.inv_psd (by linarith [h.dmin_pos] : (0:ℝ) < dmin / 2) h.Ds h.Dq v
  have : act (σ2 • D⁻¹) v = σ2 • act D⁻¹ v := by
    simp [act_def, smul_mulVec]
  rw [this, real_inner_smul_right]
  exact mul_nonneg h.σ2_pos.le h1

/-- ‖Λ − Λ⁰‖ ≤ C_Λ r, with Λ = σ²D⁻¹, Λ⁰ = σ₀²(D⁰)⁻¹. -/
lemma norm_Lam_diff : ‖σ2 • D⁻¹ - σ02 • D0⁻¹‖ ≤ CLam dmin σ02 * r := by
  have hdm := h.dmin_pos
  have e : σ2 • D⁻¹ - σ02 • D0⁻¹ = (σ2 - σ02) • D⁻¹ + σ02 • (D⁻¹ * (D0 - D) * D0⁻¹) := by
    have h1 : D⁻¹ * (D0 - D) * D0⁻¹ = D⁻¹ - D0⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ h.D0_unit,
        Matrix.mul_one, nonsing_inv_mul _ h.D_unit, Matrix.one_mul]
    rw [h1, sub_smul, smul_sub]; abel
  rw [e]
  have b1 : ‖(σ2 - σ02) • D⁻¹‖ ≤ r * (2 / dmin) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h.σd h.norm_Dinv (norm_nonneg _) h.r_pos.le
  have b2 : ‖σ02 • (D⁻¹ * (D0 - D) * D0⁻¹)‖ ≤ σ02 * ((2 / dmin) * r * (1 / dmin)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.σ02_pos]
    apply mul_le_mul_of_nonneg_left _ h.σ02_pos.le
    have hDD' : ‖D0 - D‖ ≤ r := by rw [norm_sub_rev]; exact h.Dd
    calc ‖D⁻¹ * (D0 - D) * D0⁻¹‖ ≤ ‖D⁻¹ * (D0 - D)‖ * ‖D0⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ (‖D⁻¹‖ * ‖D0 - D‖) * ‖D0⁻¹‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((2 / dmin) * r) * (1 / dmin) := by
          have := h.r_pos
          exact mul_le_mul (mul_le_mul h.norm_Dinv hDD' (norm_nonneg _) (by positivity))
            h.norm_D0inv (norm_nonneg _) (by positivity)
  calc ‖(σ2 - σ02) • D⁻¹ + σ02 • (D⁻¹ * (D0 - D) * D0⁻¹)‖
      ≤ ‖(σ2 - σ02) • D⁻¹‖ + ‖σ02 • (D⁻¹ * (D0 - D) * D0⁻¹)‖ := norm_add_le _ _
    _ ≤ r * (2 / dmin) + σ02 * ((2 / dmin) * r * (1 / dmin)) := add_le_add b1 b2
    _ = CLam dmin σ02 * r := by unfold CLam; field_simp

lemma norm_F0 : ‖F0‖ ≤ Real.sqrt (Fintype.card P) * fbar := norm_le_of_rows F0 h.fbar_nn h.rows0
lemma norm_Fd : ‖F - F0‖ ≤ Real.sqrt (Fintype.card P) * r :=
  norm_le_of_rows (F - F0) h.r_pos.le h.rowsd
lemma norm_F : ‖F‖ ≤ Real.sqrt (Fintype.card P) * (fbar + 1) := by
  have := norm_add_le (F - F0) F0
  rw [sub_add_cancel] at this
  have := h.norm_F0; have := h.norm_Fd; have := h.r_le_one
  have hs := h.s_ge_one
  nlinarith

/-- ‖M − M⁰‖ ≤ C_M m r. -/
lemma norm_M_diff :
    ‖(Fᵀ * F + σ2 • D⁻¹) - (F0ᵀ * F0 + σ02 • D0⁻¹)‖ ≤ CM fbar dmin σ02 * Fintype.card P * r := by
  set s := Real.sqrt (Fintype.card P)
  have e : (Fᵀ * F + σ2 • D⁻¹) - (F0ᵀ * F0 + σ02 • D0⁻¹) =
      (F - F0)ᵀ * F + F0ᵀ * (F - F0) + (σ2 • D⁻¹ - σ02 • D0⁻¹) := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  have b1 : ‖(F - F0)ᵀ * F‖ ≤ (s * r) * (s * (fbar + 1)) := by
    calc ‖(F - F0)ᵀ * F‖ ≤ ‖(F - F0)ᵀ‖ * ‖F‖ := l2_opNorm_mul _ _
      _ ≤ (s * r) * (s * (fbar + 1)) := by
          rw [norm_transpose]
          exact mul_le_mul h.norm_Fd h.norm_F (norm_nonneg _) (by have := h.r_pos; positivity)
  have b2 : ‖F0ᵀ * (F - F0)‖ ≤ (s * fbar) * (s * r) := by
    calc ‖F0ᵀ * (F - F0)‖ ≤ ‖F0ᵀ‖ * ‖F - F0‖ := l2_opNorm_mul _ _
      _ ≤ (s * fbar) * (s * r) := by
          rw [norm_transpose]
          exact mul_le_mul h.norm_F0 h.norm_Fd (norm_nonneg _)
            (by have := h.fbar_nn; positivity)
  have b3 := h.norm_Lam_diff
  have hs2 : s ^ 2 = Fintype.card P := h.s_sq
  have hm1 := h.mR_ge_one
  have hCL := h.CLam_nn
  have hr := h.r_pos
  calc ‖(F - F0)ᵀ * F + F0ᵀ * (F - F0) + (σ2 • D⁻¹ - σ02 • D0⁻¹)‖
      ≤ ‖(F - F0)ᵀ * F‖ + ‖F0ᵀ * (F - F0)‖ + ‖σ2 • D⁻¹ - σ02 • D0⁻¹‖ :=
        norm_add₃_le
    _ ≤ (s * r) * (s * (fbar + 1)) + (s * fbar) * (s * r) + CLam dmin σ02 * r := by
        linarith
    _ = (2 * fbar + 1) * Fintype.card P * r + CLam dmin σ02 * r := by
        rw [← hs2]; ring
    _ ≤ (2 * fbar + 1) * Fintype.card P * r + CLam dmin σ02 * Fintype.card P * r := by
        gcongr; nlinarith
    _ = CM fbar dmin σ02 * Fintype.card P * r := by unfold CM; ring

/-- λ_min(M) ≥ m/(2κ̄) (Weyl's inequality and r ≤ (2κ̄C_M)⁻¹). -/
lemma Mq : ∀ v : EuclideanSpace ℝ κ,
    (Fintype.card P / (2 * kap)) * ‖v‖ ^ 2 ≤ ⟪v, act (Fᵀ * F + σ2 • D⁻¹) v⟫ := by
  intro v
  have := quad_perturb h.M0q h.norm_M_diff v
  have hk := h.kap_pos
  have hCM := h.CM_pos
  have hm := h.mR_ge_one
  have hrM : CM fbar dmin σ02 * r ≤ 1 / (2 * kap) := by
    have := h.r_le_M
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc : Fintype.card P / (2 * kap) ≤
      Fintype.card P / kap - CM fbar dmin σ02 * Fintype.card P * r := by
    have e : Fintype.card P / kap - Fintype.card P / (2 * kap) =
        Fintype.card P * (1 / (2 * kap)) := by field_simp; ring
    nlinarith
  nlinarith [sq_nonneg ‖v‖]

lemma M_unit : IsUnit (Fᵀ * F + σ2 • D⁻¹).det := by
  have := h.kap_pos; have := h.mR_ge_one
  exact isUnit_det_of_quad (by positivity) h.Mq

lemma M_symm : (Fᵀ * F + σ2 • D⁻¹)ᵀ = Fᵀ * F + σ2 • D⁻¹ := by
  rw [transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_nonsing_inv,
    h.Ds]

lemma M0_symm : (F0ᵀ * F0 + σ02 • D0⁻¹)ᵀ = F0ᵀ * F0 + σ02 • D0⁻¹ := by
  rw [transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_nonsing_inv,
    h.D0s]

lemma norm_Minv : ‖(Fᵀ * F + σ2 • D⁻¹)⁻¹‖ ≤ 2 * kap / Fintype.card P := by
  have := h.kap_pos; have := h.mR_ge_one
  have := norm_inv_le_of_quad (by positivity) h.Mq
  rwa [one_div_div] at this

lemma norm_M0inv : ‖(F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹‖ ≤ kap / Fintype.card P := by
  have := h.kap_pos; have := h.mR_ge_one
  have := norm_inv_le_of_quad (by positivity) h.M0q
  rwa [one_div_div] at this

lemma Lam0_psd : ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, act (σ02 • D0⁻¹) v⟫ := by
  intro v
  have h1 := h.inv_psd h.dmin_pos h.D0s h.D0q v
  have : act (σ02 • D0⁻¹) v = σ02 • act D0⁻¹ v := by simp [act_def, smul_mulVec]
  rw [this, real_inner_smul_right]
  exact mul_nonneg h.σ02_pos.le h1

lemma M0_unit : IsUnit (F0ᵀ * F0 + σ02 • D0⁻¹).det := by
  have := h.kap_pos; have := h.mR_ge_one
  exact isUnit_det_of_quad (by positivity) h.M0q

/-- ‖M⁻¹Fᵀ‖ ≤ (2κ̄/m)^{1/2}. -/
lemma norm_W : ‖(Fᵀ * F + σ2 • D⁻¹)⁻¹ * Fᵀ‖ ≤ Real.sqrt (2 * kap) / Real.sqrt (Fintype.card P) := by
  have h1 := norm_W_sq_le F (σ2 • D⁻¹) h.Lam_psd h.M_unit h.M_symm
  have h2 := le_trans h1 h.norm_Minv
  rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ Fintype.card P)]
  exact Real.le_sqrt_of_sq_le h2

/-- ‖(M⁰)⁻¹F⁰ᵀ‖ ≤ (κ̄/m)^{1/2}. -/
lemma norm_W0 : ‖(F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ‖ ≤ Real.sqrt kap / Real.sqrt (Fintype.card P) := by
  have h1 := norm_W_sq_le F0 (σ02 • D0⁻¹) h.Lam0_psd h.M0_unit h.M0_symm
  have h2 := le_trans h1 h.norm_M0inv
  rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ Fintype.card P)]
  exact Real.le_sqrt_of_sq_le h2

/-- The bracket M⁻¹Fᵀ − (M⁰)⁻¹F⁰ᵀ has norm at most C₁ r m^{-1/2}. -/
lemma norm_bracket :
    ‖(Fᵀ * F + σ2 • D⁻¹)⁻¹ * Fᵀ - (F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ‖ ≤
      C1 fbar dmin σ02 kap * r / Real.sqrt (Fintype.card P) := by
  set M := Fᵀ * F + σ2 • D⁻¹
  set M0 := F0ᵀ * F0 + σ02 • D0⁻¹
  set s := Real.sqrt (Fintype.card P)
  have hs1 := h.s_ge_one
  have hs2 : s ^ 2 = Fintype.card P := h.s_sq
  have e : M⁻¹ * Fᵀ - M0⁻¹ * F0ᵀ = M⁻¹ * (F - F0)ᵀ + M⁻¹ * (M0 - M) * (M0⁻¹ * F0ᵀ) := by
    have h1 : M⁻¹ * (F - F0)ᵀ = M⁻¹ * Fᵀ - M⁻¹ * F0ᵀ := by rw [transpose_sub, Matrix.mul_sub]
    have h2 : M⁻¹ * (M0 - M) * (M0⁻¹ * F0ᵀ) = M⁻¹ * F0ᵀ - M0⁻¹ * F0ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M0, mul_nonsing_inv _ h.M0_unit, Matrix.one_mul,
        ← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ h.M_unit, Matrix.one_mul]
    rw [h1, h2]; abel
  rw [e]
  have hk := h.kap_pos
  have hr := h.r_pos
  have hCM := h.CM_pos
  have b1 : ‖M⁻¹ * (F - F0)ᵀ‖ ≤ (2 * kap / Fintype.card P) * (s * r) := by
    calc ‖M⁻¹ * (F - F0)ᵀ‖ ≤ ‖M⁻¹‖ * ‖(F - F0)ᵀ‖ := l2_opNorm_mul _ _
      _ ≤ (2 * kap / Fintype.card P) * (s * r) := by
          rw [norm_transpose]
          exact mul_le_mul h.norm_Minv h.norm_Fd (norm_nonneg _) (by positivity)
  have b2 : ‖M⁻¹ * (M0 - M) * (M0⁻¹ * F0ᵀ)‖ ≤
      (2 * kap / Fintype.card P) * (CM fbar dmin σ02 * Fintype.card P * r) *
        (Real.sqrt kap / s) := by
    calc ‖M⁻¹ * (M0 - M) * (M0⁻¹ * F0ᵀ)‖ ≤ ‖M⁻¹ * (M0 - M)‖ * ‖M0⁻¹ * F0ᵀ‖ :=
          l2_opNorm_mul _ _
      _ ≤ (‖M⁻¹‖ * ‖M0 - M‖) * ‖M0⁻¹ * F0ᵀ‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ _ := by
          gcongr
          · exact h.norm_Minv
          · rw [← norm_neg, neg_sub]; exact h.norm_M_diff
          · exact h.norm_W0
  calc ‖M⁻¹ * (F - F0)ᵀ + M⁻¹ * (M0 - M) * (M0⁻¹ * F0ᵀ)‖
      ≤ ‖M⁻¹ * (F - F0)ᵀ‖ + ‖M⁻¹ * (M0 - M) * (M0⁻¹ * F0ᵀ)‖ := norm_add_le _ _
    _ ≤ (2 * kap / Fintype.card P) * (s * r) +
        (2 * kap / Fintype.card P) * (CM fbar dmin σ02 * Fintype.card P * r) *
          (Real.sqrt kap / s) := add_le_add b1 b2
    _ = C1 fbar dmin σ02 kap * r / s := by
        unfold C1; rw [← hs2]; field_simp

end StabSetting

open StabSetting

/-- **Lemma (Stability in the components).**  With a = a(η) = M⁻¹Fᵀ(u⁰ − e) and
a⁰ = a(η⁰) = (M⁰)⁻¹F⁰ᵀu⁰, u⁰ = F⁰α + ε^pre,
  |(g − g⁰)(t) + f(t)ᵀa − f⁰(t)ᵀa⁰| ≤ C_L r ζ,  ζ = 1 + ‖α‖ + ‖ε^pre‖ m^{-1/2}. -/
theorem stability {F F0 : Matrix P κ ℝ} {D D0 : Matrix κ κ ℝ} {σ2 σ02 fbar dmin kap r : ℝ}
    (h : StabSetting F F0 D D0 σ2 σ02 fbar dmin kap r)
    (α : EuclideanSpace ℝ κ) (ε e : EuclideanSpace ℝ P) (φ φ0 : EuclideanSpace ℝ κ) (gd : ℝ)
    (he : ∀ j, |e j| ≤ r) (hφ : ‖φ - φ0‖ ≤ r) (hφ0 : ‖φ0‖ ≤ fbar) (hgd : |gd| ≤ r) :
    let u0 := act F0 α + ε
    let a := act ((Fᵀ * F + σ2 • D⁻¹)⁻¹ * Fᵀ) (u0 - e)
    let a0 := act ((F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ) u0
    |gd + ⟪φ, a⟫ - ⟪φ0, a0⟫| ≤
      CL fbar dmin σ02 kap * r * (1 + ‖α‖ + ‖ε‖ / Real.sqrt (Fintype.card P)) := by
  intro u0 a a0
  set s := Real.sqrt (Fintype.card P) with hsdef
  set W := (Fᵀ * F + σ2 • D⁻¹)⁻¹ * Fᵀ
  set W0 := (F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ
  set ζ := 1 + ‖α‖ + ‖ε‖ / s with hζ
  have hs1 : 1 ≤ s := h.s_ge_one
  have hs0 : 0 < s := by linarith
  have hk := h.kap_pos
  have hr := h.r_pos
  have hr1 := h.r_le_one
  have hfb := h.fbar_nn
  have hα := norm_nonneg α
  have hε := norm_nonneg ε
  have hεs : 0 ≤ ‖ε‖ / s := div_nonneg hε hs0.le
  have hζ1 : 1 ≤ ζ := by rw [hζ]; linarith
  -- basic norms
  have hu0 : ‖u0‖ ≤ s * fbar * ‖α‖ + ‖ε‖ := by
    calc ‖u0‖ ≤ ‖act F0 α‖ + ‖ε‖ := norm_add_le _ _
      _ ≤ ‖F0‖ * ‖α‖ + ‖ε‖ := by gcongr; exact norm_act_le _ _
      _ ≤ s * fbar * ‖α‖ + ‖ε‖ := by gcongr; exact h.norm_F0
  have hen : ‖e‖ ≤ s * r := norm_le_of_coords e hr.le he
  have hW : ‖W‖ ≤ Real.sqrt (2 * kap) / s := h.norm_W
  have hW0 : ‖W0‖ ≤ Real.sqrt kap / s := h.norm_W0
  have hB : ‖W - W0‖ ≤ C1 fbar dmin σ02 kap * r / s := h.norm_bracket
  have hC1 : 0 ≤ C1 fbar dmin σ02 kap := by
    have := h.CM_pos; unfold C1; positivity
  -- a − a⁰ = −W e + (W − W⁰) u⁰
  have hdiff : a - a0 = act (W - W0) u0 - act W e := by
    simp only [a, a0, act_vsub, act_sub]; abel
  have hΔ : ‖a - a0‖ ≤ C2 fbar dmin σ02 kap * r * ζ := by
    rw [hdiff]
    have t1 : ‖act (W - W0) u0‖ ≤ (C1 fbar dmin σ02 kap * r / s) * (s * fbar * ‖α‖ + ‖ε‖) :=
      le_trans (norm_act_le _ _) (mul_le_mul hB hu0 (norm_nonneg _) (by positivity))
    have t2 : ‖act W e‖ ≤ (Real.sqrt (2 * kap) / s) * (s * r) :=
      le_trans (norm_act_le _ _) (mul_le_mul hW hen (norm_nonneg _) (by positivity))
    have e1 : (C1 fbar dmin σ02 kap * r / s) * (s * fbar * ‖α‖ + ‖ε‖) =
        r * (C1 fbar dmin σ02 kap * fbar * ‖α‖ + C1 fbar dmin σ02 kap * (‖ε‖ / s)) := by
      field_simp
    have e2 : (Real.sqrt (2 * kap) / s) * (s * r) = r * Real.sqrt (2 * kap) := by
      field_simp
    have m1 : Real.sqrt (2 * kap) ≤ C2 fbar dmin σ02 kap := le_max_left _ _
    have m2 : C1 fbar dmin σ02 kap * fbar ≤ C2 fbar dmin σ02 kap :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have m3 : C1 fbar dmin σ02 kap ≤ C2 fbar dmin σ02 kap :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    calc ‖act (W - W0) u0 - act W e‖ ≤ ‖act (W - W0) u0‖ + ‖act W e‖ := norm_sub_le _ _
      _ ≤ r * (C1 fbar dmin σ02 kap * fbar * ‖α‖ + C1 fbar dmin σ02 kap * (‖ε‖ / s)) +
          r * Real.sqrt (2 * kap) := by rw [← e1, ← e2]; exact add_le_add t1 t2
      _ ≤ r * (C2 fbar dmin σ02 kap * ‖α‖ + C2 fbar dmin σ02 kap * (‖ε‖ / s)) +
          r * C2 fbar dmin σ02 kap := by gcongr
      _ = C2 fbar dmin σ02 kap * r * ζ := by rw [hζ]; ring
  -- ‖a⁰‖ ≤ κ̄^{1/2} max(f̄,1) ζ
  have ha0 : ‖a0‖ ≤ Real.sqrt kap * max fbar 1 * ζ := by
    have t : ‖a0‖ ≤ (Real.sqrt kap / s) * (s * fbar * ‖α‖ + ‖ε‖) :=
      le_trans (norm_act_le _ _) (mul_le_mul hW0 hu0 (norm_nonneg _) (by positivity))
    have e3 : (Real.sqrt kap / s) * (s * fbar * ‖α‖ + ‖ε‖) =
        Real.sqrt kap * (fbar * ‖α‖ + ‖ε‖ / s) := by field_simp
    have hm1 : fbar ≤ max fbar 1 := le_max_left _ _
    have hm2 : (1:ℝ) ≤ max fbar 1 := le_max_right _ _
    have hsk := Real.sqrt_nonneg kap
    rw [e3] at t
    calc ‖a0‖ ≤ Real.sqrt kap * (fbar * ‖α‖ + ‖ε‖ / s) := t
      _ ≤ Real.sqrt kap * (max fbar 1 * ‖α‖ + max fbar 1 * (‖ε‖ / s) + max fbar 1) := by
          apply mul_le_mul_of_nonneg_left _ hsk
          have i1 := mul_le_mul_of_nonneg_right hm1 hα
          have i2 := mul_le_mul_of_nonneg_right hm2 hεs
          linarith
      _ = Real.sqrt kap * max fbar 1 * ζ := by rw [hζ]; ring
  -- ‖a‖ ≤ C₃ ζ
  have hC2 : 0 ≤ C2 fbar dmin σ02 kap := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have ha : ‖a‖ ≤ C3 fbar dmin σ02 kap * ζ := by
    have : ‖a‖ ≤ ‖a0‖ + ‖a - a0‖ := by
      have := norm_add_le a0 (a - a0); rwa [add_sub_cancel] at this
    have hζ0 : 0 ≤ ζ := by linarith
    calc ‖a‖ ≤ ‖a0‖ + ‖a - a0‖ := this
      _ ≤ Real.sqrt kap * max fbar 1 * ζ + C2 fbar dmin σ02 kap * r * ζ := add_le_add ha0 hΔ
      _ ≤ Real.sqrt kap * max fbar 1 * ζ + C2 fbar dmin σ02 kap * 1 * ζ := by gcongr
      _ = C3 fbar dmin σ02 kap * ζ := by unfold C3; ring
  -- final decomposition
  have hdec : gd + ⟪φ, a⟫ - ⟪φ0, a0⟫ = gd + ⟪φ - φ0, a⟫ + ⟪φ0, a - a0⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hdec]
  have i1 : |⟪φ - φ0, a⟫| ≤ r * (C3 fbar dmin σ02 kap * ζ) :=
    le_trans (abs_real_inner_le_norm _ _) (mul_le_mul hφ ha (norm_nonneg _) hr.le)
  have i2 : |⟪φ0, a - a0⟫| ≤ fbar * (C2 fbar dmin σ02 kap * r * ζ) :=
    le_trans (abs_real_inner_le_norm _ _) (mul_le_mul hφ0 hΔ (norm_nonneg _) hfb)
  calc |gd + ⟪φ - φ0, a⟫ + ⟪φ0, a - a0⟫| ≤ |gd| + |⟪φ - φ0, a⟫| + |⟪φ0, a - a0⟫| :=
        abs_add_three _ _ _
    _ ≤ r + r * (C3 fbar dmin σ02 kap * ζ) + fbar * (C2 fbar dmin σ02 kap * r * ζ) := by
        linarith
    _ ≤ r * ζ + r * (C3 fbar dmin σ02 kap * ζ) + fbar * (C2 fbar dmin σ02 kap * r * ζ) := by
        nlinarith
    _ = CL fbar dmin σ02 kap * r * ζ := by unfold CL; ring

/-- Variance part of the stability lemma, per unit:
‖Ω_i(η)‖ ≤ (σ₀² + 1)·2κ̄/m_i and, for c = c_i(f) with ‖c‖ ≤ n_i(f̄ + 1),
c ᵀ Ω_i(η) c ≤ (σ₀²+1)·2κ̄·(f̄+1)² · n_i²/m_i. Summing over units gives v_c(η) ≤ C w_N. -/
theorem stability_variance {F F0 : Matrix P κ ℝ} {D D0 : Matrix κ κ ℝ}
    {σ2 σ02 fbar dmin kap r : ℝ} (h : StabSetting F F0 D D0 σ2 σ02 fbar dmin kap r)
    (c : EuclideanSpace ℝ κ) (ni : ℝ) (hc : ‖c‖ ≤ ni * (fbar + 1)) :
    ⟪c, act (σ2 • (Fᵀ * F + σ2 • D⁻¹)⁻¹) c⟫ ≤
      (σ02 + 1) * 2 * kap * (fbar + 1) ^ 2 * (ni ^ 2 / Fintype.card P) := by
  have hk := h.kap_pos
  have hm := h.mR_ge_one
  have hσ : σ2 ≤ σ02 + 1 := by
    have := (abs_le.mp h.σd).2; linarith [h.r_le_one]
  have hΩ : ‖σ2 • (Fᵀ * F + σ2 • D⁻¹)⁻¹‖ ≤ (σ02 + 1) * (2 * kap / Fintype.card P) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.σ2_pos]
    exact mul_le_mul hσ h.norm_Minv (norm_nonneg _) (by linarith [h.σ02_pos])
  have hq := abs_quad_le (σ2 • (Fᵀ * F + σ2 • D⁻¹)⁻¹) c
  have hfb := h.fbar_nn
  have hc2 : ‖c‖ ^ 2 ≤ (ni * (fbar + 1)) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hc 2
  calc ⟪c, act (σ2 • (Fᵀ * F + σ2 • D⁻¹)⁻¹) c⟫
      ≤ ‖σ2 • (Fᵀ * F + σ2 • D⁻¹)⁻¹‖ * ‖c‖ ^ 2 := le_trans (le_abs_self _) hq
    _ ≤ ((σ02 + 1) * (2 * kap / Fintype.card P)) * (ni * (fbar + 1)) ^ 2 :=
        mul_le_mul hΩ hc2 (sq_nonneg _)
          (mul_nonneg (by linarith [h.σ02_pos]) (by positivity))
    _ = (σ02 + 1) * 2 * kap * (fbar + 1) ^ 2 * (ni ^ 2 / Fintype.card P) := by
        field_simp

end GscFpca
