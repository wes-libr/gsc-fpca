/-
GSC-FPCA, Appendix C, Lemma "Stability in the components (ν)" (lem:lipschitz-nu).

For every treated unit k and observation time t, with d(η,η⁰) < r ≤ r₁,
  |ŷ_k^{ν,η}(t) − ŷ_k^{ν,η⁰}(t)| ≤ C r (ζ_k + ζ̄_T/m_k),   ζ̄_T = N_tr⁻¹ Σ_{i∈T} ζ_i,
and v_c^ν(η) ≤ C w_N. As in the paper's proof, we use the aligned representative (by Lemma
Invariance (ν), `predictor_nu_invariant`, the predictor does not depend on it), and every unit
satisfies the hypotheses of the prior-mean-zero stability lemma (`StabSetting`) with the same r.
Constants are explicit (see the `def`s below); r₁ adds r ≤ γ/(2 C_G).
-/
import GscFpca.Lipschitz
import GscFpca.NuAlgebra
import GscFpca.NuBounds

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

section Constants
variable (fbar dmin σ02 kap γ : ℝ)
/-- ‖R − R⁰‖ ≤ C_R r/m. -/
noncomputable def CR : ℝ := 2 * kap * CLam dmin σ02 + 2 * kap ^ 2 * CM fbar dmin σ02 * σ02 / dmin
/-- ‖R‖ ≤ C_Rb/m. -/
noncomputable def CRb : ℝ := kap * σ02 / dmin + CR fbar dmin σ02 kap
/-- ‖I − R‖ ≤ C_IR. -/
noncomputable def CIR : ℝ := Real.sqrt (2 * kap) * (fbar + 1)
/-- per-unit ‖D⁻¹(I−R) − D⁰⁻¹(I−R⁰)‖ ≤ C_G r. -/
noncomputable def CG : ℝ := 2 * CIR fbar kap / dmin ^ 2 + CR fbar dmin σ02 kap / dmin
/-- ‖χ − χ⁰‖ ≤ C_χ r Σ ζ_i. -/
noncomputable def Cchi : ℝ := 2 * C3 fbar dmin σ02 kap / dmin ^ 2 + C2 fbar dmin σ02 kap / dmin
/-- ‖ν̂⁰‖ ≤ C_ν0 ζ̄_T. -/
noncomputable def Cnu0 : ℝ := Real.sqrt kap * max fbar 1 / (γ * dmin)
/-- ‖ν̂ − ν̂⁰‖ ≤ C_dν r ζ̄_T. -/
noncomputable def Cdnu : ℝ :=
  2 / γ * (Cchi fbar dmin σ02 kap + CG fbar dmin σ02 kap * Cnu0 fbar dmin kap γ)
/-- The constant of Lemma Stability (ν). -/
noncomputable def CLnu : ℝ := max (CL fbar dmin σ02 kap)
  (CRb fbar dmin σ02 kap * (Cnu0 fbar dmin kap γ + Cdnu fbar dmin σ02 kap γ) +
   fbar * CR fbar dmin σ02 kap * (Cnu0 fbar dmin kap γ + Cdnu fbar dmin σ02 kap γ) +
   fbar * (kap * σ02 / dmin) * Cdnu fbar dmin σ02 kap γ)
end Constants

namespace StabSetting

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P] [Nonempty P]
variable {F F0 : Matrix P κ ℝ} {D D0 : Matrix κ κ ℝ} {σ2 σ02 fbar dmin kap r : ℝ}
variable (h : StabSetting F F0 D D0 σ2 σ02 fbar dmin kap r)
include h

lemma Rmat_eq : Rmat F D σ2 = (Fᵀ * F + σ2 • D⁻¹)⁻¹ * (σ2 • D⁻¹) := rfl
lemma Rmat0_eq : Rmat F0 D0 σ02 = (F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹) := rfl

lemma norm_Lam0 : ‖σ02 • D0⁻¹‖ ≤ σ02 / dmin := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.σ02_pos, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left h.norm_D0inv h.σ02_pos.le

lemma norm_R0 : ‖Rmat F0 D0 σ02‖ ≤ kap * σ02 / dmin / Fintype.card P := by
  have := h.kap_pos; have := h.mR_ge_one; have := h.dmin_pos; have := h.σ02_pos
  rw [h.Rmat0_eq]
  refine (l2_opNorm_mul _ _).trans ((mul_le_mul h.norm_M0inv h.norm_Lam0 (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_))
  field_simp

lemma norm_Rdiff : ‖Rmat F D σ2 - Rmat F0 D0 σ02‖ ≤
    CR fbar dmin σ02 kap * r / Fintype.card P := by
  have hk := h.kap_pos; have hm := h.mR_ge_one; have hd := h.dmin_pos; have hσ := h.σ02_pos
  have hr := h.r_pos; have hCM := h.CM_pos; have hCL := h.CLam_nn
  rw [h.Rmat_eq, h.Rmat0_eq]
  set M := Fᵀ * F + σ2 • D⁻¹
  set M0 := F0ᵀ * F0 + σ02 • D0⁻¹
  have e : M⁻¹ * (σ2 • D⁻¹) - M0⁻¹ * (σ02 • D0⁻¹) =
      M⁻¹ * (σ2 • D⁻¹ - σ02 • D0⁻¹) + M⁻¹ * (M0 - M) * (M0⁻¹ * (σ02 • D0⁻¹)) := by
    have h2 : M⁻¹ * (M0 - M) * (M0⁻¹ * (σ02 • D0⁻¹)) =
        M⁻¹ * (σ02 • D0⁻¹) - M0⁻¹ * (σ02 • D0⁻¹) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M0, mul_nonsing_inv _ h.M0_unit, Matrix.one_mul,
        ← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ h.M_unit, Matrix.one_mul]
    rw [h2, Matrix.mul_sub]; abel
  rw [e]
  have b1 : ‖M⁻¹ * (σ2 • D⁻¹ - σ02 • D0⁻¹)‖ ≤ (2 * kap / Fintype.card P) * (CLam dmin σ02 * r) :=
    (l2_opNorm_mul _ _).trans (mul_le_mul h.norm_Minv h.norm_Lam_diff (norm_nonneg _)
      (by positivity))
  have b2 : ‖M⁻¹ * (M0 - M) * (M0⁻¹ * (σ02 • D0⁻¹))‖ ≤
      ((2 * kap / Fintype.card P) * (CM fbar dmin σ02 * Fintype.card P * r)) *
        (kap / Fintype.card P * (σ02 / dmin)) := by
    refine (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans
      (mul_le_mul h.norm_Minv (by rw [norm_sub_rev]; exact h.norm_M_diff) (norm_nonneg _)
        (by positivity))) ((l2_opNorm_mul _ _).trans (mul_le_mul h.norm_M0inv h.norm_Lam0
          (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  unfold CR; field_simp

lemma norm_Rmat : ‖Rmat F D σ2‖ ≤ CRb fbar dmin σ02 kap / Fintype.card P := by
  have hm := h.mR_ge_one; have := h.r_le_one; have hr := h.r_pos
  have hCR : 0 ≤ CR fbar dmin σ02 kap := by
    have := h.kap_pos; have := h.CLam_nn; have := h.CM_pos; have := h.dmin_pos
    have := h.σ02_pos; unfold CR; positivity
  have := norm_add_le (Rmat F D σ2 - Rmat F0 D0 σ02) (Rmat F0 D0 σ02)
  rw [sub_add_cancel] at this
  refine this.trans ((add_le_add h.norm_Rdiff h.norm_R0).trans ?_)
  unfold CRb
  rw [add_div]
  have : CR fbar dmin σ02 kap * r / Fintype.card P ≤ CR fbar dmin σ02 kap / Fintype.card P := by
    gcongr; nlinarith
  linarith

lemma norm_IR : ‖1 - Rmat F D σ2‖ ≤ CIR fbar kap := by
  have hm := h.mR_ge_one
  have hs1 := h.s_ge_one
  rw [← W_mul_F F D σ2 h.M_unit]
  unfold Wmat Mmat
  refine (l2_opNorm_mul _ _).trans ((mul_le_mul h.norm_W h.norm_F (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_))
  unfold CIR; field_simp

lemma norm_Dinv_diff : ‖D⁻¹ - D0⁻¹‖ ≤ 2 * r / dmin ^ 2 := by
  have hdm := h.dmin_pos; have hr := h.r_pos
  have e : D⁻¹ - D0⁻¹ = D⁻¹ * (D0 - D) * D0⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ h.D0_unit,
      Matrix.mul_one, nonsing_inv_mul _ h.D_unit, Matrix.one_mul]
  rw [e]
  have hDD' : ‖D0 - D‖ ≤ r := by rw [norm_sub_rev]; exact h.Dd
  refine (l2_opNorm_mul _ _).trans ((mul_le_mul ((l2_opNorm_mul _ _).trans
    (mul_le_mul h.norm_Dinv hDD' (norm_nonneg _) (by positivity))) h.norm_D0inv (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- Per-unit: ‖D⁻¹(I−R) − D⁰⁻¹(I−R⁰)‖ ≤ C_G r. -/
lemma norm_Gterm_diff : ‖D⁻¹ * (1 - Rmat F D σ2) - D0⁻¹ * (1 - Rmat F0 D0 σ02)‖ ≤
    CG fbar dmin σ02 kap * r := by
  have hdm := h.dmin_pos; have hr := h.r_pos; have hm := h.mR_ge_one
  have e : D⁻¹ * (1 - Rmat F D σ2) - D0⁻¹ * (1 - Rmat F0 D0 σ02) =
      (D⁻¹ - D0⁻¹) * (1 - Rmat F D σ2) - D0⁻¹ * (Rmat F D σ2 - Rmat F0 D0 σ02) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  have hCR : 0 ≤ CR fbar dmin σ02 kap := by
    have := h.kap_pos; have := h.CLam_nn; have := h.CM_pos; have := h.σ02_pos
    unfold CR; positivity
  have b1 := (l2_opNorm_mul (D⁻¹ - D0⁻¹) (1 - Rmat F D σ2)).trans
    (mul_le_mul h.norm_Dinv_diff h.norm_IR (norm_nonneg _) (by positivity))
  have b2 := (l2_opNorm_mul D0⁻¹ (Rmat F D σ2 - Rmat F0 D0 σ02)).trans
    (mul_le_mul h.norm_D0inv h.norm_Rdiff (norm_nonneg _) (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have : 1 / dmin * (CR fbar dmin σ02 kap * r / Fintype.card P) ≤
      1 / dmin * (CR fbar dmin σ02 kap * r) := by
    gcongr
    exact div_le_self (by positivity) hm
  unfold CG
  have e2 : 2 * r / dmin ^ 2 * CIR fbar kap + 1 / dmin * (CR fbar dmin σ02 kap * r) =
      (2 * CIR fbar kap / dmin ^ 2 + CR fbar dmin σ02 kap / dmin) * r := by ring
  linarith

/-- The three bounds on a(η) and a(η⁰) from the proof of Lemma Stability. -/
theorem a_bounds (α : EuclideanSpace ℝ κ) (ε e : EuclideanSpace ℝ P) (he : ∀ j, |e j| ≤ r) :
    let u0 := act F0 α + ε
    let a := act ((Fᵀ * F + σ2 • D⁻¹)⁻¹ * Fᵀ) (u0 - e)
    let a0 := act ((F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ) u0
    let ζ := 1 + ‖α‖ + ‖ε‖ / Real.sqrt (Fintype.card P)
    ‖a - a0‖ ≤ C2 fbar dmin σ02 kap * r * ζ ∧ ‖a‖ ≤ C3 fbar dmin σ02 kap * ζ ∧
      ‖a0‖ ≤ Real.sqrt kap * max fbar 1 * ζ := by
  intro u0 a a0 ζ
  set s := Real.sqrt (Fintype.card P)
  set W := (Fᵀ * F + σ2 • D⁻¹)⁻¹ * Fᵀ
  set W0 := (F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ
  have hs1 : 1 ≤ s := h.s_ge_one
  have hs0 : 0 < s := by linarith
  have hk := h.kap_pos; have hr := h.r_pos; have hr1 := h.r_le_one; have hfb := h.fbar_nn
  have hα := norm_nonneg α; have hε := norm_nonneg ε
  have hεs : 0 ≤ ‖ε‖ / s := div_nonneg hε hs0.le
  have hζ1 : 1 ≤ ζ := by simp only [ζ]; linarith
  have hu0 : ‖u0‖ ≤ s * fbar * ‖α‖ + ‖ε‖ := by
    calc ‖u0‖ ≤ ‖act F0 α‖ + ‖ε‖ := norm_add_le _ _
      _ ≤ ‖F0‖ * ‖α‖ + ‖ε‖ := by gcongr; exact norm_act_le _ _
      _ ≤ s * fbar * ‖α‖ + ‖ε‖ := by gcongr; exact h.norm_F0
  have hen : ‖e‖ ≤ s * r := norm_le_of_coords e hr.le he
  have hW : ‖W‖ ≤ Real.sqrt (2 * kap) / s := h.norm_W
  have hW0 : ‖W0‖ ≤ Real.sqrt kap / s := h.norm_W0
  have hB : ‖W - W0‖ ≤ C1 fbar dmin σ02 kap * r / s := h.norm_bracket
  have hC1 : 0 ≤ C1 fbar dmin σ02 kap := by have := h.CM_pos; unfold C1; positivity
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
    have e2 : (Real.sqrt (2 * kap) / s) * (s * r) = r * Real.sqrt (2 * kap) := by field_simp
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
      _ = C2 fbar dmin σ02 kap * r * ζ := by simp only [ζ]; ring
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
      _ = Real.sqrt kap * max fbar 1 * ζ := by simp only [ζ]; ring
  have hC2 : 0 ≤ C2 fbar dmin σ02 kap := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have ha : ‖a‖ ≤ C3 fbar dmin σ02 kap * ζ := by
    have : ‖a‖ ≤ ‖a0‖ + ‖a - a0‖ := by
      have := norm_add_le a0 (a - a0); rwa [add_sub_cancel] at this
    have hζ0 : 0 ≤ ζ := by linarith
    calc ‖a‖ ≤ ‖a0‖ + ‖a - a0‖ := this
      _ ≤ Real.sqrt kap * max fbar 1 * ζ + C2 fbar dmin σ02 kap * r * ζ := add_le_add ha0 hΔ
      _ ≤ Real.sqrt kap * max fbar 1 * ζ + C2 fbar dmin σ02 kap * 1 * ζ := by gcongr
      _ = C3 fbar dmin σ02 kap * ζ := by unfold C3; ring
  exact ⟨hΔ, ha, ha0⟩

end StabSetting

lemma arith_nu0 (γ N d c z : ℝ) (hγ : 0 < γ) (hN : 0 < N) (hd : 0 < d) :
    1 / (γ * N) * (1 / d * c * (N * z)) = c / (γ * d) * z := by
  field_simp

lemma arith_dnu (γ N A B C r z : ℝ) (hγ : 0 < γ) (hN : 0 < N) :
    2 / (γ * N) * (A * r * (N * z) + N * (B * r) * (C * z)) = 2 / γ * (A + B * C) * r * z := by
  field_simp

section Multi

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {P : ι → Type*} [∀ i, Fintype (P i)]
  [∀ i, DecidableEq (P i)] [∀ i, Nonempty (P i)]
variable {T : Finset ι} {F F0 : ∀ i, Matrix (P i) κ ℝ} {D D0 : Matrix κ κ ℝ}
  {σ2 σ02 fbar dmin kap γ r : ℝ}

/-- ‖G − G⁰‖ ≤ N_tr C_G r, λ_min(G) ≥ γN_tr/2, ‖G⁻¹‖ ≤ 2/(γN_tr). -/
theorem G_bounds (hS : ∀ i ∈ T, StabSetting (F i) (F0 i) D D0 σ2 σ02 fbar dmin kap r)
    (hpool : PooledSetting T F0 D0 σ02 fbar dmin kap γ)
    (hrG : r ≤ γ / (2 * CG fbar dmin σ02 kap)) :
    ‖Gmat T F D σ2 - Gmat T F0 D0 σ02‖ ≤ T.card * (CG fbar dmin σ02 kap * r) ∧
      IsUnit (Gmat T F D σ2).det ∧ ‖(Gmat T F D σ2)⁻¹‖ ≤ 2 / (γ * T.card) := by
  have hγ := hpool.γ_pos; have hN := hpool.Ntr_pos
  obtain ⟨i0, hi0⟩ := hpool.T_ne
  have h0 := hS i0 hi0
  have hr := h0.r_pos
  have hdiff : ‖Gmat T F D σ2 - Gmat T F0 D0 σ02‖ ≤ T.card * (CG fbar dmin σ02 kap * r) := by
    unfold Gmat
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => (hS i hi).norm_Gterm_diff).trans ?_
    simp
  have hCG : 0 < CG fbar dmin σ02 kap := by
    have := h0.dmin_pos; have := h0.kap_pos; have := h0.fbar_nn
    have hCR : 0 ≤ CR fbar dmin σ02 kap := by
      have := h0.CLam_nn; have := h0.CM_pos; have := h0.σ02_pos; unfold CR; positivity
    have hsq : 0 < Real.sqrt (2 * kap) := Real.sqrt_pos.mpr (by linarith)
    have : 0 < CIR fbar kap := by unfold CIR; positivity
    unfold CG; positivity
  have hq : ∀ v : EuclideanSpace ℝ κ, (γ * T.card / 2) * ‖v‖ ^ 2 ≤ ⟪v, act (Gmat T F D σ2) v⟫ := by
    intro v
    have := quad_perturb hpool.G0q hdiff v
    have hle : T.card * (CG fbar dmin σ02 kap * r) ≤ γ * T.card / 2 := by
      have : CG fbar dmin σ02 kap * r ≤ γ / 2 := by
        rw [le_div_iff₀ (by positivity)] at hrG
        nlinarith
      nlinarith
    nlinarith [sq_nonneg ‖v‖]
  have hpos : 0 < γ * T.card / 2 := by positivity
  refine ⟨hdiff, isUnit_det_of_quad hpos hq, ?_⟩
  have := norm_inv_le_of_quad hpos hq
  rwa [show 1 / (γ * T.card / 2) = 2 / (γ * T.card) by field_simp] at this

/-- **Lemma "Stability in the components (ν)".** -/
theorem stability_nu (hS : ∀ i ∈ T, StabSetting (F i) (F0 i) D D0 σ2 σ02 fbar dmin kap r)
    (hpool : PooledSetting T F0 D0 σ02 fbar dmin kap γ)
    (hrG : r ≤ γ / (2 * CG fbar dmin σ02 kap))
    (α : ι → EuclideanSpace ℝ κ) (ε e : ∀ i, EuclideanSpace ℝ (P i))
    (he : ∀ i ∈ T, ∀ j, |e i j| ≤ r)
    (k : ι) (hk : k ∈ T) (φ φ0 : EuclideanSpace ℝ κ) (gd : ℝ)
    (hφ : ‖φ - φ0‖ ≤ r) (hφ0 : ‖φ0‖ ≤ fbar) (hgd : |gd| ≤ r)
    (a a0 : ι → EuclideanSpace ℝ κ) (ζ : ι → ℝ) (νh νh0 : EuclideanSpace ℝ κ)
    (ha : ∀ i, a i = act (((F i)ᵀ * F i + σ2 • D⁻¹)⁻¹ * (F i)ᵀ)
      (act (F0 i) (α i) + ε i - e i))
    (ha0 : ∀ i, a0 i = act (((F0 i)ᵀ * F0 i + σ02 • D0⁻¹)⁻¹ * (F0 i)ᵀ) (act (F0 i) (α i) + ε i))
    (hζdef : ∀ i, ζ i = 1 + ‖α i‖ + ‖ε i‖ / Real.sqrt (Fintype.card (P i)))
    (hνh : νh = act (Gmat T F D σ2)⁻¹ (∑ i ∈ T, act D⁻¹ (a i)))
    (hνh0 : νh0 = act (Gmat T F0 D0 σ02)⁻¹ (∑ i ∈ T, act D0⁻¹ (a0 i))) :
    |gd + ⟪φ, a k + act (Rmat (F k) D σ2) νh⟫ - ⟪φ0, a0 k + act (Rmat (F0 k) D0 σ02) νh0⟫| ≤
      CLnu fbar dmin σ02 kap γ * r *
        (ζ k + (∑ i ∈ T, ζ i) / T.card / Fintype.card (P k)) := by
  have hγ := hpool.γ_pos; have hN := hpool.Ntr_pos
  have hk0 := hS k hk
  have hr := hk0.r_pos; have hr1 := hk0.r_le_one; have hdm := hk0.dmin_pos
  have hkap := hk0.kap_pos; have hσ := hk0.σ02_pos; have hfb := hk0.fbar_nn
  have h1γ : 0 ≤ 1 / (γ * T.card) := by positivity
  have h2γ : 0 ≤ 2 / (γ * T.card) := by positivity
  obtain ⟨hGd, hGu, hGi⟩ := G_bounds hS hpool hrG
  have hG0u := hpool.G0_unit
  have hG0i := hpool.norm_G0inv
  set G := Gmat T F D σ2
  set G0 := Gmat T F0 D0 σ02
  set χ := ∑ i ∈ T, act D⁻¹ (a i)
  set χ0 := ∑ i ∈ T, act D0⁻¹ (a0 i)
  have hab : ∀ i ∈ T, ‖a i - a0 i‖ ≤ C2 fbar dmin σ02 kap * r * ζ i ∧
      ‖a i‖ ≤ C3 fbar dmin σ02 kap * ζ i ∧ ‖a0 i‖ ≤ Real.sqrt kap * max fbar 1 * ζ i := by
    intro i hi
    have := (hS i hi).a_bounds (α i) (ε i) (e i) (he i hi)
    simp only at this
    rw [ha i, ha0 i, hζdef i]; exact this
  have hζ1 : ∀ i, 1 ≤ ζ i := fun i => by
    have := norm_nonneg (α i)
    have : 0 ≤ ‖ε i‖ / Real.sqrt (Fintype.card (P i)) := by positivity
    rw [hζdef i]; linarith
  set ζT := (∑ i ∈ T, ζ i) / T.card with hζTdef
  have hζT : 0 ≤ ζT := by
    have : 0 ≤ ∑ i ∈ T, ζ i := Finset.sum_nonneg fun i _ => by linarith [hζ1 i]
    positivity
  have hsumζ : ∑ i ∈ T, ζ i = T.card * ζT := by rw [hζTdef]; field_simp
  clear_value ζT
  have hC2 : 0 ≤ C2 fbar dmin σ02 kap := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hC3 : 0 ≤ C3 fbar dmin σ02 kap := by
    unfold C3; have := Real.sqrt_nonneg kap; have : 0 ≤ max fbar 1 := le_trans zero_le_one
      (le_max_right _ _)
    positivity
  have hCG : 0 ≤ CG fbar dmin σ02 kap := by
    have hCR : 0 ≤ CR fbar dmin σ02 kap := by
      have := hk0.CLam_nn; have := hk0.CM_pos; unfold CR; positivity
    unfold CG CIR; positivity
  have hNCG : 0 ≤ (T.card : ℝ) * (CG fbar dmin σ02 kap * r) :=
    mul_nonneg hN.le (mul_nonneg hCG hr.le)
  -- χ − χ⁰
  have hχ : ‖χ - χ0‖ ≤ Cchi fbar dmin σ02 kap * r * ∑ i ∈ T, ζ i := by
    simp only [χ, χ0]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨hd, ha, -⟩ := hab i hi
    have hi0 := hS i hi
    have e1 : act D⁻¹ (a i) - act D0⁻¹ (a0 i) = act (D⁻¹ - D0⁻¹) (a i) + act D0⁻¹ (a i - a0 i) := by
      rw [act_sub, act_vsub]; abel
    rw [e1]
    have b1 := (norm_act_le (D⁻¹ - D0⁻¹) (a i)).trans
      (mul_le_mul hi0.norm_Dinv_diff ha (norm_nonneg _) (by positivity))
    have b2 := (norm_act_le D0⁻¹ (a i - a0 i)).trans
      (mul_le_mul hi0.norm_D0inv hd (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    unfold Cchi; ring
  -- ‖ν̂⁰‖
  have hν0 : ‖νh0‖ ≤ Cnu0 fbar dmin kap γ * ζT := by
    have hc : ‖χ0‖ ≤ 1 / dmin * (Real.sqrt kap * max fbar 1) * ∑ i ∈ T, ζ i := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      obtain ⟨-, -, ha0⟩ := hab i hi
      refine (norm_act_le _ _).trans ((mul_le_mul (hS i hi).norm_D0inv ha0 (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_))
      ring
    rw [hνh0]
    refine (norm_act_le _ _).trans ((mul_le_mul hG0i hc (norm_nonneg _) h1γ).trans
      (le_of_eq ?_))
    rw [hsumζ]; unfold Cnu0; exact arith_nu0 γ _ dmin _ ζT hγ hN hdm
  -- ν̂ − ν̂⁰
  have hdν : ‖νh - νh0‖ ≤ Cdnu fbar dmin σ02 kap γ * r * ζT := by
    have e : νh - νh0 = act G⁻¹ ((χ - χ0) - act (G - G0) νh0) := by
      have h1 : act G0 νh0 = χ0 := by rw [hνh0]; exact act_inv_cancel hG0u χ0
      have h2 : act G⁻¹ (act G νh0) = νh0 := by rw [← act_mul, nonsing_inv_mul _ hGu, act_one]
      rw [act_sub, act_vsub, act_vsub, act_vsub, h1, h2, hνh]; abel
    rw [e]
    have hb : ‖(χ - χ0) - act (G - G0) νh0‖ ≤
        Cchi fbar dmin σ02 kap * r * ∑ i ∈ T, ζ i +
          T.card * (CG fbar dmin σ02 kap * r) * (Cnu0 fbar dmin kap γ * ζT) :=
      (norm_sub_le _ _).trans (add_le_add hχ ((norm_act_le _ _).trans
        (mul_le_mul hGd hν0 (norm_nonneg _) hNCG)))
    refine (norm_act_le _ _).trans ((mul_le_mul hGi hb (norm_nonneg _) h2γ).trans
      (le_of_eq ?_))
    rw [hsumζ]; unfold Cdnu; exact arith_dnu γ _ _ _ _ r ζT hγ hN
  have hCnu0 : 0 ≤ Cnu0 fbar dmin kap γ := by
    unfold Cnu0; have : 0 ≤ max fbar 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hCchi : 0 ≤ Cchi fbar dmin σ02 kap := by unfold Cchi; positivity
  have hCdnu : 0 ≤ Cdnu fbar dmin σ02 kap γ := by unfold Cdnu; positivity
  have hνn : ‖νh‖ ≤ (Cnu0 fbar dmin kap γ + Cdnu fbar dmin σ02 kap γ) * ζT := by
    have := norm_add_le (νh - νh0) νh0
    rw [sub_add_cancel] at this
    refine this.trans ((add_le_add hdν hν0).trans ?_)
    have : Cdnu fbar dmin σ02 kap γ * r * ζT ≤ Cdnu fbar dmin σ02 kap γ * ζT := by
      have := mul_le_mul_of_nonneg_left hr1 hCdnu
      nlinarith
    linarith
  -- the prior-mean-zero part (Lemma Stability)
  have hbase := stability hk0 (α k) (ε k) (e k) φ φ0 gd (he k hk) hφ hφ0 hgd
  simp only at hbase
  rw [← ha k, ← ha0 k, ← hζdef k] at hbase
  -- the remaining three terms
  set m : ℝ := ((Fintype.card (P k) : ℕ) : ℝ) with hmdef
  have hm := hk0.mR_ge_one
  set R := Rmat (F k) D σ2
  set R0 := Rmat (F0 k) D0 σ02
  have hRn : ‖R‖ ≤ CRb fbar dmin σ02 kap / m := hk0.norm_Rmat
  have hRd : ‖R - R0‖ ≤ CR fbar dmin σ02 kap * r / m := hk0.norm_Rdiff
  have hR0 : ‖R0‖ ≤ kap * σ02 / dmin / m := hk0.norm_R0
  have hCR : 0 ≤ CR fbar dmin σ02 kap := by
    have := hk0.CLam_nn; have := hk0.CM_pos; unfold CR; positivity
  have hCRb : 0 ≤ CRb fbar dmin σ02 kap := by unfold CRb; positivity
  set K := CRb fbar dmin σ02 kap * (Cnu0 fbar dmin kap γ + Cdnu fbar dmin σ02 kap γ) +
    fbar * CR fbar dmin σ02 kap * (Cnu0 fbar dmin kap γ + Cdnu fbar dmin σ02 kap γ) +
    fbar * (kap * σ02 / dmin) * Cdnu fbar dmin σ02 kap γ
  have hrest : |⟪φ, act R νh⟫ - ⟪φ0, act R0 νh0⟫| ≤ K * r * (ζT / m) := by
    have dec : ⟪φ, act R νh⟫ - ⟪φ0, act R0 νh0⟫ =
        ⟪φ - φ0, act R νh⟫ + ⟪φ0, act (R - R0) νh⟫ + ⟪φ0, act R0 (νh - νh0)⟫ := by
      rw [inner_sub_left, act_sub, inner_sub_right, act_vsub, inner_sub_right]; ring
    rw [dec]
    have t1 : |⟪φ - φ0, act R νh⟫| ≤ r * (CRb fbar dmin σ02 kap / m *
        ((Cnu0 fbar dmin kap γ + Cdnu fbar dmin σ02 kap γ) * ζT)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hφ ((norm_act_le _ _).trans
        (mul_le_mul hRn hνn (norm_nonneg _) (by positivity))) (norm_nonneg _) hr.le)
    have t2 : |⟪φ0, act (R - R0) νh⟫| ≤ fbar * (CR fbar dmin σ02 kap * r / m *
        ((Cnu0 fbar dmin kap γ + Cdnu fbar dmin σ02 kap γ) * ζT)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hφ0 ((norm_act_le _ _).trans
        (mul_le_mul hRd hνn (norm_nonneg _) (by positivity))) (norm_nonneg _) hfb)
    have t3 : |⟪φ0, act R0 (νh - νh0)⟫| ≤ fbar * (kap * σ02 / dmin / m *
        (Cdnu fbar dmin σ02 kap γ * r * ζT)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hφ0 ((norm_act_le _ _).trans
        (mul_le_mul hR0 hdν (norm_nonneg _) (by positivity))) (norm_nonneg _) hfb)
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_))
    simp only [K]; field_simp
  have hK : K ≤ CLnu fbar dmin σ02 kap γ := le_max_right _ _
  have hCL : CL fbar dmin σ02 kap ≤ CLnu fbar dmin σ02 kap γ := le_max_left _ _
  have dec2 : gd + ⟪φ, a k + act R νh⟫ - ⟪φ0, a0 k + act R0 νh0⟫ =
      (gd + ⟪φ, a k⟫ - ⟪φ0, a0 k⟫) + (⟪φ, act R νh⟫ - ⟪φ0, act R0 νh0⟫) := by
    rw [inner_add_right, inner_add_right]; ring
  rw [dec2]
  have hζk := hζ1 k
  have hζTm : 0 ≤ ζT / m := by positivity
  calc _ ≤ |gd + ⟪φ, a k⟫ - ⟪φ0, a0 k⟫| + |⟪φ, act R νh⟫ - ⟪φ0, act R0 νh0⟫| := abs_add_le _ _
    _ ≤ CL fbar dmin σ02 kap * r * ζ k + K * r * (ζT / m) := add_le_add hbase hrest
    _ ≤ CLnu fbar dmin σ02 kap γ * r * ζ k + CLnu fbar dmin σ02 kap γ * r * (ζT / m) := by
        gcongr
    _ = CLnu fbar dmin σ02 kap γ * r * (ζ k + ζT / m) := by ring

/-- **Lemma Stability (ν), variance part**: ℓ(η)ᵀG(η)⁻¹ℓ(η) ≤ (2C_Rb²(f̄+1)²/γ) w_N, with
ℓ(η) = |O|⁻¹ Σ_{i∈s} R_i(η)ᵀc_i(f), ‖c_i(f)‖ ≤ n_i(f̄+1), s ⊆ T. Together with
v_c(η) ≤ C w_N (`stability_variance`, `var_aggregate`) this gives v_c^ν(η) ≤ C w_N. -/
theorem stability_nu_variance (hS : ∀ i ∈ T, StabSetting (F i) (F0 i) D D0 σ2 σ02 fbar dmin kap r)
    (hpool : PooledSetting T F0 D0 σ02 fbar dmin kap γ)
    (hrG : r ≤ γ / (2 * CG fbar dmin σ02 kap))
    (s : Finset ι) (hs : s ⊆ T) (hsne : s.Nonempty) (c : ι → EuclideanSpace ℝ κ) (n : ι → ℝ)
    (hn : ∀ i ∈ s, 1 ≤ n i) (hc : ∀ i ∈ s, ‖c i‖ ≤ n i * (fbar + 1)) :
    let ℓ := (1 / Osz s n) • ∑ i ∈ s, act (Rmat (F i) D σ2)ᵀ (c i)
    ⟪ℓ, act (Gmat T F D σ2)⁻¹ ℓ⟫ ≤
      2 * (CRb fbar dmin σ02 kap * (fbar + 1)) ^ 2 / γ *
        wN s n (fun i => (Fintype.card (P i) : ℝ)) := by
  intro ℓ
  have hγ := hpool.γ_pos; have hNt := hpool.Ntr_pos
  obtain ⟨-, -, hGi⟩ := G_bounds hS hpool hrG
  have hO := Osz_pos hsne hn
  obtain ⟨i0, hi0⟩ := hsne
  have h0 := hS i0 (hs hi0)
  have hfb := h0.fbar_nn
  have hCRb : 0 ≤ CRb fbar dmin σ02 kap := by
    have := h0.kap_pos; have := h0.σ02_pos; have := h0.dmin_pos
    have : 0 ≤ CR fbar dmin σ02 kap := by
      have := h0.CLam_nn; have := h0.CM_pos; unfold CR; positivity
    unfold CRb; positivity
  set K := CRb fbar dmin σ02 kap * (fbar + 1)
  have hK : 0 ≤ K := by positivity
  have hell : ‖ℓ‖ ≤ K * hN s n (fun i => (Fintype.card (P i) : ℝ)) := by
    simp only [ℓ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hN, mul_div_assoc',
      one_div_mul_eq_div, div_le_div_iff_of_pos_right hO, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hti := hS i (hs hi)
    have hm := hti.mR_ge_one
    refine (norm_act_le _ _).trans ?_
    rw [norm_transpose]
    refine (mul_le_mul hti.norm_Rmat (hc i hi) (norm_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    simp only [K]; field_simp
  have hhN : 0 ≤ hN s n (fun i => (Fintype.card (P i) : ℝ)) := by
    unfold hN
    exact div_nonneg (Finset.sum_nonneg fun i hi => by have := hn i hi; positivity) hO.le
  have hsq := hN_sq_le hs n (fun i => (Fintype.card (P i) : ℝ)) ⟨i0, hi0⟩ hn
    (fun i hi => (hS i (hs hi)).mR_ge_one)
  calc ⟪ℓ, act (Gmat T F D σ2)⁻¹ ℓ⟫ ≤ ‖ℓ‖ * ‖act (Gmat T F D σ2)⁻¹ ℓ‖ := real_inner_le_norm _ _
    _ ≤ ‖ℓ‖ * (2 / (γ * T.card) * ‖ℓ‖) :=
        mul_le_mul_of_nonneg_left ((norm_act_le _ _).trans
          (mul_le_mul_of_nonneg_right hGi (norm_nonneg _))) (norm_nonneg _)
    _ = 2 / γ * (‖ℓ‖ ^ 2 / T.card) := by field_simp
    _ ≤ 2 / γ * ((K * hN s n (fun i => (Fintype.card (P i) : ℝ))) ^ 2 / T.card) := by
        gcongr
    _ = 2 * K ^ 2 / γ * (hN s n (fun i => (Fintype.card (P i) : ℝ)) ^ 2 / T.card) := by ring
    _ ≤ 2 * K ^ 2 / γ * wN s n (fun i => (Fintype.card (P i) : ℝ)) := by gcongr

end Multi

end GscFpca
