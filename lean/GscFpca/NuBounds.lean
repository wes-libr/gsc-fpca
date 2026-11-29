/-
GSC-FPCA, Appendix C, Lemma "Oracle expansion (ν)": the bounds.

  ‖(D⁰)⁻¹(I − R_i)‖ ≤ d_min⁻¹   (0 ⪯ D⁻¹(I−R) = FᵀV⁻¹F ⪯ D⁻¹),
  ‖(G⁰)⁻¹‖ ≤ (γ N_tr)⁻¹         (Assumption "Pooled pre-period"),
  ‖ν*‖ ≤ ν̄/(γ d_min),  ‖ℓ‖ ≤ C h_N,  |B^ν_N| ≤ C h_N max_i ‖ν_i − ν*‖,
  Var(T_4N | design) ≤ C_Σ ℓᵀ(G⁰)⁻¹ℓ ≤ C h_N²/N_tr,   h_N²/N_tr ≤ w_N.
-/
import GscFpca.NuAlgebra
import GscFpca.OracleBounds
import GscFpca.OracleProb
import GscFpca.Rate

open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

lemma act_vadd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (v w : EuclideanSpace ℝ n) : act A (v + w) = act A v + act A w := by
  simp [act_def, mulVec_add]

lemma act_vsmul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (t : ℝ) (v : EuclideanSpace ℝ n) : act A (t • v) = t • act A v := by
  simp [act_def, mulVec_smul]


section PSD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cauchy–Schwarz for a symmetric positive semidefinite form: ⟨x,Ay⟩² ≤ ⟨x,Ax⟩⟨y,Ay⟩. -/
lemma psd_cauchy_schwarz (A : Matrix n n ℝ) (hAs : Aᵀ = A)
    (hpsd : ∀ v : EuclideanSpace ℝ n, 0 ≤ ⟪v, act A v⟫) (x y : EuclideanSpace ℝ n) :
    ⟪x, act A y⟫ ^ 2 ≤ ⟪x, act A x⟫ * ⟪y, act A y⟫ := by
  have hsym : ⟪y, act A x⟫ = ⟪x, act A y⟫ := by
    have := inner_act_transpose A y x
    rw [hAs] at this
    rw [← this]; exact real_inner_comm _ _
  set a := ⟪x, act A x⟫; set b := ⟪x, act A y⟫; set c := ⟪y, act A y⟫
  have hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    have := hpsd (x + t • y)
    rw [act_vadd, act_vsmul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hsym] at this
    nlinarith [this]
  have ha : 0 ≤ a := hpsd x
  have hc : 0 ≤ c := hpsd y
  rcases hc.eq_or_lt with h0 | hpos
  · -- c = 0 forces b = 0
    have hb : b = 0 := by
      by_contra hb
      have := hq (-(a + 1) / (2 * b))
      rw [← h0] at this
      have e : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
    rw [hb, ← h0]; simp
  · have := hq (-b / c)
    have e : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
    rw [e] at this
    have : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hpos] at this
    linarith

/-- A symmetric A with 0 ≤ ⟨v,Av⟩ ≤ K‖v‖² has ‖A‖ ≤ K. -/
lemma norm_le_of_psd_le (A : Matrix n n ℝ) (hAs : Aᵀ = A) {K : ℝ} (hK : 0 ≤ K)
    (hpsd : ∀ v : EuclideanSpace ℝ n, 0 ≤ ⟪v, act A v⟫)
    (hup : ∀ v : EuclideanSpace ℝ n, ⟪v, act A v⟫ ≤ K * ‖v‖ ^ 2) : ‖A‖ ≤ K := by
  apply opNorm_le_of hK
  intro v
  set w := act A v
  have hcs := psd_cauchy_schwarz A hAs hpsd w v
  have hww : ⟪w, act A v⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  rw [hww] at hcs
  have h1 := hup w
  have h2 := hup v
  have hw0 := norm_nonneg w
  have hv0 := norm_nonneg v
  have hwAw := hpsd w
  -- ‖w‖⁴ ≤ K‖w‖²·K‖v‖²
  have h4 : (‖w‖ ^ 2) ^ 2 ≤ (K * ‖w‖ ^ 2) * (K * ‖v‖ ^ 2) :=
    hcs.trans (mul_le_mul h1 h2 (hpsd v) (by positivity))
  rcases hw0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖w‖ ^ 2 ≤ K ^ 2 * ‖v‖ ^ 2 := by
      have hw2 : 0 < ‖w‖ ^ 2 := by positivity
      nlinarith
    have h5 : ‖w‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by rw [mul_pow]; exact this
    exact (pow_le_pow_iff_left₀ hw0 (by positivity) two_ne_zero).mp h5

end PSD

lemma ofLp_act {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ofLp (act A v) = A *ᵥ ofLp v := rfl

/-- For symmetric A with a positive quadratic lower bound, A⁻¹ ⪰ 0. -/
lemma inv_psd' {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ v : EuclideanSpace ℝ n, c * ‖v‖ ^ 2 ≤ ⟪v, act A v⟫) :
    ∀ v : EuclideanSpace ℝ n, 0 ≤ ⟪v, act A⁻¹ v⟫ := by
  intro v
  have hA := isUnit_det_of_quad hc hq
  set w := act A⁻¹ v
  have hw : act A w = v := act_inv_cancel hA v
  have : ⟪v, w⟫ = ⟪w, act A w⟫ := by rw [hw]; exact real_inner_comm _ _
  rw [this]
  have := hq w
  nlinarith [sq_nonneg ‖w‖]

namespace TruthSetting

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P] [Nonempty P]
variable {F0 : Matrix P κ ℝ} {D0 : Matrix κ κ ℝ} {σ02 fbar dmin kap : ℝ}
variable (h : TruthSetting F0 D0 σ02 fbar dmin kap)
include h

lemma V_q : ∀ w : EuclideanSpace ℝ P,
    σ02 * ‖w‖ ^ 2 ≤ ⟪w, act (F0 * D0 * F0ᵀ + σ02 • (1 : Matrix P P ℝ)) w⟫ := by
  intro w
  have e : ⟪w, act (F0 * D0 * F0ᵀ + σ02 • (1 : Matrix P P ℝ)) w⟫ =
      ⟪act F0ᵀ w, act D0 (act F0ᵀ w)⟫ + σ02 * ‖w‖ ^ 2 := by
    rw [act_add, act_smul, act_one, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, act_mul, act_mul, ← inner_act_transpose F0 w]
  rw [e]
  have := h.D0q (act F0ᵀ w)
  have := h.dmin_pos
  nlinarith [sq_nonneg ‖act F0ᵀ w‖]

lemma V_unit : IsUnit (F0 * D0 * F0ᵀ + σ02 • (1 : Matrix P P ℝ)).det :=
  isUnit_det_of_quad h.σ02_pos h.V_q

lemma V_symm : (F0 * D0 * F0ᵀ + σ02 • (1 : Matrix P P ℝ))ᵀ =
    F0 * D0 * F0ᵀ + σ02 • (1 : Matrix P P ℝ) := by
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, h.D0s, transpose_smul,
    transpose_one, Matrix.mul_assoc]

/-- D⁻¹(I − R) = FᵀV⁻¹F. -/
lemma DinvIR_eq : D0⁻¹ * (1 - Rmat F0 D0 σ02) =
    F0ᵀ * (F0 * D0 * F0ᵀ + σ02 • (1 : Matrix P P ℝ))⁻¹ * F0 := by
  rw [← W_mul_F F0 D0 σ02 h.M0_unit, ← Matrix.mul_assoc,
    woodbury F0 D0 σ02 h.D0_unit h.M0_unit h.V_unit]

lemma DinvIR_symm : (D0⁻¹ * (1 - Rmat F0 D0 σ02))ᵀ = D0⁻¹ * (1 - Rmat F0 D0 σ02) := by
  rw [h.DinvIR_eq, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    h.V_symm]
  simp only [Matrix.mul_assoc]

lemma DinvIR_psd : ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, act (D0⁻¹ * (1 - Rmat F0 D0 σ02)) v⟫ := by
  intro v
  rw [h.DinvIR_eq, act_mul, act_mul, ← inner_act_transpose F0ᵀ v, transpose_transpose]
  exact inv_psd' h.σ02_pos h.V_q _

lemma DinvR_psd : ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, act (D0⁻¹ * Rmat F0 D0 σ02) v⟫ := by
  intro v
  have hDit : (D0⁻¹)ᵀ = D0⁻¹ := by rw [transpose_nonsing_inv, h.D0s]
  have hMq := h.M0q
  have := h.kap_pos; have := h.mR_ge_one
  have hMpsd := inv_psd' (by positivity) hMq
  unfold Rmat Mmat
  rw [Matrix.mul_smul, Matrix.mul_smul, act_smul, real_inner_smul_right, act_mul, act_mul,
    ← inner_act_transpose D0⁻¹ v, hDit]
  exact mul_nonneg h.σ02_pos.le (hMpsd _)

/-- ‖(D⁰)⁻¹(I − R_i)‖ ≤ d_min⁻¹. -/
lemma norm_DinvIR : ‖D0⁻¹ * (1 - Rmat F0 D0 σ02)‖ ≤ 1 / dmin := by
  have hdm := h.dmin_pos
  apply norm_le_of_psd_le _ h.DinvIR_symm (by positivity) h.DinvIR_psd
  intro v
  have e : ⟪v, act (D0⁻¹ * (1 - Rmat F0 D0 σ02)) v⟫ =
      ⟪v, act D0⁻¹ v⟫ - ⟪v, act (D0⁻¹ * Rmat F0 D0 σ02) v⟫ := by
    rw [Matrix.mul_sub, Matrix.mul_one, act_sub, inner_sub_right]
  rw [e]
  have h1 := h.DinvR_psd v
  have h2 := abs_quad_le D0⁻¹ v
  have h3 : ‖D0⁻¹‖ * ‖v‖ ^ 2 ≤ 1 / dmin * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h.norm_D0inv (sq_nonneg _)
  have := (abs_le.mp h2).2
  linarith

end TruthSetting

section Pooled

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {P : ι → Type*} [∀ i, Fintype (P i)]
  [∀ i, DecidableEq (P i)] [∀ i, Nonempty (P i)]

/-- Assumption "Pooled pre-period": Assumption (Informative pre-period) for every treated unit,
and λ_min(G⁰) ≥ γ N_tr. -/
structure PooledSetting (T : Finset ι) (F0 : ∀ i, Matrix (P i) κ ℝ) (D0 : Matrix κ κ ℝ)
    (σ02 fbar dmin kap γ : ℝ) : Prop where
  truth : ∀ i ∈ T, TruthSetting (F0 i) D0 σ02 fbar dmin kap
  γ_pos : 0 < γ
  T_ne : T.Nonempty
  G0q : ∀ v : EuclideanSpace ℝ κ, γ * T.card * ‖v‖ ^ 2 ≤ ⟪v, act (Gmat T F0 D0 σ02) v⟫

namespace PooledSetting

variable {T : Finset ι} {F0 : ∀ i, Matrix (P i) κ ℝ} {D0 : Matrix κ κ ℝ}
  {σ02 fbar dmin kap γ : ℝ} (h : PooledSetting T F0 D0 σ02 fbar dmin kap γ)
include h

lemma Ntr_pos : (0 : ℝ) < T.card := by exact_mod_cast h.T_ne.card_pos

lemma G0_unit : IsUnit (Gmat T F0 D0 σ02).det := by
  have := h.γ_pos; have := h.Ntr_pos
  exact isUnit_det_of_quad (by positivity) h.G0q

/-- ‖(G⁰)⁻¹‖ ≤ (γ N_tr)⁻¹. -/
lemma norm_G0inv : ‖(Gmat T F0 D0 σ02)⁻¹‖ ≤ 1 / (γ * T.card) := by
  have := h.γ_pos; have := h.Ntr_pos
  exact norm_inv_le_of_quad (by positivity) h.G0q

lemma G0_symm : (Gmat T F0 D0 σ02)ᵀ = Gmat T F0 D0 σ02 := by
  unfold Gmat
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun i hi => (h.truth i hi).DinvIR_symm

/-- ‖ν*‖ ≤ ν̄/(γ d_min), ν* = (G⁰)⁻¹ Σ (D⁰)⁻¹(I − R_i)ν_i. -/
theorem norm_nustar (ν : ι → EuclideanSpace ℝ κ) {νbar : ℝ} (hν : ∀ i ∈ T, ‖ν i‖ ≤ νbar) :
    ‖act (Gmat T F0 D0 σ02)⁻¹ (∑ i ∈ T, act (D0⁻¹ * (1 - Rmat (F0 i) D0 σ02)) (ν i))‖ ≤
      νbar / (γ * dmin) := by
  have hγ := h.γ_pos; have hN := h.Ntr_pos
  obtain ⟨i0, hi0⟩ := h.T_ne
  have hdm := (h.truth i0 hi0).dmin_pos
  have hν0 : 0 ≤ νbar := (norm_nonneg _).trans (hν i0 hi0)
  have hterm : ∀ i ∈ T, ‖act (D0⁻¹ * (1 - Rmat (F0 i) D0 σ02)) (ν i)‖ ≤ 1 / dmin * νbar :=
    fun i hi => (norm_act_le _ _).trans (mul_le_mul (h.truth i hi).norm_DinvIR (hν i hi)
      (norm_nonneg _) (by positivity))
  have hsum : ‖∑ i ∈ T, act (D0⁻¹ * (1 - Rmat (F0 i) D0 σ02)) (ν i)‖ ≤
      T.card * (1 / dmin * νbar) := by
    refine (norm_sum_le T (fun i => act (D0⁻¹ * (1 - Rmat (F0 i) D0 σ02)) (ν i))).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  refine (norm_act_le _ _).trans ?_
  refine (mul_le_mul h.norm_G0inv hsum (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- ‖ℓ‖ ≤ (f̄κ̄σ₀²/d_min) h_N, ℓ = |O|⁻¹ Σ_{i∈s} R_iᵀ c_i, s ⊆ T the units with n_i ≥ 1. -/
theorem norm_ell (s : Finset ι) (hs : s ⊆ T) (hsne : s.Nonempty) (c : ι → EuclideanSpace ℝ κ)
    (n : ι → ℝ) (hn : ∀ i ∈ s, 1 ≤ n i) (hc : ∀ i ∈ s, ‖c i‖ ≤ n i * fbar) :
    ‖(1 / Osz s n) • ∑ i ∈ s, act (Rmat (F0 i) D0 σ02)ᵀ (c i)‖ ≤
      fbar * kap * σ02 / dmin * hN s n (fun i => (Fintype.card (P i) : ℝ)) := by
  have hO := Osz_pos hsne hn
  obtain ⟨i0, hi0⟩ := hsne
  have h0 := h.truth i0 (hs hi0)
  have := h0.fbar_nn; have := h0.kap_pos; have := h0.σ02_pos; have := h0.dmin_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hN, mul_div_assoc', one_div_mul_eq_div,
    div_le_div_iff_of_pos_right hO]
  calc ‖∑ i ∈ s, act (Rmat (F0 i) D0 σ02)ᵀ (c i)‖ ≤ ∑ i ∈ s, ‖act (Rmat (F0 i) D0 σ02)ᵀ (c i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ s, fbar * kap * σ02 / dmin * (n i / Fintype.card (P i)) := by
        apply Finset.sum_le_sum; intro i hi
        have hti := h.truth i (hs hi)
        have hm := hti.mR_ge_one
        refine (norm_act_le _ _).trans ?_
        rw [norm_transpose]
        calc ‖Rmat (F0 i) D0 σ02‖ * ‖c i‖ ≤ (kap * σ02 / (dmin * Fintype.card (P i))) *
              (n i * fbar) := mul_le_mul hti.norm_R (hc i hi) (norm_nonneg _) (by positivity)
          _ = fbar * kap * σ02 / dmin * (n i / Fintype.card (P i)) := by field_simp
    _ = fbar * kap * σ02 / dmin * ∑ i ∈ s, n i / Fintype.card (P i) := by rw [Finset.mul_sum]

/-- |B^ν_N| ≤ (f̄κ̄σ₀²/d_min) Δ h_N when ‖ν_i − ν*‖ ≤ Δ. -/
theorem bias_nu (s : Finset ι) (hs : s ⊆ T) (hsne : s.Nonempty) (c : ι → EuclideanSpace ℝ κ)
    (n : ι → ℝ) (hn : ∀ i ∈ s, 1 ≤ n i) (hc : ∀ i ∈ s, ‖c i‖ ≤ n i * fbar)
    (ν : ι → EuclideanSpace ℝ κ) (νs : EuclideanSpace ℝ κ) (Δ : ℝ)
    (hΔ : ∀ i ∈ s, ‖ν i - νs‖ ≤ Δ) :
    |(∑ i ∈ s, ⟪c i, act (Rmat (F0 i) D0 σ02) (ν i - νs)⟫) / Osz s n| ≤
      fbar * kap * σ02 / dmin * Δ * hN s n (fun i => (Fintype.card (P i) : ℝ)) := by
  apply bias_aggregate _ _ _ hsne hn
  intro i hi
  have := (h.truth i (hs hi)).bias_unit (c i) (ν i - νs) (n i) Δ (hc i hi) (hΔ i hi)
  simpa [Rmat, Mmat] using this

/-- The deterministic half of Var(T_4N) ≤ C h²/N_tr: with b = (D⁰)⁻¹(G⁰)⁻¹ℓ and Σ_i ⪯ C_Σ D⁰,
  Σ_{i∈T} bᵀ{(I−R_i)Σ_i(I−R_i)ᵀ + σ₀²W_iW_iᵀ}b ≤ C_Σ ℓᵀ(G⁰)⁻¹ℓ ≤ C_Σ ‖ℓ‖²/(γN_tr). -/
theorem T4_var_bound (Sig : ι → Matrix κ κ ℝ) (CS : ℝ) (hCS : 1 ≤ CS)
    (hSig : ∀ i ∈ T, ∀ v : EuclideanSpace ℝ κ, ⟪v, act (Sig i) v⟫ ≤ CS * ⟪v, act D0 v⟫)
    (ℓ : EuclideanSpace ℝ κ) :
    let b := act (D0⁻¹ * (Gmat T F0 D0 σ02)⁻¹) ℓ
    ∑ i ∈ T, ⟪b, act ((1 - Rmat (F0 i) D0 σ02) * Sig i * (1 - Rmat (F0 i) D0 σ02)ᵀ +
        σ02 • (Wmat (F0 i) D0 σ02 * (Wmat (F0 i) D0 σ02)ᵀ)) b⟫ ≤
      CS * ‖ℓ‖ ^ 2 / (γ * T.card) := by
  intro b
  have hγ := h.γ_pos; have hN := h.Ntr_pos
  obtain ⟨i0, hi0⟩ := h.T_ne
  have hD0s := (h.truth i0 hi0).D0s
  have hDit : (D0⁻¹)ᵀ = D0⁻¹ := by rw [transpose_nonsing_inv, hD0s]
  set Gi := (Gmat T F0 D0 σ02)⁻¹
  -- per unit: ≤ C_Σ bᵀ(I−R)D b = C_Σ (G⁻¹ℓ)ᵀ D⁻¹(I−R) (G⁻¹ℓ)
  have hunit : ∀ i ∈ T, ⟪b, act ((1 - Rmat (F0 i) D0 σ02) * Sig i *
      (1 - Rmat (F0 i) D0 σ02)ᵀ + σ02 • (Wmat (F0 i) D0 σ02 * (Wmat (F0 i) D0 σ02)ᵀ)) b⟫ ≤
      CS * ⟪act Gi ℓ, act (D0⁻¹ * (1 - Rmat (F0 i) D0 σ02)) (act Gi ℓ)⟫ := by
    intro i hi
    have hti := h.truth i hi
    set IR := 1 - Rmat (F0 i) D0 σ02
    set W := Wmat (F0 i) D0 σ02
    have hσ := hti.σ02_pos
    have e1 : ⟪b, act (IR * Sig i * IRᵀ) b⟫ = ⟪act IRᵀ b, act (Sig i) (act IRᵀ b)⟫ := by
      rw [act_mul, act_mul, ← inner_act_transpose IR b]
    have e1' : ⟪b, act (IR * D0 * IRᵀ) b⟫ = ⟪act IRᵀ b, act D0 (act IRᵀ b)⟫ := by
      rw [act_mul, act_mul, ← inner_act_transpose IR b]
    have e2 : ⟪b, act (σ02 • (W * Wᵀ)) b⟫ = σ02 * ‖act Wᵀ b‖ ^ 2 := by
      rw [act_smul, real_inner_smul_right, act_mul, ← inner_act_transpose W b,
        real_inner_self_eq_norm_sq]
    have hvar := varid (F0 i) D0 σ02 hti.D0s hti.D0_unit hti.M0_unit
    have e3 : ⟪b, act (IR * D0 * IRᵀ) b⟫ + σ02 * ‖act Wᵀ b‖ ^ 2 = ⟪b, act (IR * D0) b⟫ := by
      rw [← e2, ← inner_add_right, ← act_add, hvar]
    have e4 : ⟪b, act (IR * D0) b⟫ = ⟪act Gi ℓ, act (D0⁻¹ * IR) (act Gi ℓ)⟫ := by
      simp only [b]
      rw [act_mul D0⁻¹ Gi, act_mul IR D0, act_inv_cancel hti.D0_unit, act_mul D0⁻¹ IR]
      have := inner_act_transpose D0⁻¹ (act Gi ℓ) (act IR (act Gi ℓ))
      rw [hDit] at this
      exact this
    have hS := hSig i hi (act IRᵀ b)
    rw [act_add, inner_add_right, e1, e2]
    have hW0 : 0 ≤ σ02 * ‖act Wᵀ b‖ ^ 2 := by positivity
    calc ⟪act IRᵀ b, act (Sig i) (act IRᵀ b)⟫ + σ02 * ‖act Wᵀ b‖ ^ 2
        ≤ CS * ⟪act IRᵀ b, act D0 (act IRᵀ b)⟫ + CS * (σ02 * ‖act Wᵀ b‖ ^ 2) := by
          nlinarith
      _ = CS * ⟪b, act (IR * D0) b⟫ := by rw [← e1', ← mul_add, e3]
      _ = CS * ⟪act Gi ℓ, act (D0⁻¹ * IR) (act Gi ℓ)⟫ := by rw [e4]
  calc _ ≤ ∑ i ∈ T, CS * ⟪act Gi ℓ, act (D0⁻¹ * (1 - Rmat (F0 i) D0 σ02)) (act Gi ℓ)⟫ :=
        Finset.sum_le_sum hunit
    _ = CS * ⟪act Gi ℓ, act (Gmat T F0 D0 σ02) (act Gi ℓ)⟫ := by
        rw [← Finset.mul_sum]
        congr 1
        unfold Gmat
        rw [← inner_sum]
        congr 1
        simp only [act_def]
        rw [← WithLp.toLp_sum, Matrix.sum_mulVec]
    _ = CS * ⟪act Gi ℓ, ℓ⟫ := by rw [act_inv_cancel h.G0_unit]
    _ ≤ CS * (‖Gi‖ * ‖ℓ‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        calc ⟪act Gi ℓ, ℓ⟫ ≤ ‖act Gi ℓ‖ * ‖ℓ‖ := real_inner_le_norm _ _
          _ ≤ (‖Gi‖ * ‖ℓ‖) * ‖ℓ‖ := by gcongr; exact norm_act_le _ _
          _ = ‖Gi‖ * ‖ℓ‖ ^ 2 := by ring
    _ ≤ CS * ((1 / (γ * T.card)) * ‖ℓ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.norm_G0inv (sq_nonneg _))
          (by linarith)
    _ = CS * ‖ℓ‖ ^ 2 / (γ * T.card) := by field_simp

end PooledSetting

/-- h_N²/N_tr ≤ w_N (Cauchy–Schwarz and m_i ≥ 1), for s ⊆ T. -/
theorem hN_sq_le {ι : Type*} {s T : Finset ι} (hsT : s ⊆ T) (n m : ι → ℝ) (hsne : s.Nonempty)
    (hn : ∀ i ∈ s, 1 ≤ n i) (hm : ∀ i ∈ s, 1 ≤ m i) :
    hN s n m ^ 2 / T.card ≤ wN s n m := by
  have hO := Osz_pos hsne hn
  have hT : (0 : ℝ) < T.card := by
    exact_mod_cast (hsne.mono hsT).card_pos
  have hcs : (∑ i ∈ s, n i / m i) ^ 2 ≤ (∑ i ∈ s, n i ^ 2 / m i) * ∑ i ∈ s, 1 / m i := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => n i / Real.sqrt (m i))
      (fun i => 1 / Real.sqrt (m i))
    convert this using 2
    · apply Finset.sum_congr rfl; intro i hi
      have := hm i hi
      have hs := Real.sqrt_pos.mpr (by linarith : (0:ℝ) < m i)
      field_simp; rw [Real.sq_sqrt (by linarith)]
    · apply Finset.sum_congr rfl; intro i hi
      have := hm i hi
      rw [div_pow, Real.sq_sqrt (by linarith)]
    · apply Finset.sum_congr rfl; intro i hi
      have := hm i hi
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have hsum : ∑ i ∈ s, 1 / m i ≤ T.card := by
    calc ∑ i ∈ s, 1 / m i ≤ ∑ _i ∈ s, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro i hi
          rw [div_le_one (by linarith [hm i hi])]; exact hm i hi
      _ = s.card := by simp
      _ ≤ T.card := by exact_mod_cast Finset.card_le_card hsT
  have hw0 : 0 ≤ ∑ i ∈ s, n i ^ 2 / m i :=
    Finset.sum_nonneg fun i hi => by have := hm i hi; positivity
  unfold hN wN
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ i ∈ s, n i / m i) ^ 2 * Osz s n ^ 2
      ≤ ((∑ i ∈ s, n i ^ 2 / m i) * T.card) * Osz s n ^ 2 := by
        gcongr
        exact hcs.trans (mul_le_mul_of_nonneg_left hsum hw0)
    _ = (∑ i ∈ s, n i ^ 2 / m i) * (Osz s n ^ 2 * T.card) := by ring

end Pooled

end GscFpca
