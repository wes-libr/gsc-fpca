/-
Operator-norm and quadratic-form facts used in Appendix C.

All matrix norms are L2 operator norms (`Matrix.Norms.L2Operator`), as in the paper
("Norms of matrices are operator norms"). Vectors live in `EuclideanSpace ℝ n`.
A lower eigenvalue bound λ_min(M) ≥ c is expressed as the quadratic-form inequality
`∀ v, c‖v‖² ≤ ⟪v, M v⟫`, which is equivalent for symmetric M.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

/-- A matrix acting on a Euclidean vector: `act A v = A v`. -/
noncomputable def act (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  toLp 2 (A *ᵥ ofLp v)

lemma act_def (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : act A v = toLp 2 (A *ᵥ ofLp v) := rfl

lemma norm_act_le (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖act A v‖ ≤ ‖A‖ * ‖v‖ :=
  (toEuclideanLin (n := n) (m := m) (𝕜 := ℝ) |>.trans LinearMap.toContinuousLinearMap A).le_opNorm v

lemma opNorm_le_of {A : Matrix m n ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : EuclideanSpace ℝ n, ‖act A v‖ ≤ K * ‖v‖) : ‖A‖ ≤ K := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hK h

lemma act_mul (A : Matrix m n ℝ) (B : Matrix n p ℝ) (v : EuclideanSpace ℝ p) :
    act (A * B) v = act A (act B v) := by
  simp [act_def, mulVec_mulVec]

lemma act_add (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    act (A + B) v = act A v + act B v := by
  simp [act_def, add_mulVec]

lemma act_sub (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    act (A - B) v = act A v - act B v := by
  simp [act_def, sub_mulVec]

lemma act_vsub (A : Matrix m n ℝ) (v w : EuclideanSpace ℝ n) :
    act A (v - w) = act A v - act A w := by
  simp [act_def, mulVec_sub]

lemma act_one (v : EuclideanSpace ℝ n) : act (1 : Matrix n n ℝ) v = v := by
  simp [act_def]

lemma inner_act_transpose (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    ⟪act Aᵀ v, w⟫ = ⟪v, act A w⟫ := by
  simp only [act_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [mulVec_transpose, dotProduct_comm (A *ᵥ ofLp w), dotProduct_mulVec, dotProduct_comm]

lemma norm_transpose (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  have := l2_opNorm_conjTranspose (𝕜 := ℝ) A
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- |⟪v, A v⟫| ≤ ‖A‖ ‖v‖². -/
lemma abs_quad_le (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    |⟪v, act A v⟫| ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc |⟪v, act A v⟫| ≤ ‖v‖ * ‖act A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := by gcongr; exact norm_act_le A v
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

/-- |aᵀ b| ≤ ‖a‖ ‖b‖ (Cauchy–Schwarz), stated for the real inner product. -/
lemma abs_inner_le (a b : EuclideanSpace ℝ n) : |⟪a, b⟫| ≤ ‖a‖ * ‖b‖ :=
  abs_real_inner_le_norm a b

/-- A quadratic-form lower bound with c > 0 makes M invertible. -/
lemma isUnit_det_of_quad {M : Matrix n n ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ v : EuclideanSpace ℝ n, c * ‖v‖ ^ 2 ≤ ⟪v, act M v⟫) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have := hq (toLp 2 (x - y))
  rw [act_def, ofLp_toLp, h0] at this
  simp only [toLp_zero, inner_zero_right] at this
  have hn : ‖(toLp 2 (x - y) : EuclideanSpace ℝ n)‖ = 0 := by
    have h2 : ‖(toLp 2 (x - y) : EuclideanSpace ℝ n)‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖(toLp 2 (x - y) : EuclideanSpace ℝ n)‖]
    nlinarith [norm_nonneg (toLp 2 (x - y) : EuclideanSpace ℝ n)]
  rw [norm_eq_zero] at hn
  have : x - y = 0 := by simpa using congrArg ofLp hn
  exact sub_eq_zero.mp this

lemma act_inv_cancel {M : Matrix n n ℝ} (hM : IsUnit M.det) (y : EuclideanSpace ℝ n) :
    act M (act M⁻¹ y) = y := by
  rw [← act_mul, mul_nonsing_inv _ hM, act_one]

/-- (S1) λ_min(M) ≥ c > 0  ⇒  ‖M⁻¹‖ ≤ 1/c. -/
theorem norm_inv_le_of_quad {M : Matrix n n ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ v : EuclideanSpace ℝ n, c * ‖v‖ ^ 2 ≤ ⟪v, act M v⟫) : ‖M⁻¹‖ ≤ 1 / c := by
  have hM := isUnit_det_of_quad hc hq
  apply opNorm_le_of (by positivity)
  intro y
  set x := act M⁻¹ y
  have hx : act M x = y := act_inv_cancel hM y
  have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    calc c * ‖x‖ ^ 2 ≤ ⟪x, act M x⟫ := hq x
      _ = ⟪x, y⟫ := by rw [hx]
      _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  rcases (norm_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    nlinarith

/-- (S2) If M = FᵀF + Λ with Λ ⪰ 0 and M symmetric invertible, then ‖F M⁻¹‖² ≤ ‖M⁻¹‖ and
‖M⁻¹ Fᵀ‖² ≤ ‖M⁻¹‖  (the paper: F ᵀF ⪯ M gives M⁻¹FᵀFM⁻¹ ⪯ M⁻¹). -/
theorem norm_W_sq_le (F : Matrix p n ℝ) (Λ : Matrix n n ℝ)
    (hΛ : ∀ v : EuclideanSpace ℝ n, 0 ≤ ⟪v, act Λ v⟫)
    (hM : IsUnit (Fᵀ * F + Λ).det) (hMs : (Fᵀ * F + Λ)ᵀ = Fᵀ * F + Λ) :
    ‖(Fᵀ * F + Λ)⁻¹ * Fᵀ‖ ^ 2 ≤ ‖(Fᵀ * F + Λ)⁻¹‖ := by
  set M := Fᵀ * F + Λ with hMdef
  -- first bound ‖F M⁻¹‖ ≤ √‖M⁻¹‖
  have hb : ‖F * M⁻¹‖ ≤ Real.sqrt ‖M⁻¹‖ := by
    apply opNorm_le_of (Real.sqrt_nonneg _)
    intro y
    set x := act M⁻¹ y
    have hx : act M x = y := act_inv_cancel hM y
    have key : ‖act F x‖ ^ 2 ≤ ‖M⁻¹‖ * ‖y‖ ^ 2 := by
      calc ‖act F x‖ ^ 2 = ⟪act F x, act F x⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, act (Fᵀ * F) x⟫ := by
            have := inner_act_transpose Fᵀ x (act F x)
            rw [transpose_transpose] at this
            rw [act_mul]; exact this
        _ ≤ ⟪x, act (Fᵀ * F) x⟫ + ⟪x, act Λ x⟫ := by linarith [hΛ x]
        _ = ⟪x, act M x⟫ := by rw [hMdef, act_add, inner_add_right]
        _ = ⟪x, y⟫ := by rw [hx]
        _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        _ ≤ (‖M⁻¹‖ * ‖y‖) * ‖y‖ := by gcongr; exact norm_act_le _ _
        _ = ‖M⁻¹‖ * ‖y‖ ^ 2 := by ring
    rw [act_mul]
    have hs : ‖act F x‖ ≤ Real.sqrt (‖M⁻¹‖ * ‖y‖ ^ 2) := Real.le_sqrt_of_sq_le key
    rwa [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
  have ht : (F * M⁻¹)ᵀ = M⁻¹ * Fᵀ := by
    rw [transpose_mul, transpose_nonsing_inv, hMs]
  rw [← ht, norm_transpose]
  calc ‖F * M⁻¹‖ ^ 2 ≤ (Real.sqrt ‖M⁻¹‖) ^ 2 := by gcongr
    _ = ‖M⁻¹‖ := Real.sq_sqrt (norm_nonneg _)

/-- (S3) Weyl-type lower bound: λ_min(M) ≥ λ_min(M⁰) − ‖M − M⁰‖. -/
theorem quad_perturb {M M0 : Matrix n n ℝ} {c δ : ℝ}
    (hq : ∀ v : EuclideanSpace ℝ n, c * ‖v‖ ^ 2 ≤ ⟪v, act M0 v⟫) (hd : ‖M - M0‖ ≤ δ) :
    ∀ v : EuclideanSpace ℝ n, (c - δ) * ‖v‖ ^ 2 ≤ ⟪v, act M v⟫ := by
  intro v
  have h1 := abs_quad_le (M - M0) v
  have h2 : ⟪v, act (M - M0) v⟫ = ⟪v, act M v⟫ - ⟪v, act M0 v⟫ := by
    rw [act_sub, inner_sub_right]
  have h3 : ‖M - M0‖ * ‖v‖ ^ 2 ≤ δ * ‖v‖ ^ 2 := by gcongr
  rw [h2] at h1
  have := (abs_le.mp h1).1
  nlinarith [hq v]

/-- (S4) Row bound ⇒ operator norm bound: if every row of F has norm ≤ b, then ‖F‖ ≤ √|P| b.
This gives ‖F⁰‖ ≤ √m f̄ and ‖F − F⁰‖ ≤ √m r in the paper. -/
theorem norm_le_of_rows (F : Matrix p n ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hrow : ∀ j, ‖(toLp 2 (F j) : EuclideanSpace ℝ n)‖ ≤ b) :
    ‖F‖ ≤ Real.sqrt (Fintype.card p) * b := by
  apply opNorm_le_of (by positivity)
  intro v
  have key : ‖act F v‖ ^ 2 ≤ (Fintype.card p * b ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hj : ∀ j, (act F v j) ^ 2 ≤ b ^ 2 * ‖v‖ ^ 2 := by
      intro j
      have hcs : |(act F v) j| ≤ ‖(toLp 2 (F j) : EuclideanSpace ℝ n)‖ * ‖v‖ := by
        have : (act F v) j = ⟪(toLp 2 (F j) : EuclideanSpace ℝ n), v⟫ := by
          simp [act_def, EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct_comm]
        rw [this]; exact abs_real_inner_le_norm _ _
      have h0 : |(act F v) j| ≤ b * ‖v‖ := by
        calc |(act F v) j| ≤ ‖(toLp 2 (F j) : EuclideanSpace ℝ n)‖ * ‖v‖ := hcs
          _ ≤ b * ‖v‖ := by gcongr; exact hrow j
      have := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
      nlinarith [this]
    calc ∑ j, (act F v j) ^ 2 ≤ ∑ _j : p, b ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum (fun j _ => hj j)
      _ = (Fintype.card p * b ^ 2) * ‖v‖ ^ 2 := by simp; ring
  have hs := Real.le_sqrt_of_sq_le key
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hb,
    Real.sqrt_sq (norm_nonneg _)] at hs

/-- Entrywise bound for a vector ⇒ Euclidean norm bound: |e_j| ≤ r for all j ⇒ ‖e‖ ≤ √|P| r. -/
theorem norm_le_of_coords (e : EuclideanSpace ℝ p) {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ j, |e j| ≤ r) : ‖e‖ ≤ Real.sqrt (Fintype.card p) * r := by
  have key : ‖e‖ ^ 2 ≤ Fintype.card p * r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j, (e j) ^ 2 ≤ ∑ _j : p, r ^ 2 := by
          apply Finset.sum_le_sum; intro j _
          have := he j
          have := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
          linarith
      _ = Fintype.card p * r ^ 2 := by simp
  have hs := Real.le_sqrt_of_sq_le key
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hr] at hs

end GscFpca
