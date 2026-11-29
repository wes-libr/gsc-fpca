/-
GSC-FPCA, Appendix C: exact matrix algebra.

* Lemma "Invariance" (lem:invariance): the predictor f(t)ᵀ a_i and the variance c_iᵀ Ω_i c_i
  are unchanged by (f, D) ↦ (H⁻ᵀ f, H D Hᵀ) for invertible H.
* Identity (eq:identity) of Lemma "Oracle expansion":  σ₀² W Wᵀ + R D⁰ Rᵀ = Ω(η⁰) = σ₀² M⁻¹.
* The step a(η⁰) = α − Rα + W ε^pre used in the oracle expansion.

Notation: F is the m_i × k matrix with rows f(t_ij)ᵀ (pre-treatment), Λ = σ² D⁻¹,
M = FᵀF + Λ, a = M⁻¹ Fᵀ u, Ω = σ² M⁻¹, W = M⁻¹ Fᵀ, R = M⁻¹ Λ.
We work over ℝ with an arbitrary finite index type `κ` for the k components and `P` for
the pre-treatment observations of one unit.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix

namespace GscFpca

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P]

/-- M(η) = FᵀF + σ² D⁻¹. -/
noncomputable def Mmat (F : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ) : Matrix κ κ ℝ :=
  Fᵀ * F + σ2 • D⁻¹

/-- a(η) = M⁻¹ Fᵀ u. -/
noncomputable def avec (F : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ) (u : P → ℝ) : κ → ℝ :=
  ((Mmat F D σ2)⁻¹ * Fᵀ) *ᵥ u

/-- Ω(η) = σ² M⁻¹. -/
noncomputable def Omega (F : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ) : Matrix κ κ ℝ :=
  σ2 • (Mmat F D σ2)⁻¹

section Invariance

variable (F : Matrix P κ ℝ) (D H : Matrix κ κ ℝ) (σ2 : ℝ)

/-- Under (f, D) ↦ (H⁻ᵀ f, H D Hᵀ), the design matrix (rows f(t)ᵀ) becomes F H⁻¹ and
M becomes H⁻ᵀ M H⁻¹. -/
lemma Mmat_reparam (hH : IsUnit H.det) (hD : IsUnit D.det) :
    Mmat (F * H⁻¹) (H * D * Hᵀ) σ2 = (H⁻¹)ᵀ * Mmat F D σ2 * H⁻¹ := by
  unfold Mmat
  have hHt : IsUnit Hᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv]
  simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- Invariance of the predictor: f'(t)ᵀ a(η') = f(t)ᵀ a(η), where f'(t) = H⁻ᵀ f(t). -/
theorem predictor_invariant (hH : IsUnit H.det) (hD : IsUnit D.det) (φ : κ → ℝ) (u : P → ℝ) :
    ((H⁻¹)ᵀ *ᵥ φ) ⬝ᵥ avec (F * H⁻¹) (H * D * Hᵀ) σ2 u = φ ⬝ᵥ avec F D σ2 u := by
  unfold avec
  rw [Mmat_reparam F D H σ2 hH hD]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv H hH,
    ← transpose_nonsing_inv, nonsing_inv_nonsing_inv H hH]
  -- (H⁻ᵀ φ) ⬝ (H M⁻¹ Hᵀ (F H⁻¹)ᵀ u) = φ ⬝ (M⁻¹ Fᵀ u)
  rw [dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, ← dotProduct_mulVec]
  congr 2
  simp only [transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Hᵀ, ← transpose_mul, nonsing_inv_mul H hH, transpose_one,
    Matrix.one_mul, ← Matrix.mul_assoc (H⁻¹) H, nonsing_inv_mul H hH, Matrix.one_mul]

/-- Invariance of the variance: c'ᵀ Ω(η') c' = cᵀ Ω(η) c, where c' = H⁻ᵀ c. -/
theorem variance_invariant (hH : IsUnit H.det) (hD : IsUnit D.det) (c : κ → ℝ) :
    ((H⁻¹)ᵀ *ᵥ c) ⬝ᵥ (Omega (F * H⁻¹) (H * D * Hᵀ) σ2 *ᵥ ((H⁻¹)ᵀ *ᵥ c)) =
      c ⬝ᵥ (Omega F D σ2 *ᵥ c) := by
  unfold Omega
  rw [Mmat_reparam F D H σ2 hH hD]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv H hH,
    ← transpose_nonsing_inv, nonsing_inv_nonsing_inv H hH]
  rw [mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, ← dotProduct_mulVec]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← transpose_mul, nonsing_inv_mul H hH, transpose_one, Matrix.mul_one,
    ← Matrix.mul_assoc (H⁻¹) H, nonsing_inv_mul H hH, Matrix.one_mul]

end Invariance

section Oracle

variable (F : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ)

/-- W = M⁻¹ Fᵀ. -/
noncomputable def Wmat : Matrix κ P ℝ := (Mmat F D σ2)⁻¹ * Fᵀ
/-- R = M⁻¹ Λ, Λ = σ² D⁻¹. -/
noncomputable def Rmat : Matrix κ κ ℝ := (Mmat F D σ2)⁻¹ * (σ2 • D⁻¹)

lemma Mmat_symm (hDs : Dᵀ = D) : (Mmat F D σ2)ᵀ = Mmat F D σ2 := by
  unfold Mmat
  rw [transpose_add, transpose_mul, transpose_transpose, transpose_smul,
    transpose_nonsing_inv, hDs]

/-- a(η⁰) = α − Rα + W ε^pre when u = Fα + ε^pre (proof of the oracle expansion). -/
theorem avec_truth (hM : IsUnit (Mmat F D σ2).det) (α : κ → ℝ) (ε : P → ℝ) :
    avec F D σ2 (F *ᵥ α + ε) = α - Rmat F D σ2 *ᵥ α + Wmat F D σ2 *ᵥ ε := by
  unfold avec Rmat Wmat
  rw [mulVec_add, mulVec_mulVec]
  have h : (Mmat F D σ2)⁻¹ * Fᵀ * F = 1 - (Mmat F D σ2)⁻¹ * (σ2 • D⁻¹) := by
    have hM' : (Mmat F D σ2)⁻¹ * Mmat F D σ2 = 1 := nonsing_inv_mul _ hM
    unfold Mmat at hM' ⊢
    rw [Matrix.mul_add] at hM'
    rw [Matrix.mul_assoc, eq_sub_iff_add_eq, hM']
  rw [h, sub_mulVec, one_mulVec]

/-- Identity (eq:identity): σ² W Wᵀ + R D Rᵀ = σ² M⁻¹ = Ω(η), for symmetric invertible D. -/
theorem oracle_identity (hDs : Dᵀ = D) (hD : IsUnit D.det) (hM : IsUnit (Mmat F D σ2).det) :
    σ2 • (Wmat F D σ2 * (Wmat F D σ2)ᵀ) + Rmat F D σ2 * D * (Rmat F D σ2)ᵀ =
      Omega F D σ2 := by
  unfold Wmat Rmat Omega
  set M := Mmat F D σ2 with hMdef
  have hMs : Mᵀ = M := Mmat_symm F D σ2 hDs
  have hMit : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hMs]
  have hDit : (D⁻¹)ᵀ = D⁻¹ := by rw [transpose_nonsing_inv, hDs]
  have hMinv : M⁻¹ * M = 1 := nonsing_inv_mul _ hM
  have hMinv' : M * M⁻¹ = 1 := mul_nonsing_inv _ hM
  have hDD : D⁻¹ * D = 1 := nonsing_inv_mul _ hD
  -- R D Rᵀ = σ² M⁻¹ Λ M⁻¹ since Λ D Λ = σ² Λ
  have e1 : M⁻¹ * (σ2 • D⁻¹) * D * (M⁻¹ * (σ2 • D⁻¹))ᵀ =
      σ2 • (M⁻¹ * (σ2 • D⁻¹) * M⁻¹) := by
    rw [transpose_mul, transpose_smul, hDit, hMit]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]
    rw [← Matrix.mul_assoc D⁻¹ D, hDD, Matrix.one_mul]
  have e2 : M⁻¹ * Fᵀ * (M⁻¹ * Fᵀ)ᵀ = M⁻¹ * (Fᵀ * F) * M⁻¹ := by
    rw [transpose_mul, transpose_transpose, hMit]; simp only [Matrix.mul_assoc]
  rw [e1, e2, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add]
  have : Fᵀ * F + σ2 • D⁻¹ = M := by rw [hMdef]; rfl
  rw [this, hMinv, Matrix.one_mul]

end Oracle

section Expansion

/-!
Averaging over the window O (Lemma "Oracle expansion"):
  Ã⁰ − θ†_N = B_N − T_{2N} + T_{3N},   Ã⁰ − θ_N = B_N + ε̄_N − T_{2N} + T_{3N}.
Unit `i ∈ s` has post-treatment observations `O i`; `φ i j = f⁰(t_ij)`.
`x i` stands for W_i ε_i^pre, and the per-unit identity α_i − a_i(η⁰) = R_i α_i − W_i ε_i^pre
is `avec_truth` above.
-/

variable {ι J : Type*} (s : Finset ι) (O : ι → Finset J)
  (Y g δ ε : ι → J → ℝ) (φ : ι → J → κ → ℝ) (α a ν x : ι → κ → ℝ) (R : ι → Matrix κ κ ℝ)

/-- |O| = Σ_i |O_i|. -/
def Ocard : ℝ := ∑ i ∈ s, ((O i).card : ℝ)
/-- c_i = Σ_{j ∈ O_i} f⁰(t_ij). -/
def cvec (i : ι) : κ → ℝ := ∑ j ∈ O i, φ i j

theorem oracle_expansion
    (hY : ∀ i ∈ s, ∀ j ∈ O i, Y i j = g i j + φ i j ⬝ᵥ α i + δ i j + ε i j)
    (ha : ∀ i ∈ s, α i - a i = R i *ᵥ α i - x i) :
    let Atil := (∑ i ∈ s, ∑ j ∈ O i, (Y i j - (g i j + φ i j ⬝ᵥ a i))) / Ocard s O
    let θ := (∑ i ∈ s, ∑ j ∈ O i, δ i j) / Ocard s O
    let εbar := (∑ i ∈ s, ∑ j ∈ O i, ε i j) / Ocard s O
    let B := (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ ν i)) / Ocard s O
    let T2 := (∑ i ∈ s, cvec O φ i ⬝ᵥ x i) / Ocard s O
    let T3 := (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (α i - ν i))) / Ocard s O
    Atil - (θ + εbar) = B - T2 + T3 ∧ Atil - θ = B + εbar - T2 + T3 := by
  intro Atil θ εbar B T2 T3
  have key : ∑ i ∈ s, ∑ j ∈ O i, (Y i j - (g i j + φ i j ⬝ᵥ a i)) =
      (∑ i ∈ s, ∑ j ∈ O i, δ i j) + (∑ i ∈ s, ∑ j ∈ O i, ε i j) +
      (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ ν i)) - (∑ i ∈ s, cvec O φ i ⬝ᵥ x i) +
      (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (α i - ν i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hai := ha i hi
    -- per unit: Σ_j (Y − ŷ) = Σ δ + Σ ε + c_iᵀ (α_i − a_i)
    have h1 : ∑ j ∈ O i, (Y i j - (g i j + φ i j ⬝ᵥ a i)) =
        ∑ j ∈ O i, δ i j + ∑ j ∈ O i, ε i j + cvec O φ i ⬝ᵥ (α i - a i) := by
      unfold cvec
      rw [sum_dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hY i hi j hj, dotProduct_sub]
      ring
    rw [h1, hai, mulVec_sub, dotProduct_sub, dotProduct_sub]
    ring
  have hsplit : Atil = θ + εbar + B - T2 + T3 := by
    simp only [Atil, θ, εbar, B, T2, T3]
    rw [key]
    ring
  constructor <;> rw [hsplit] <;> ring

end Expansion

end GscFpca
