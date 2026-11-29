/-
GSC-FPCA, Appendix C, Lemma "Stability (ν)": the alignment step.

"By Lemma Invariance (ν) we may take sup_t ‖f(t) − f⁰(t)‖ < r and ‖D − D⁰‖ < r."
If some invertible H aligns (f, D) with (f⁰, D⁰) to within r at every pre-treatment time of
every treated unit and at the time t (this is what d(η,η⁰) < r provides, by the infimum
argument of `exists_align`), the bound of `stability_nu` holds for the ORIGINAL (f, D).
-/
import GscFpca.NuLipschitz
import GscFpca.Alignment

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {P : ι → Type*} [∀ i, Fintype (P i)]
  [∀ i, DecidableEq (P i)] [∀ i, Nonempty (P i)]

/-- The act-form ν-predictor equals the dot-product form of `NuAlgebra`. -/
lemma pred_nu_act_eq (T : Finset ι) (F : ∀ i, Matrix (P i) κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ)
    (u : ∀ i, EuclideanSpace ℝ (P i)) (k : ι) (φ : EuclideanSpace ℝ κ) :
    ⟪φ, act (((F k)ᵀ * F k + σ2 • D⁻¹)⁻¹ * (F k)ᵀ) (u k) + act (Rmat (F k) D σ2)
      (act (Gmat T F D σ2)⁻¹ (∑ i ∈ T, act D⁻¹ (act (((F i)ᵀ * F i + σ2 • D⁻¹)⁻¹ * (F i)ᵀ)
        (u i))))⟫ =
      ofLp φ ⬝ᵥ (avec (F k) D σ2 (ofLp (u k)) +
        Rmat (F k) D σ2 *ᵥ nuhat T F D σ2 (fun i => ofLp (u i))) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  congr 1
  simp only [act_def, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_sum, avec, Mmat, nuhat,
    chivec, mulVec_mulVec]

/-- **Stability (ν) for the original representative.** -/
theorem stability_nu_dist {T : Finset ι} {F F0 : ∀ i, Matrix (P i) κ ℝ} {D D0 H : Matrix κ κ ℝ}
    {σ2 σ02 fbar dmin kap γ r : ℝ} (hH : IsUnit H.det) (hDs : Dᵀ = D)
    (hS : ∀ i ∈ T, StabSetting (F i * H⁻¹) (F0 i) (H * D * Hᵀ) D0 σ2 σ02 fbar dmin kap r)
    (hpool : PooledSetting T F0 D0 σ02 fbar dmin kap γ)
    (hrG : r ≤ γ / (2 * CG fbar dmin σ02 kap))
    (α : ι → EuclideanSpace ℝ κ) (ε e : ∀ i, EuclideanSpace ℝ (P i))
    (he : ∀ i ∈ T, ∀ j, |e i j| ≤ r)
    (k : ι) (hk : k ∈ T) (φ φ0 : EuclideanSpace ℝ κ) (gd : ℝ)
    (hφ : ‖act (H⁻¹)ᵀ φ - φ0‖ ≤ r) (hφ0 : ‖φ0‖ ≤ fbar) (hgd : |gd| ≤ r) :
    let u := fun i => act (F0 i) (α i) + ε i - e i
    let u0 := fun i => act (F0 i) (α i) + ε i
    let a := fun i => act (((F i)ᵀ * F i + σ2 • D⁻¹)⁻¹ * (F i)ᵀ) (u i)
    let a0 := fun i => act (((F0 i)ᵀ * F0 i + σ02 • D0⁻¹)⁻¹ * (F0 i)ᵀ) (u0 i)
    let ζ := fun i => 1 + ‖α i‖ + ‖ε i‖ / Real.sqrt (Fintype.card (P i))
    |gd + ⟪φ, a k + act (Rmat (F k) D σ2) (act (Gmat T F D σ2)⁻¹ (∑ i ∈ T, act D⁻¹ (a i)))⟫ -
        ⟪φ0, a0 k + act (Rmat (F0 k) D0 σ02)
          (act (Gmat T F0 D0 σ02)⁻¹ (∑ i ∈ T, act D0⁻¹ (a0 i)))⟫| ≤
      CLnu fbar dmin σ02 kap γ * r * (ζ k + (∑ i ∈ T, ζ i) / T.card / Fintype.card (P k)) := by
  intro u u0 a a0 ζ
  set F' := fun i => F i * H⁻¹
  set D' := H * D * Hᵀ
  set a' := fun i => act (((F' i)ᵀ * F' i + σ2 • D'⁻¹)⁻¹ * (F' i)ᵀ) (u i)
  have key := stability_nu (F := F') (D := D') hS hpool hrG α ε e he k hk (act (H⁻¹)ᵀ φ) φ0 gd
    hφ hφ0 hgd a' a0 ζ (act (Gmat T F' D' σ2)⁻¹ (∑ i ∈ T, act D'⁻¹ (a' i)))
    (act (Gmat T F0 D0 σ02)⁻¹ (∑ i ∈ T, act D0⁻¹ (a0 i))) (fun i => rfl) (fun i => rfl)
    (fun i => rfl) rfl rfl
  -- the aligned predictor equals the original one (Lemma Invariance (ν))
  obtain ⟨i0, hi0⟩ := hpool.T_ne
  have hD'u : IsUnit D'.det := (hS i0 hi0).D_unit
  have hDu : IsUnit D.det := by
    have h1 := hD'u
    simp only [D', det_mul, det_transpose] at h1
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h1).1).2
  have hG'u : IsUnit (Gmat T F' D' σ2).det := (G_bounds hS hpool hrG).2.1
  have hGu : IsUnit (Gmat T F D σ2).det := by
    have h1 := hG'u
    rw [show Gmat T F' D' σ2 = (H⁻¹)ᵀ * Gmat T F D σ2 * H⁻¹ from
      Gmat_reparam T F D σ2 H hH hDu] at h1
    simp only [det_mul] at h1
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h1).1).2
  have hinv := predictor_nu_invariant T F D σ2 (fun i => ofLp (u i)) H hH hDu hGu k (ofLp φ)
  have e1 : ⟪act (H⁻¹)ᵀ φ, a' k + act (Rmat (F' k) D' σ2)
      (act (Gmat T F' D' σ2)⁻¹ (∑ i ∈ T, act D'⁻¹ (a' i)))⟫ =
      ⟪φ, a k + act (Rmat (F k) D σ2) (act (Gmat T F D σ2)⁻¹ (∑ i ∈ T, act D⁻¹ (a i)))⟫ := by
    rw [pred_nu_act_eq T F' D' σ2 u k, pred_nu_act_eq T F D σ2 u k]
    simpa [act_def] using hinv
  rw [e1] at key
  exact key

end GscFpca
