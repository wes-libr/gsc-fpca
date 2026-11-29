/-
GSC-FPCA, Appendix C, Section "A separate prior mean for treated scores": exact algebra.

Notation (unit i ∈ T, all treated units): M_i = F_iᵀF_i + σ²D⁻¹, a_i = M_i⁻¹F_iᵀu_i,
R_i = M_i⁻¹σ²D⁻¹, W_i = M_i⁻¹F_iᵀ;
  G = Σ_{i∈T} D⁻¹(I − R_i),  χ = Σ_{i∈T} D⁻¹a_i,  ν̂ = G⁻¹χ,
  ŷ_i^ν(t) = g_i(t) + f(t)ᵀ(a_i + R_iν̂),  ℓ = |O|⁻¹ Σ_i R_iᵀc_i.

* `W_mul_F`            W_iF_i = I − R_i.
* `varid`              (eq:varid)  (I−R)D(I−R)ᵀ + σ²WWᵀ = (I−R)D.
* `woodbury`           D⁻¹W = Fᵀ V⁻¹ with V = FDFᵀ + σ²I  (so D⁻¹(I−R) = FᵀV⁻¹F, D⁻¹a = FᵀV⁻¹u).
* `invariance_nu`      Lemma Invariance (ν): R ↦ HRH⁻¹, G ↦ H⁻ᵀGH⁻¹, χ ↦ H⁻ᵀχ, ν̂ ↦ Hν̂, ℓ ↦ H⁻ᵀℓ;
                       the predictor f(t)ᵀ(a_i + R_iν̂) and ℓᵀG⁻¹ℓ are unchanged.
* `nuhat_truth`        (eq:nuhat)  ν̂⁰ − ν* = G⁻¹ Σ D⁻¹{(I−R_i)(α_i−ν_i) + W_iε_i}.
* `oracle_expansion_nu` Ã^{ν,0} − θ† = B^ν − T₂ + T₃ − T₄ and Ã^{ν,0} − θ = B^ν + ε̄ − T₂ + T₃ − T₄.
-/
import GscFpca.Algebra

open Matrix

namespace GscFpca

section Unit

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P]
variable (F : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ)

/-- W F = I − R. -/
lemma W_mul_F (hM : IsUnit (Mmat F D σ2).det) : Wmat F D σ2 * F = 1 - Rmat F D σ2 := by
  unfold Wmat Rmat
  have hM' : (Mmat F D σ2)⁻¹ * Mmat F D σ2 = 1 := nonsing_inv_mul _ hM
  unfold Mmat at hM' ⊢
  rw [Matrix.mul_add] at hM'
  rw [Matrix.mul_assoc, eq_sub_iff_add_eq, hM']

/-- (eq:varid): (I − R) D (I − R)ᵀ + σ² W Wᵀ = (I − R) D, for symmetric invertible D. -/
theorem varid (hDs : Dᵀ = D) (hD : IsUnit D.det) (hM : IsUnit (Mmat F D σ2).det) :
    (1 - Rmat F D σ2) * D * (1 - Rmat F D σ2)ᵀ + σ2 • (Wmat F D σ2 * (Wmat F D σ2)ᵀ) =
      (1 - Rmat F D σ2) * D := by
  have hMs : (Mmat F D σ2)ᵀ = Mmat F D σ2 := Mmat_symm F D σ2 hDs
  have hMit : ((Mmat F D σ2)⁻¹)ᵀ = (Mmat F D σ2)⁻¹ := by rw [transpose_nonsing_inv, hMs]
  have hIR : 1 - Rmat F D σ2 = (Mmat F D σ2)⁻¹ * (Fᵀ * F) := by
    rw [← W_mul_F F D σ2 hM]; unfold Wmat; rw [Matrix.mul_assoc]
  have hIRt : (1 - Rmat F D σ2)ᵀ = Fᵀ * F * (Mmat F D σ2)⁻¹ := by
    rw [hIR, transpose_mul, hMit, transpose_mul, transpose_transpose]
  have hW : Wmat F D σ2 * (Wmat F D σ2)ᵀ = (Mmat F D σ2)⁻¹ * (Fᵀ * F) * (Mmat F D σ2)⁻¹ := by
    unfold Wmat; rw [transpose_mul, transpose_transpose, hMit]; simp only [Matrix.mul_assoc]
  rw [hIRt, hW, hIR]
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv _ hD
  have hMM : Mmat F D σ2 * (Mmat F D σ2)⁻¹ = 1 := mul_nonsing_inv _ hM
  set Mi := (Mmat F D σ2)⁻¹
  set A := Mi * (Fᵀ * F)
  have hMexp : Mmat F D σ2 = Fᵀ * F + σ2 • D⁻¹ := rfl
  calc A * D * (Fᵀ * F * Mi) + σ2 • (A * Mi)
      = A * D * (Fᵀ * F * Mi) + σ2 • (A * (D * D⁻¹) * Mi) := by rw [hDD, Matrix.mul_one]
    _ = A * D * ((Fᵀ * F + σ2 • D⁻¹) * Mi) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
    _ = A * D * (Mmat F D σ2 * Mi) := by rw [← hMexp]
    _ = A * D := by rw [hMM, Matrix.mul_one]

/-- Woodbury: D⁻¹ W = Fᵀ V⁻¹, V = F D Fᵀ + σ² I. Hence D⁻¹(I − R) = FᵀV⁻¹F and D⁻¹a = FᵀV⁻¹u:
G is the GLS information and ν̂ the GLS estimate of ν under u_i ~ N(F_iν, V_i). -/
theorem woodbury (hD : IsUnit D.det) (hM : IsUnit (Mmat F D σ2).det)
    (hV : IsUnit (F * D * Fᵀ + σ2 • (1 : Matrix P P ℝ)).det) :
    D⁻¹ * Wmat F D σ2 = Fᵀ * (F * D * Fᵀ + σ2 • (1 : Matrix P P ℝ))⁻¹ := by
  set V := F * D * Fᵀ + σ2 • (1 : Matrix P P ℝ)
  set M := Mmat F D σ2 with hMdef
  -- Fᵀ V = M D Fᵀ
  have h1 : Fᵀ * V = M * D * Fᵀ := by
    rw [hMdef]; unfold Mmat
    simp only [V, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc, nonsing_inv_mul _ hD, Matrix.one_mul]
  -- D⁻¹ M⁻¹ Fᵀ = Fᵀ V⁻¹
  have h2 : D⁻¹ * (M⁻¹ * Fᵀ) * V = Fᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc M⁻¹, ← Matrix.mul_assoc M⁻¹,
      nonsing_inv_mul _ hM, Matrix.one_mul, ← Matrix.mul_assoc, nonsing_inv_mul _ hD,
      Matrix.one_mul]
  unfold Wmat
  calc D⁻¹ * (M⁻¹ * Fᵀ) = D⁻¹ * (M⁻¹ * Fᵀ) * (V * V⁻¹) := by
        rw [mul_nonsing_inv _ hV, Matrix.mul_one]
    _ = Fᵀ * V⁻¹ := by rw [← Matrix.mul_assoc, h2]

end Unit

section Invariance

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {P : ι → Type*} [∀ i, Fintype (P i)]
  [∀ i, DecidableEq (P i)]
variable (T : Finset ι) (F : ∀ i, Matrix (P i) κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ)
  (u : ∀ i, P i → ℝ)

/-- G(η) = Σ_{i∈T} D⁻¹(I − R_i(η)). -/
noncomputable def Gmat : Matrix κ κ ℝ := ∑ i ∈ T, D⁻¹ * (1 - Rmat (F i) D σ2)
/-- χ(η) = Σ_{i∈T} D⁻¹a_i(η). -/
noncomputable def chivec : κ → ℝ := ∑ i ∈ T, D⁻¹ *ᵥ avec (F i) D σ2 (u i)
/-- ν̂(η) = G⁻¹χ. -/
noncomputable def nuhat : κ → ℝ := (Gmat T F D σ2)⁻¹ *ᵥ chivec T F D σ2 u
/-- ℓ(η) = |O|⁻¹ Σ R_iᵀc_i. -/
noncomputable def ellvec (c : ι → κ → ℝ) (Osz : ℝ) : κ → ℝ :=
  (1 / Osz) • ∑ i ∈ T, (Rmat (F i) D σ2)ᵀ *ᵥ c i

variable (H : Matrix κ κ ℝ)

lemma Minv_reparam {Q : Type*} [Fintype Q] [DecidableEq Q] (Fq : Matrix Q κ ℝ)
    (hH : IsUnit H.det) (hD : IsUnit D.det) :
    (Mmat (Fq * H⁻¹) (H * D * Hᵀ) σ2)⁻¹ = H * (Mmat Fq D σ2)⁻¹ * Hᵀ := by
  rw [Mmat_reparam Fq D H σ2 hH hD, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv H hH, ← transpose_nonsing_inv, nonsing_inv_nonsing_inv H hH,
    Matrix.mul_assoc]

lemma Dinv_reparam (hH : IsUnit H.det) : (H * D * Hᵀ)⁻¹ = (H⁻¹)ᵀ * D⁻¹ * H⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_assoc]

/-- R ↦ H R H⁻¹. -/
lemma Rmat_reparam {Q : Type*} [Fintype Q] [DecidableEq Q] (Fq : Matrix Q κ ℝ)
    (hH : IsUnit H.det) (hD : IsUnit D.det) :
    Rmat (Fq * H⁻¹) (H * D * Hᵀ) σ2 = H * Rmat Fq D σ2 * H⁻¹ := by
  unfold Rmat
  rw [Minv_reparam D σ2 H Fq hH hD, Dinv_reparam D H hH]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Hᵀ, ← transpose_mul, nonsing_inv_mul H hH, transpose_one, Matrix.one_mul]

/-- a ↦ H a. -/
lemma avec_reparam {Q : Type*} [Fintype Q] [DecidableEq Q] (Fq : Matrix Q κ ℝ) (uq : Q → ℝ)
    (hH : IsUnit H.det) (hD : IsUnit D.det) :
    avec (Fq * H⁻¹) (H * D * Hᵀ) σ2 uq = H *ᵥ avec Fq D σ2 uq := by
  unfold avec
  rw [Minv_reparam D σ2 H Fq hH hD, mulVec_mulVec]
  congr 1
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Hᵀ, ← transpose_mul, nonsing_inv_mul H hH, transpose_one, Matrix.one_mul]

/-- D⁻¹(I − R) ↦ H⁻ᵀ D⁻¹(I − R) H⁻¹, hence G ↦ H⁻ᵀ G H⁻¹. -/
lemma Gmat_reparam (hH : IsUnit H.det) (hD : IsUnit D.det) :
    Gmat T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 = (H⁻¹)ᵀ * Gmat T F D σ2 * H⁻¹ := by
  unfold Gmat
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rmat_reparam D σ2 H (F i) hH hD, Dinv_reparam D H hH]
  have : (1 : Matrix κ κ ℝ) - H * Rmat (F i) D σ2 * H⁻¹ = H * (1 - Rmat (F i) D σ2) * H⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv H hH]
  rw [this]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H⁻¹ H, nonsing_inv_mul H hH, Matrix.one_mul]

/-- χ ↦ H⁻ᵀ χ. -/
lemma chivec_reparam (hH : IsUnit H.det) (hD : IsUnit D.det) :
    chivec T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 u = (H⁻¹)ᵀ *ᵥ chivec T F D σ2 u := by
  unfold chivec
  rw [mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [avec_reparam D σ2 H (F i) (u i) hH hD, Dinv_reparam D H hH, mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul H hH, Matrix.mul_one]

/-- ν̂ ↦ H ν̂ (when G is invertible). -/
lemma nuhat_reparam (hH : IsUnit H.det) (hD : IsUnit D.det) (hG : IsUnit (Gmat T F D σ2).det) :
    nuhat T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 u = H *ᵥ nuhat T F D σ2 u := by
  unfold nuhat
  rw [Gmat_reparam T F D σ2 H hH hD, chivec_reparam T F D σ2 u H hH hD,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv H hH,
    ← transpose_nonsing_inv, nonsing_inv_nonsing_inv H hH, mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul H hH, transpose_one,
    Matrix.mul_one]

/-- **Lemma Invariance (ν), predictor**: f'(t)ᵀ(a'_i + R'_iν̂') = f(t)ᵀ(a_i + R_iν̂). -/
theorem predictor_nu_invariant (hH : IsUnit H.det) (hD : IsUnit D.det)
    (hG : IsUnit (Gmat T F D σ2).det) (i : ι) (φ : κ → ℝ) :
    ((H⁻¹)ᵀ *ᵥ φ) ⬝ᵥ (avec (F i * H⁻¹) (H * D * Hᵀ) σ2 (u i) +
        Rmat (F i * H⁻¹) (H * D * Hᵀ) σ2 *ᵥ nuhat T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 u) =
      φ ⬝ᵥ (avec (F i) D σ2 (u i) + Rmat (F i) D σ2 *ᵥ nuhat T F D σ2 u) := by
  have hv : avec (F i * H⁻¹) (H * D * Hᵀ) σ2 (u i) +
      Rmat (F i * H⁻¹) (H * D * Hᵀ) σ2 *ᵥ nuhat T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 u =
      H *ᵥ (avec (F i) D σ2 (u i) + Rmat (F i) D σ2 *ᵥ nuhat T F D σ2 u) := by
    rw [avec_reparam D σ2 H (F i) (u i) hH hD, Rmat_reparam D σ2 H (F i) hH hD,
      nuhat_reparam T F D σ2 u H hH hD hG, mulVec_mulVec, Matrix.mul_assoc (H * Rmat (F i) D σ2),
      nonsing_inv_mul H hH, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_add]
  rw [hv, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, nonsing_inv_mul H hH, vecMul_one]

/-- **Lemma Invariance (ν), variance**: ℓ ↦ H⁻ᵀℓ and ℓᵀG⁻¹ℓ is unchanged (c ↦ H⁻ᵀc). -/
theorem ell_nu_invariant (hH : IsUnit H.det) (hD : IsUnit D.det)
    (hG : IsUnit (Gmat T F D σ2).det) (c : ι → κ → ℝ) (Osz : ℝ) :
    ellvec T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 (fun i => (H⁻¹)ᵀ *ᵥ c i) Osz =
        (H⁻¹)ᵀ *ᵥ ellvec T F D σ2 c Osz ∧
      ellvec T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 (fun i => (H⁻¹)ᵀ *ᵥ c i) Osz ⬝ᵥ
          ((Gmat T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2)⁻¹ *ᵥ
            ellvec T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 (fun i => (H⁻¹)ᵀ *ᵥ c i) Osz) =
        ellvec T F D σ2 c Osz ⬝ᵥ ((Gmat T F D σ2)⁻¹ *ᵥ ellvec T F D σ2 c Osz) := by
  have hell : ellvec T (fun i => F i * H⁻¹) (H * D * Hᵀ) σ2 (fun i => (H⁻¹)ᵀ *ᵥ c i) Osz =
      (H⁻¹)ᵀ *ᵥ ellvec T F D σ2 c Osz := by
    unfold ellvec
    rw [mulVec_smul, mulVec_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Rmat_reparam D σ2 H (F i) hH hD, mulVec_mulVec, mulVec_mulVec]
    congr 1
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul H⁻¹,
      nonsing_inv_mul H hH, transpose_one, Matrix.mul_one]
  refine ⟨hell, ?_⟩
  rw [hell, Gmat_reparam T F D σ2 H hH hD, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv H hH, ← transpose_nonsing_inv, nonsing_inv_nonsing_inv H hH,
    mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, ← dotProduct_mulVec]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul H hH, transpose_one,
    Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul H hH, Matrix.one_mul]

end Invariance

section Oracle

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {P : ι → Type*} [∀ i, Fintype (P i)]
  [∀ i, DecidableEq (P i)]
variable (T : Finset ι) (F : ∀ i, Matrix (P i) κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ)

/-- ν* = G⁻¹ Σ D⁻¹(I − R_i)ν_i. -/
noncomputable def nustar (ν : ι → κ → ℝ) : κ → ℝ :=
  (Gmat T F D σ2)⁻¹ *ᵥ ∑ i ∈ T, (D⁻¹ * (1 - Rmat (F i) D σ2)) *ᵥ ν i

/-- (eq:nuhat): ν̂⁰ − ν* = G⁻¹ Σ D⁻¹{(I−R_i)(α_i−ν_i) + W_iε_i}, when u_i = F_iα_i + ε_i. -/
theorem nuhat_truth (hM : ∀ i, IsUnit (Mmat (F i) D σ2).det)
    (α ν : ι → κ → ℝ) (ε : ∀ i, P i → ℝ) :
    nuhat T F D σ2 (fun i => F i *ᵥ α i + ε i) - nustar T F D σ2 ν =
      (Gmat T F D σ2)⁻¹ *ᵥ ∑ i ∈ T, D⁻¹ *ᵥ ((1 - Rmat (F i) D σ2) *ᵥ (α i - ν i) +
        Wmat (F i) D σ2 *ᵥ ε i) := by
  unfold nuhat nustar chivec
  rw [← mulVec_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [avec_truth (F i) D σ2 (hM i) (α i) (ε i), ← mulVec_mulVec, ← mulVec_sub]
  congr 1
  rw [mulVec_sub, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
  abel

/-- Per unit at η⁰: α_i − a_i − R_iν̂ = R_i(α_i − ν̂) − W_iε_i (proof of Lemma Oracle (ν)). -/
lemma unit_resid_nu (hM : ∀ i, IsUnit (Mmat (F i) D σ2).det) (i : ι) (α : κ → ℝ) (ε : P i → ℝ)
    (v : κ → ℝ) :
    α - (avec (F i) D σ2 (F i *ᵥ α + ε) + Rmat (F i) D σ2 *ᵥ v) =
      Rmat (F i) D σ2 *ᵥ (α - v) - Wmat (F i) D σ2 *ᵥ ε := by
  rw [avec_truth (F i) D σ2 (hM i) α ε, mulVec_sub]
  abel

variable {J : Type*} (O : ι → Finset J) (Y g δ ε : ι → J → ℝ) (φ : ι → J → κ → ℝ)
  (α ν x : ι → κ → ℝ) (R : ι → Matrix κ κ ℝ) (v vstar : κ → ℝ)

/-- **Lemma Oracle expansion (ν)**: with ŷ^ν = g + φᵀ(a_i + R_iν̂) and
α_i − a_i − R_iν̂ = R_i(α_i − ν̂) − x_i (x_i = W_iε_i^pre, by `unit_resid_nu`),
  Ã^{ν,0} − θ† = B^ν − T₂ + T₃ − T₄,  Ã^{ν,0} − θ = B^ν + ε̄ − T₂ + T₃ − T₄,
with B^ν = |O|⁻¹Σc_iᵀR_i(ν_i − ν*), T₄ = ℓᵀ(ν̂ − ν*), ℓ = |O|⁻¹ΣR_iᵀc_i. -/
theorem oracle_expansion_nu (s : Finset ι) (a : ι → κ → ℝ) (hO : 0 < Ocard s O)
    (hY : ∀ i ∈ s, ∀ j ∈ O i, Y i j = g i j + φ i j ⬝ᵥ α i + δ i j + ε i j)
    (ha : ∀ i ∈ s, α i - (a i + R i *ᵥ v) = R i *ᵥ (α i - v) - x i) :
    let Osz := Ocard s O
    let Atil := (∑ i ∈ s, ∑ j ∈ O i, (Y i j - (g i j + φ i j ⬝ᵥ (a i + R i *ᵥ v)))) / Osz
    let θ := (∑ i ∈ s, ∑ j ∈ O i, δ i j) / Osz
    let εbar := (∑ i ∈ s, ∑ j ∈ O i, ε i j) / Osz
    let ℓ := (1 / Osz) • ∑ i ∈ s, (R i)ᵀ *ᵥ cvec O φ i
    let Bν := (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (ν i - vstar))) / Osz
    let T2 := (∑ i ∈ s, cvec O φ i ⬝ᵥ x i) / Osz
    let T3 := (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (α i - ν i))) / Osz
    let T4 := ℓ ⬝ᵥ (v - vstar)
    Atil - (θ + εbar) = Bν - T2 + T3 - T4 ∧ Atil - θ = Bν + εbar - T2 + T3 - T4 := by
  intro Osz Atil θ εbar ℓ Bν T2 T3 T4
  have hT4 : T4 * Osz = ∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (v - vstar)) := by
    simp only [T4, ℓ]
    rw [smul_dotProduct, smul_eq_mul, sum_dotProduct]
    have hO' : Osz ≠ 0 := hO.ne'
    rw [mul_comm, ← mul_assoc, mul_one_div_cancel hO', one_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  have key : ∑ i ∈ s, ∑ j ∈ O i, (Y i j - (g i j + φ i j ⬝ᵥ (a i + R i *ᵥ v))) =
      (∑ i ∈ s, ∑ j ∈ O i, δ i j) + (∑ i ∈ s, ∑ j ∈ O i, ε i j) +
      (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (ν i - vstar))) - (∑ i ∈ s, cvec O φ i ⬝ᵥ x i) +
      (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (α i - ν i))) -
      (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (v - vstar))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h1 : ∑ j ∈ O i, (Y i j - (g i j + φ i j ⬝ᵥ (a i + R i *ᵥ v))) =
        ∑ j ∈ O i, δ i j + ∑ j ∈ O i, ε i j + cvec O φ i ⬝ᵥ (α i - (a i + R i *ᵥ v)) := by
      unfold cvec
      rw [sum_dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hY i hi j hj, dotProduct_sub]
      ring
    have h2 : α i - v = (α i - ν i) + (ν i - vstar) - (v - vstar) := by abel
    rw [h1, ha i hi, h2, mulVec_sub, mulVec_add, dotProduct_sub, dotProduct_sub, dotProduct_add]
    ring
  have hsplit : Atil = θ + εbar + Bν - T2 + T3 - T4 := by
    have hO' : Osz ≠ 0 := hO.ne'
    have : T4 = (∑ i ∈ s, cvec O φ i ⬝ᵥ (R i *ᵥ (v - vstar))) / Osz := by
      rw [← hT4]; field_simp
    simp only [Atil, θ, εbar, Bν, T2, T3, this]
    rw [key]
    field_simp
  constructor <;> rw [hsplit] <;> ring

/-- T₄ as a sum over treated units: with G, D symmetric,
ℓᵀ G⁻¹ Σ_i D⁻¹ w_i = Σ_i ((D⁻¹G⁻¹)ℓ)ᵀ w_i, where w_i = (I−R_i)(α_i−ν_i) + W_iε_i by (eq:nuhat).
This is the representation used in `T4_chebyshev`. -/
theorem T4_repr {κ ι : Type*} [Fintype κ] [DecidableEq κ] (T : Finset ι)
    (G D : Matrix κ κ ℝ) (hGs : Gᵀ = G) (hDs : Dᵀ = D) (ℓ : κ → ℝ) (w : ι → κ → ℝ) :
    ℓ ⬝ᵥ (G⁻¹ *ᵥ ∑ i ∈ T, D⁻¹ *ᵥ w i) = ∑ i ∈ T, ((D⁻¹ * G⁻¹) *ᵥ ℓ) ⬝ᵥ w i := by
  have hGi : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGs]
  have hDi : (D⁻¹)ᵀ = D⁻¹ := by rw [transpose_nonsing_inv, hDs]
  rw [mulVec_sum, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_mul, hGi, hDi]

end Oracle

end GscFpca
