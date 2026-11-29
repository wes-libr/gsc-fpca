/-
GSC-FPCA, Appendix C, Lemma "Stability in the components": the alignment step.

The paper's proof begins "By Lemma Invariance we may replace (f, D) by H·(f, D) with H achieving
sup_t ‖f(t) − f⁰(t)‖ < r and ‖D − D⁰‖ < r." Here we close that step: the hypothesis is the
(f, D)-part of the discrepancy d(η, η⁰), an infimum over invertible H, and the conclusion is the
stability bound for the ORIGINAL representative (f, D).

For one unit, the times entering d are its pre-treatment times (the rows of F) and the
observation time t (with f(t) = φ, f⁰(t) = φ0).
-/
import GscFpca.Lipschitz
import GscFpca.Algebra

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P] [Nonempty P]

/-- The (f, D)-part of the discrepancy d(η, η⁰) for one unit:
inf over invertible H of max( max_j ‖H⁻ᵀ f(t_j) − f⁰(t_j)‖, ‖H⁻ᵀ f(t) − f⁰(t)‖, ‖H D Hᵀ − D⁰‖ ).
(Rows of F H⁻¹ are (H⁻ᵀ f(t_j))ᵀ.) -/
noncomputable def fDdist (F F0 : Matrix P κ ℝ) (φ φ0 : EuclideanSpace ℝ κ)
    (D D0 : Matrix κ κ ℝ) : ℝ :=
  sInf ((fun H : Matrix κ κ ℝ =>
    max (max (Finset.univ.sup' Finset.univ_nonempty
      (fun j => ‖(toLp 2 ((F * H⁻¹ - F0) j) : EuclideanSpace ℝ κ)‖))
      ‖act (H⁻¹)ᵀ φ - φ0‖) ‖H * D * Hᵀ - D0‖) '' {H | IsUnit H.det})

lemma exists_align {F F0 : Matrix P κ ℝ} {φ φ0 : EuclideanSpace ℝ κ} {D D0 : Matrix κ κ ℝ}
    {r : ℝ} (h : fDdist F F0 φ φ0 D D0 < r) :
    ∃ H : Matrix κ κ ℝ, IsUnit H.det ∧
      (∀ j, ‖(toLp 2 ((F * H⁻¹ - F0) j) : EuclideanSpace ℝ κ)‖ ≤ r) ∧
      ‖act (H⁻¹)ᵀ φ - φ0‖ ≤ r ∧ ‖H * D * Hᵀ - D0‖ ≤ r := by
  unfold fDdist at h
  have hne : ((fun H : Matrix κ κ ℝ =>
      max (max (Finset.univ.sup' Finset.univ_nonempty
        (fun j => ‖(toLp 2 ((F * H⁻¹ - F0) j) : EuclideanSpace ℝ κ)‖))
        ‖act (H⁻¹)ᵀ φ - φ0‖) ‖H * D * Hᵀ - D0‖) '' {H | IsUnit H.det}).Nonempty :=
    ⟨_, ⟨1, by simp, rfl⟩⟩
  obtain ⟨_, ⟨H, hH, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h
  refine ⟨H, hH, fun j => ?_, ?_, ?_⟩
  · have := Finset.le_sup' (fun j => ‖(toLp 2 ((F * H⁻¹ - F0) j) : EuclideanSpace ℝ κ)‖)
      (Finset.mem_univ j)
    have h2 := le_trans (le_max_left _ _) (le_max_left _ _) |>.trans_lt hlt
    linarith
  · exact (le_trans (le_max_right _ _) (le_max_left _ _)).trans hlt.le
  · exact (le_max_right _ _).trans hlt.le

/-- ⟪φ, act A u⟫ as a dot product. -/
lemma inner_act_eq_dot (φ : EuclideanSpace ℝ κ) (A : Matrix κ P ℝ) (u : EuclideanSpace ℝ P) :
    ⟪φ, act A u⟫ = ofLp φ ⬝ᵥ (A *ᵥ ofLp u) := by
  simp [act_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- **Stability lemma, with the alignment step.** Hypotheses are those of `StabSetting` except
that the bounds sup_j ‖f(t_j) − f⁰(t_j)‖ ≤ r, ‖f(t) − f⁰(t)‖ ≤ r, ‖D − D⁰‖ ≤ r for an aligned
representative are replaced by the paper's hypothesis on the discrepancy, which is an infimum over
reparameterizations: the (f, D)-part of d(η, η⁰) is < r. The conclusion is for the original
(f, D). -/
theorem stability_dist {F F0 : Matrix P κ ℝ} {D D0 : Matrix κ κ ℝ}
    {σ2 σ02 fbar dmin kap r : ℝ}
    (fbar_nn : 0 ≤ fbar) (dmin_pos : 0 < dmin) (σ02_pos : 0 < σ02) (σ2_pos : 0 < σ2)
    (kap_pos : 0 < kap) (r_pos : 0 < r) (r_le_one : r ≤ 1) (r_le_dmin : r ≤ dmin / 2)
    (r_le_M : r ≤ 1 / (2 * kap * CM fbar dmin σ02))
    (rows0 : ∀ j, ‖(toLp 2 (F0 j) : EuclideanSpace ℝ κ)‖ ≤ fbar)
    (σd : |σ2 - σ02| ≤ r) (Ds : Dᵀ = D) (D0s : D0ᵀ = D0)
    (D0q : ∀ v : EuclideanSpace ℝ κ, dmin * ‖v‖ ^ 2 ≤ ⟪v, act D0 v⟫)
    (M0q : ∀ v : EuclideanSpace ℝ κ,
      (Fintype.card P / kap) * ‖v‖ ^ 2 ≤ ⟪v, act (F0ᵀ * F0 + σ02 • D0⁻¹) v⟫)
    (α : EuclideanSpace ℝ κ) (ε e : EuclideanSpace ℝ P) (φ φ0 : EuclideanSpace ℝ κ) (gd : ℝ)
    (he : ∀ j, |e j| ≤ r) (hφ0 : ‖φ0‖ ≤ fbar) (hgd : |gd| ≤ r)
    (hdist : fDdist F F0 φ φ0 D D0 < r) :
    let u0 := act F0 α + ε
    let a := act ((Fᵀ * F + σ2 • D⁻¹)⁻¹ * Fᵀ) (u0 - e)
    let a0 := act ((F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * F0ᵀ) u0
    |gd + ⟪φ, a⟫ - ⟪φ0, a0⟫| ≤
      CL fbar dmin σ02 kap * r * (1 + ‖α‖ + ‖ε‖ / Real.sqrt (Fintype.card P)) := by
  intro u0 a a0
  obtain ⟨H, hH, hrows, hφ, hDd⟩ := exists_align hdist
  have hDs' : (H * D * Hᵀ)ᵀ = H * D * Hᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Ds, Matrix.mul_assoc]
  have hS : StabSetting (F * H⁻¹) F0 (H * D * Hᵀ) D0 σ2 σ02 fbar dmin kap r :=
    { fbar_nn := fbar_nn, dmin_pos := dmin_pos, σ02_pos := σ02_pos, σ2_pos := σ2_pos,
      kap_pos := kap_pos, r_pos := r_pos, r_le_one := r_le_one, r_le_dmin := r_le_dmin,
      r_le_M := r_le_M, rows0 := rows0, rowsd := hrows, Dd := hDd, σd := σd, Ds := hDs',
      D0s := D0s, D0q := D0q, M0q := M0q }
  have key := stability hS α ε e (act (H⁻¹)ᵀ φ) φ0 gd he hφ hφ0 hgd
  simp only at key
  -- the aligned predictor equals the original one (Lemma Invariance)
  have hDu : IsUnit D.det := by
    have h1 := hS.D_unit
    rw [det_mul, det_mul, det_transpose] at h1
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h1).1).2
  have hinv := predictor_invariant F D H σ2 hH hDu (ofLp φ) (ofLp (u0 - e))
  have e1 : ⟪act (H⁻¹)ᵀ φ, act (((F * H⁻¹)ᵀ * (F * H⁻¹) + σ2 • (H * D * Hᵀ)⁻¹)⁻¹ *
      (F * H⁻¹)ᵀ) (u0 - e)⟫ = ⟪φ, a⟫ := by
    rw [inner_act_eq_dot, inner_act_eq_dot]
    simpa [act_def, avec, Mmat] using hinv
  rw [e1] at key
  exact key

end GscFpca
