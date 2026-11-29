/-
GSC-FPCA, Appendix C, proof of Theorem "Rate of convergence":
"By Assumption (Outcome model), E[ζ_i | design] ≤ C, so ζ̄_N = O_p(1)."

ζ_i = 1 + ‖α_i‖ + ‖ε_i^pre‖ m_i^{-1/2}. From the moment encoding of the model
(E⟨a, α−ν⟩² = aᵀΣa with ‖Σ‖ ≤ Σ̄, ‖ν‖ ≤ ν̄; E⟨b, ε⟩² = σ₀²‖b‖²) we prove
  E ζ_i ≤ 1 + ν̄ + (k Σ̄)^{1/2} + σ₀,
and then ζ̄_N = |O|⁻¹ Σ n_i ζ_i has the same mean bound; `zbar_markov` turns this into O_p(1).
-/
import GscFpca.OracleProb
import GscFpca.RateProb

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- E X ≤ (E X²)^{1/2} (from Var X ≥ 0). -/
lemma integral_le_sqrt_integral_sq {X : Ω → ℝ} (hX : MemLp X 2 Pr) :
    ∫ ω, X ω ∂Pr ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂Pr) := by
  have hv := variance_nonneg X Pr
  rw [variance_eq_sub hX] at hv
  have h : (∫ ω, X ω ∂Pr) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂Pr := by
    have : Pr[X ^ 2] = ∫ ω, X ω ^ 2 ∂Pr := rfl
    linarith
  calc ∫ ω, X ω ∂Pr ≤ |∫ ω, X ω ∂Pr| := le_abs_self _
    _ = Real.sqrt ((∫ ω, X ω ∂Pr) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂Pr) := Real.sqrt_le_sqrt h

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- ‖x‖² = Σ_k ⟨e_k, x⟩². -/
lemma norm_sq_eq_sum_inner (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = ∑ k, ⟪EuclideanSpace.single k (1 : ℝ), x⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [EuclideanSpace.inner_single_left]

/-- E‖Y‖ ≤ (Σ_k E⟨e_k, Y⟩²)^{1/2} for a random vector with square-integrable coordinates. -/
lemma integral_norm_le (Y : Ω → EuclideanSpace ℝ n) (hY : Measurable Y)
    (hL : ∀ b, MemLp (fun ω => ⟪b, Y ω⟫) 2 Pr) :
    ∫ ω, ‖Y ω‖ ∂Pr ≤ Real.sqrt (∑ k, ∫ ω, ⟪EuclideanSpace.single k (1 : ℝ), Y ω⟫ ^ 2 ∂Pr) := by
  have hsq : ∀ ω, ‖Y ω‖ ^ 2 = ∑ k, ⟪EuclideanSpace.single k (1 : ℝ), Y ω⟫ ^ 2 :=
    fun ω => norm_sq_eq_sum_inner (Y ω)
  have hint : Integrable (fun ω => ‖Y ω‖ ^ 2) Pr := by
    simp_rw [hsq]
    exact integrable_finsetSum _ (fun k _ => (hL _).integrable_sq)
  have hmem : MemLp (fun ω => ‖Y ω‖) 2 Pr :=
    (memLp_two_iff_integrable_sq (hY.norm.aestronglyMeasurable)).mpr hint
  refine (integral_le_sqrt_integral_sq hmem).trans (Real.sqrt_le_sqrt (le_of_eq ?_))
  simp_rw [hsq]
  exact integral_finsetSum _ (fun k _ => (hL _).integrable_sq)

lemma norm_single_one (k : n) : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.single, PiLp.norm_single, norm_one]

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P] [Nonempty P]

/-- **E ζ_i ≤ 1 + ν̄ + (kΣ̄)^{1/2} + σ₀.** -/
theorem zeta_mean_bound (α : Ω → EuclideanSpace ℝ κ) (ν : EuclideanSpace ℝ κ)
    (Sig : Matrix κ κ ℝ) (ε : Ω → EuclideanSpace ℝ P) (σ2 νbar Sbar : ℝ)
    (hα : Measurable α) (hε : Measurable ε) (hσ : 0 ≤ σ2)
    (hν : ‖ν‖ ≤ νbar) (hSig : ‖Sig‖ ≤ Sbar)
    (hαv : ∀ a, ∫ ω, ⟪a, α ω - ν⟫ ^ 2 ∂Pr = ⟪a, act Sig a⟫)
    (hαL : ∀ a, MemLp (fun ω => ⟪a, α ω - ν⟫) 2 Pr)
    (hεv : ∀ b, ∫ ω, ⟪b, ε ω⟫ ^ 2 ∂Pr = σ2 * ‖b‖ ^ 2)
    (hεL : ∀ b, MemLp (fun ω => ⟪b, ε ω⟫) 2 Pr) :
    ∫ ω, (1 + ‖α ω‖ + ‖ε ω‖ / Real.sqrt (Fintype.card P)) ∂Pr ≤
      1 + νbar + Real.sqrt (Fintype.card κ * Sbar) + Real.sqrt σ2 := by
  have hm : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card P) := Real.sqrt_pos.mpr hm
  -- E‖α − ν‖ ≤ (k Σ̄)^{1/2}
  have hαc : Measurable fun ω => α ω - ν := hα.sub_const ν
  have h1 := integral_norm_le (Pr := Pr) (fun ω => α ω - ν) hαc hαL
  have hsum1 : ∑ k, ∫ ω, ⟪EuclideanSpace.single k (1 : ℝ), α ω - ν⟫ ^ 2 ∂Pr ≤
      Fintype.card κ * Sbar := by
    calc ∑ k, ∫ ω, ⟪EuclideanSpace.single k (1 : ℝ), α ω - ν⟫ ^ 2 ∂Pr
        = ∑ k, ⟪EuclideanSpace.single k (1 : ℝ),
            act Sig (EuclideanSpace.single k (1 : ℝ))⟫ := by simp_rw [hαv]
      _ ≤ ∑ _k : κ, Sbar := by
          apply Finset.sum_le_sum; intro k _
          have := abs_quad_le Sig (EuclideanSpace.single k (1 : ℝ))
          simp only [norm_single_one, one_pow, mul_one] at this
          exact (le_abs_self _).trans (this.trans hSig)
      _ = Fintype.card κ * Sbar := by simp
  -- E‖ε‖ ≤ (σ² m)^{1/2}
  have h2 := integral_norm_le (Pr := Pr) ε hε hεL
  have hsum2 : ∑ k, ∫ ω, ⟪EuclideanSpace.single k (1 : ℝ), ε ω⟫ ^ 2 ∂Pr =
      σ2 * Fintype.card P := by
    simp_rw [hεv, norm_single_one]; simp; ring
  rw [hsum2] at h2
  -- integrability
  have iα : Integrable (fun ω => ‖α ω - ν‖) Pr := by
    have hint : Integrable (fun ω => ‖α ω - ν‖ ^ 2) Pr := by
      simp_rw [norm_sq_eq_sum_inner]
      exact integrable_finsetSum _ (fun k _ => (hαL _).integrable_sq)
    exact ((memLp_two_iff_integrable_sq hαc.norm.aestronglyMeasurable).mpr hint).integrable
      one_le_two
  have iα' : Integrable (fun ω => ‖α ω‖) Pr := by
    refine (iα.add (integrable_const ‖ν‖)).mono' hα.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have := norm_add_le (α ω - ν) ν
    rwa [sub_add_cancel] at this
  have iε : Integrable (fun ω => ‖ε ω‖) Pr := by
    have hint : Integrable (fun ω => ‖ε ω‖ ^ 2) Pr := by
      simp_rw [norm_sq_eq_sum_inner]
      exact integrable_finsetSum _ (fun k _ => (hεL _).integrable_sq)
    exact ((memLp_two_iff_integrable_sq hε.norm.aestronglyMeasurable).mpr hint).integrable
      one_le_two
  have hαb : ∫ ω, ‖α ω‖ ∂Pr ≤ νbar + Real.sqrt (Fintype.card κ * Sbar) := by
    calc ∫ ω, ‖α ω‖ ∂Pr ≤ ∫ ω, (‖α ω - ν‖ + ‖ν‖) ∂Pr := by
          apply integral_mono iα' (iα.add (integrable_const _))
          intro ω
          have := norm_add_le (α ω - ν) ν
          rwa [sub_add_cancel] at this
      _ = ∫ ω, ‖α ω - ν‖ ∂Pr + ‖ν‖ := by rw [integral_add iα (integrable_const _)]; simp
      _ ≤ Real.sqrt (Fintype.card κ * Sbar) + νbar :=
          add_le_add (h1.trans (Real.sqrt_le_sqrt hsum1)) hν
      _ = νbar + Real.sqrt (Fintype.card κ * Sbar) := by ring
  have hεb : ∫ ω, ‖ε ω‖ / Real.sqrt (Fintype.card P) ∂Pr ≤ Real.sqrt σ2 := by
    rw [integral_div, div_le_iff₀ hs]
    calc ∫ ω, ‖ε ω‖ ∂Pr ≤ Real.sqrt (σ2 * Fintype.card P) := h2
      _ = Real.sqrt σ2 * Real.sqrt (Fintype.card P) := Real.sqrt_mul hσ _
  have e1 : ∫ ω, (1 + ‖α ω‖ + ‖ε ω‖ / Real.sqrt (Fintype.card P)) ∂Pr =
      ∫ ω, (1 + ‖α ω‖) ∂Pr + ∫ ω, ‖ε ω‖ / Real.sqrt (Fintype.card P) ∂Pr :=
    integral_add ((integrable_const 1).add iα') (iε.div_const _)
  have e2 : ∫ ω, (1 + ‖α ω‖) ∂Pr = ∫ _ω, (1 : ℝ) ∂Pr + ∫ ω, ‖α ω‖ ∂Pr :=
    integral_add (integrable_const 1) iα'
  rw [e1, e2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

end GscFpca
