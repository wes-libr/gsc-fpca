/-
GSC-FPCA, Appendix C, Lemma "Oracle expansion": the probabilistic claims.

"Given the design, the terms ε̄_N, T_2N, T_3N have mean zero and are uncorrelated, and
 Var(T_2N − T_3N | design) = |O|⁻² Σ_i c_iᵀ(σ₀² W_iW_iᵀ + R_iΣ_iR_iᵀ)c_i ≤ C w_N."

We work under the conditional law given the design (a probability measure `Pr`).
By `oracle_expansion`, |O|·(Ã⁰ − θ_N − B_N) = Σ_i Z_i with
  Z_i = e_i − c_iᵀW_iε_i^pre + c_iᵀR_i(α_i − ν_i),   e_i = Σ_{j∈O_i} ε_ij (post-treatment errors).
Assumption "Outcome model" is encoded through second moments of linear forms:
  E⟨a, α_i − ν_i⟩ = 0,  E⟨a, α_i − ν_i⟩² = aᵀΣ_ia        (mean ν_i, covariance Σ_i),
  E⟨b, ε_i^pre⟩ = 0,    E⟨b, ε_i^pre⟩² = σ₀²‖b‖²          (independent errors, variance σ₀²),
  E e_i = 0,            E e_i² = σ₀² n_i,
with α_i, ε_i^pre, e_i independent, and units independent.
We prove E Z_i = 0, E Z_i² = σ₀²n_i + c_iᵀ(σ₀²W_iW_iᵀ + R_iΣ_iR_iᵀ)c_i (so ε̄ is uncorrelated
with T_2 − T_3 and the variance formula holds), Var(Σ Z_i) = Σ Var Z_i, and Chebyshev's bound.
-/
import GscFpca.Norms
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

lemma act_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (s : ℝ) (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : act (s • A) v = s • act A v := by
  simp [act_def, smul_mulVec]

lemma continuous_act {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : Continuous (act A) :=
  LinearMap.continuous_of_finiteDimensional (toEuclideanLin A)

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

section Unit

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Per-unit moments of Z = e − cᵀWε + cᵀR(α − ν). -/
theorem unit_moments
    (α : Ω → EuclideanSpace ℝ κ) (ν : EuclideanSpace ℝ κ) (Sig : Matrix κ κ ℝ)
    (ε : Ω → EuclideanSpace ℝ P) (e : Ω → ℝ) (σ2 n : ℝ)
    (c : EuclideanSpace ℝ κ) (W : Matrix κ P ℝ) (R : Matrix κ κ ℝ)
    (hα : Measurable α) (hε : Measurable ε) (he : Measurable e)
    (hαm : ∀ a, ∫ ω, ⟪a, α ω - ν⟫ ∂Pr = 0)
    (hαv : ∀ a, ∫ ω, ⟪a, α ω - ν⟫ ^ 2 ∂Pr = ⟪a, act Sig a⟫)
    (hαL : ∀ a, MemLp (fun ω => ⟪a, α ω - ν⟫) 2 Pr)
    (hεm : ∀ b, ∫ ω, ⟪b, ε ω⟫ ∂Pr = 0)
    (hεv : ∀ b, ∫ ω, ⟪b, ε ω⟫ ^ 2 ∂Pr = σ2 * ‖b‖ ^ 2)
    (hεL : ∀ b, MemLp (fun ω => ⟪b, ε ω⟫) 2 Pr)
    (hem : ∫ ω, e ω ∂Pr = 0) (hev : ∫ ω, e ω ^ 2 ∂Pr = σ2 * n) (heL : MemLp e 2 Pr)
    (iαε : IndepFun α ε Pr) (iαe : IndepFun α e Pr) (iεe : IndepFun ε e Pr) :
    let Z := fun ω => e ω - ⟪c, act W (ε ω)⟫ + ⟪c, act R (α ω - ν)⟫
    ∫ ω, Z ω ∂Pr = 0 ∧
      ∫ ω, Z ω ^ 2 ∂Pr = σ2 * n + ⟪c, act (σ2 • (W * Wᵀ) + R * Sig * Rᵀ) c⟫ := by
  intro Z
  set b := act Wᵀ c
  set a := act Rᵀ c
  have hB : ∀ ω, ⟪c, act W (ε ω)⟫ = ⟪b, ε ω⟫ := fun ω => (inner_act_transpose W c (ε ω)).symm
  have hA : ∀ ω, ⟪c, act R (α ω - ν)⟫ = ⟪a, α ω - ν⟫ :=
    fun ω => (inner_act_transpose R c (α ω - ν)).symm
  set A := fun ω => ⟪a, α ω - ν⟫
  set B := fun ω => ⟪b, ε ω⟫
  have hZ : Z = fun ω => e ω - B ω + A ω := by
    funext ω; simp only [Z, hB, hA, A, B]
  have hAL := hαL a
  have hBL := hεL b
  have hAi := hAL.integrable one_le_two
  have hBi := hBL.integrable one_le_two
  have hei := heL.integrable one_le_two
  -- measurability of the linear forms
  have mA : Measurable (fun x : EuclideanSpace ℝ κ => ⟪a, x - ν⟫) :=
    (continuous_const.inner (continuous_id.sub continuous_const)).measurable
  have mB : Measurable (fun x : EuclideanSpace ℝ P => ⟪b, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  -- cross terms vanish by independence
  have cEB : ∫ ω, e ω * B ω ∂Pr = 0 := by
    have := (iεe.symm).integral_fun_comp_mul_comp (f := id) (g := fun x => ⟪b, x⟫)
      he.aemeasurable hε.aemeasurable aestronglyMeasurable_id mB.aestronglyMeasurable
    simp only [id] at this
    rw [show (fun ω => e ω * B ω) = fun ω => e ω * ⟪b, ε ω⟫ from rfl]
    rw [this]; simp [hem]
  have cEA : ∫ ω, e ω * A ω ∂Pr = 0 := by
    have := (iαe.symm).integral_fun_comp_mul_comp (f := id) (g := fun x => ⟪a, x - ν⟫)
      he.aemeasurable hα.aemeasurable aestronglyMeasurable_id mA.aestronglyMeasurable
    simp only [id] at this
    rw [show (fun ω => e ω * A ω) = fun ω => e ω * ⟪a, α ω - ν⟫ from rfl]
    rw [this]; simp [hem]
  have cAB : ∫ ω, A ω * B ω ∂Pr = 0 := by
    have := iαε.integral_fun_comp_mul_comp (f := fun x => ⟪a, x - ν⟫) (g := fun x => ⟪b, x⟫)
      hα.aemeasurable hε.aemeasurable mA.aestronglyMeasurable mB.aestronglyMeasurable
    rw [show (fun ω => A ω * B ω) = fun ω => ⟪a, α ω - ν⟫ * ⟪b, ε ω⟫ from rfl, this]
    simp [hαm]
  constructor
  · have h1 : ∫ ω, (e ω - B ω + A ω) ∂Pr = ∫ ω, (e ω - B ω) ∂Pr + ∫ ω, A ω ∂Pr :=
      integral_add (hei.sub hBi) hAi
    have h2 : ∫ ω, (e ω - B ω) ∂Pr = ∫ ω, e ω ∂Pr - ∫ ω, B ω ∂Pr := integral_sub hei hBi
    rw [hZ]
    show ∫ ω, (e ω - B ω + A ω) ∂Pr = 0
    rw [h1, h2, hem]; simp only [A, B, hαm, hεm]; ring
  · have expand : (fun ω => (e ω - B ω + A ω) ^ 2) =
        fun ω => e ω ^ 2 + B ω ^ 2 + A ω ^ 2 - 2 * (e ω * B ω) + 2 * (e ω * A ω)
          - 2 * (A ω * B ω) := by
      funext ω; ring
    have i_ee := heL.integrable_sq
    have i_BB := hBL.integrable_sq
    have i_AA := hAL.integrable_sq
    have i_eB := heL.integrable_mul hBL
    have i_eA := heL.integrable_mul hAL
    have i_AB := hAL.integrable_mul hBL
    rw [hZ, expand]
    rw [integral_sub, integral_add, integral_sub, integral_add, integral_add,
      integral_const_mul, integral_const_mul, integral_const_mul, cEB, cEA, cAB, hev]
    · simp only [A, B, hαv, hεv]
      -- ⟪a, Σ a⟫ = cᵀRΣRᵀc and σ²‖b‖² = σ² cᵀWWᵀc
      have h1 : ⟪a, act Sig a⟫ = ⟪c, act (R * Sig * Rᵀ) c⟫ := by
        simp only [a, Matrix.mul_assoc, act_mul]
        rw [← inner_act_transpose R c]
      have h2 : ‖b‖ ^ 2 = ⟪c, act (W * Wᵀ) c⟫ := by
        rw [← real_inner_self_eq_norm_sq, act_mul]
        simp only [b]
        rw [← inner_act_transpose W c]
      rw [h1, h2, act_add, act_smul, inner_add_right, real_inner_smul_right]
      ring
    all_goals first
      | exact i_ee | exact i_BB | exact i_AA
      | exact i_ee.add i_BB | exact (i_ee.add i_BB).add i_AA
      | exact i_eB.const_mul 2 | exact i_eA.const_mul 2 | exact i_AB.const_mul 2
      | exact ((i_ee.add i_BB).add i_AA).sub (i_eB.const_mul 2)
      | exact (((i_ee.add i_BB).add i_AA).sub (i_eB.const_mul 2)).add (i_eA.const_mul 2)

end Unit

section Units

variable {ι : Type*} {P : ι → Type*} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

/-- **Oracle expansion, probability part.** Units independent; the sum S = Σ_i Z_i equals
|O|(ε̄ − T_2N + T_3N). Then E S = 0, Var S = Σ_i [σ₀²n_i + c_iᵀ(σ₀²W_iW_iᵀ + R_iΣ_iR_iᵀ)c_i],
and Chebyshev: Pr(t ≤ |S/|O||) ≤ Var S /(|O|² t²). -/
theorem oracle_chebyshev (s : Finset ι)
    (α : ι → Ω → EuclideanSpace ℝ κ) (ν : ι → EuclideanSpace ℝ κ) (Sig : ι → Matrix κ κ ℝ)
    (ε : ∀ i, Ω → EuclideanSpace ℝ (P i)) (e : ι → Ω → ℝ) (σ2 : ℝ) (n : ι → ℝ)
    (c : ι → EuclideanSpace ℝ κ) (W : ∀ i, Matrix κ (P i) ℝ) (R : ι → Matrix κ κ ℝ)
    (hα : ∀ i, Measurable (α i)) (hε : ∀ i, Measurable (ε i)) (he : ∀ i, Measurable (e i))
    (hαm : ∀ i a, ∫ ω, ⟪a, α i ω - ν i⟫ ∂Pr = 0)
    (hαv : ∀ i a, ∫ ω, ⟪a, α i ω - ν i⟫ ^ 2 ∂Pr = ⟪a, act (Sig i) a⟫)
    (hαL : ∀ i a, MemLp (fun ω => ⟪a, α i ω - ν i⟫) 2 Pr)
    (hεm : ∀ i b, ∫ ω, ⟪b, ε i ω⟫ ∂Pr = 0)
    (hεv : ∀ i b, ∫ ω, ⟪b, ε i ω⟫ ^ 2 ∂Pr = σ2 * ‖b‖ ^ 2)
    (hεL : ∀ i b, MemLp (fun ω => ⟪b, ε i ω⟫) 2 Pr)
    (hem : ∀ i, ∫ ω, e i ω ∂Pr = 0) (hev : ∀ i, ∫ ω, e i ω ^ 2 ∂Pr = σ2 * n i)
    (heL : ∀ i, MemLp (e i) 2 Pr)
    (iαε : ∀ i, IndepFun (α i) (ε i) Pr) (iαe : ∀ i, IndepFun (α i) (e i) Pr)
    (iεe : ∀ i, IndepFun (ε i) (e i) Pr)
    (iunits : iIndepFun (fun i ω => (α i ω, ε i ω, e i ω)) Pr)
    (Osz t : ℝ) (hO : 0 < Osz) (ht : 0 < t) :
    let Z := fun i ω => e i ω - ⟪c i, act (W i) (ε i ω)⟫ + ⟪c i, act (R i) (α i ω - ν i)⟫
    ∫ ω, ∑ i ∈ s, Z i ω ∂Pr = 0 ∧
    Var[fun ω => ∑ i ∈ s, Z i ω; Pr] =
      ∑ i ∈ s, (σ2 * n i + ⟪c i, act (σ2 • (W i * (W i)ᵀ) + R i * Sig i * (R i)ᵀ) (c i)⟫) ∧
    Pr {ω | t ≤ |(∑ i ∈ s, Z i ω) / Osz|} ≤
      ENNReal.ofReal ((∑ i ∈ s, (σ2 * n i +
        ⟪c i, act (σ2 • (W i * (W i)ᵀ) + R i * Sig i * (R i)ᵀ) (c i)⟫)) / (Osz ^ 2 * t ^ 2)) := by
  intro Z
  have hU := fun i => unit_moments (Pr := Pr) (α i) (ν i) (Sig i) (ε i) (e i) σ2 (n i) (c i)
    (W i) (R i) (hα i) (hε i) (he i) (hαm i) (hαv i) (hαL i) (hεm i) (hεv i) (hεL i) (hem i)
    (hev i) (heL i) (iαε i) (iαe i) (iεe i)
  -- each Z_i is in L²
  have hZL : ∀ i, MemLp (Z i) 2 Pr := by
    intro i
    have hB' : (fun ω => ⟪c i, act (W i) (ε i ω)⟫) = fun ω => ⟪act (W i)ᵀ (c i), ε i ω⟫ :=
      funext fun ω => (inner_act_transpose _ _ _).symm
    have hA' : (fun ω => ⟪c i, act (R i) (α i ω - ν i)⟫) =
        fun ω => ⟪act (R i)ᵀ (c i), α i ω - ν i⟫ :=
      funext fun ω => (inner_act_transpose _ _ _).symm
    have h1 : MemLp (fun ω => ⟪c i, act (W i) (ε i ω)⟫) 2 Pr := by rw [hB']; exact hεL i _
    have h2 : MemLp (fun ω => ⟪c i, act (R i) (α i ω - ν i)⟫) 2 Pr := by rw [hA']; exact hαL i _
    exact ((heL i).sub h1).add h2
  -- independence of the Z_i
  have hZind : iIndepFun Z Pr := by
    have hg : ∀ i, Measurable (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ (P i) × ℝ =>
        p.2.2 - ⟪c i, act (W i) p.2.1⟫ + ⟪c i, act (R i) (p.1 - ν i)⟫) := by
      intro i
      apply Continuous.measurable
      have cW := continuous_act (W i)
      have cR := continuous_act (R i)
      exact ((continuous_snd.comp continuous_snd).sub
        (continuous_const.inner (cW.comp (continuous_fst.comp continuous_snd)))).add
        (continuous_const.inner (cR.comp (continuous_fst.sub continuous_const)))
    exact iunits.comp _ hg
  have hmean : ∫ ω, ∑ i ∈ s, Z i ω ∂Pr = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hZL i).integrable one_le_two)]
    exact Finset.sum_eq_zero (fun i _ => (hU i).1)
  have hvar : Var[fun ω => ∑ i ∈ s, Z i ω; Pr] =
      ∑ i ∈ s, (σ2 * n i + ⟪c i, act (σ2 • (W i * (W i)ᵀ) + R i * Sig i * (R i)ᵀ) (c i)⟫) := by
    have := IndepFun.variance_sum (μ := Pr) (X := Z) (s := s) (fun i _ => hZL i)
      (fun i _ j _ hij => hZind.indepFun hij)
    rw [show (fun ω => ∑ i ∈ s, Z i ω) = ∑ i ∈ s, Z i by funext ω; simp, this]
    apply Finset.sum_congr rfl
    intro i _
    rw [variance_of_integral_eq_zero (hZL i).aemeasurable (hU i).1]
    exact (hU i).2
  refine ⟨hmean, hvar, ?_⟩
  have hSL : MemLp (fun ω => ∑ i ∈ s, Z i ω) 2 Pr := memLp_finsetSum s (fun i _ => hZL i)
  have cheb := meas_ge_le_variance_div_sq hSL (mul_pos ht hO)
  rw [hmean, hvar] at cheb
  calc Pr {ω | t ≤ |(∑ i ∈ s, Z i ω) / Osz|}
      = Pr {ω | t * Osz ≤ |(∑ i ∈ s, Z i ω) - 0|} := by
        congr 1; ext ω
        simp only [Set.mem_setOf_eq, sub_zero, abs_div, abs_of_pos hO, le_div_iff₀ hO]
    _ ≤ _ := cheb
    _ = _ := by congr 1; ring

end Units

end GscFpca
