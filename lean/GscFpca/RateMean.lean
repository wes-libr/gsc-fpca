/-
GSC-FPCA, Appendix C, Theorem "Rate of convergence": the posterior-mean version.

"The same expansions hold for θ̄_N if, in addition, (eq:meancond)
   ∫ d(η,η⁰) 1{d < r₀} dΠ_N = O_p(r_N),   ∫ |Ã(η) − Ã⁰| 1{d ≥ r₀} dΠ_N = O_p(r_N).
 For the posterior mean, θ̄_N − Ã⁰ is bounded by C_L ζ̄_N ∫ d 1{d<r₀} dΠ_N plus the second
 integral, where Lemma Stability is applied with r ↓ d(η,η⁰)."

We prove the deterministic bound and the O_p calculus that finishes the argument.
-/
import GscFpca.RateProb

open MeasureTheory ProbabilityTheory Filter Topology

namespace GscFpca

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

section OpCalculus

/-- O_p(a) + O_p(b) = O_p(a + b). -/
lemma BigOp.add {X Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (ha : ∀ N, 0 ≤ a N) (hb : ∀ N, 0 ≤ b N)
    (hX : BigOp P X a) (hY : BigOp P Y b) :
    BigOp P (fun N ω => X N ω + Y N ω) (fun N => a N + b N) := by
  intro M hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hX M hM).add (hY M hM)) (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hM.eventually_ge_atTop 0] with N hMN
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
  by_contra hc; push_neg at hc
  have := abs_add_le (X N ω) (Y N ω)
  nlinarith [hc.1, hc.2]

/-- Monotonicity in the rate. -/
lemma BigOp.mono {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (hab : ∀ N, a N ≤ b N)
    (hX : BigOp P X a) : BigOp P X b := by
  intro M hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX M hM)
    (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hM.eventually_ge_atTop 0] with N hMN
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  exact (mul_le_mul_of_nonneg_left (hab N) hMN).trans hω

/-- Domination: |W| ≤ |X| pointwise. -/
lemma BigOp.of_le {W X : ℕ → Ω → ℝ} {a : ℕ → ℝ} (hle : ∀ N ω, |W N ω| ≤ |X N ω|)
    (hX : BigOp P X a) : BigOp P W a := by
  intro M hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX M hM)
    (Eventually.of_forall fun N => zero_le) (Eventually.of_forall fun N => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  exact hω.trans (hle N ω)

/-- O_p(1) · O_p(r) = O_p(r). -/
lemma BigOp.mul {Z X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : ∀ N, 0 ≤ r N)
    (hZ : BigOp P Z (fun _ => 1)) (hX : BigOp P X r) :
    BigOp P (fun N ω => Z N ω * X N ω) r := by
  intro M hM
  have hs : Tendsto (fun N => Real.sqrt (M N)) atTop atTop := Real.tendsto_sqrt_atTop.comp hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hZ _ hs).add (hX _ hs)) (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hM.eventually_ge_atTop 0] with N hMN
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq, Set.mem_union, mul_one] at hω ⊢
  by_contra hc; push_neg at hc
  have hsq : Real.sqrt (M N) * Real.sqrt (M N) = M N := Real.mul_self_sqrt hMN
  have h1 := hc.1; have h2 := hc.2
  rw [abs_mul] at hω
  have hsn := Real.sqrt_nonneg (M N)
  have : |Z N ω| * |X N ω| < Real.sqrt (M N) * (Real.sqrt (M N) * r N) := by
    rcases (abs_nonneg (X N ω)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      have : 0 < Real.sqrt (M N) * r N := lt_of_le_of_lt (abs_nonneg _) h2
      exact mul_pos (lt_of_le_of_lt (abs_nonneg _) h1) this
    · exact mul_lt_mul' h1.le h2 (abs_nonneg _) (lt_of_le_of_lt (abs_nonneg _) h1)
  have e : Real.sqrt (M N) * (Real.sqrt (M N) * r N) = M N * r N := by rw [← mul_assoc, hsq]
  linarith

/-- Chebyshev-type tail bounds give O_p: if P(|X_N| ≥ t) ≤ C a_N/t² with a_N ≤ ρ_N², then
X = O_p(ρ). -/
lemma BigOp.of_chebyshev {X : ℕ → Ω → ℝ} {a ρ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ N, 0 < ρ N) (ha : ∀ N, a N ≤ ρ N ^ 2) (ha0 : ∀ N, 0 ≤ a N)
    (h : ∀ N t, 0 < t → P {ω | t ≤ |X N ω|} ≤ ENNReal.ofReal (C * a N / t ^ 2)) :
    BigOp P X ρ := by
  intro M hM
  have hM2 : Tendsto (fun N => M N ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hM
  have t0 : Tendsto (fun N => C / M N ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hM2
  have t0' := ENNReal.tendsto_ofReal t0
  rw [ENNReal.ofReal_zero] at t0'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t0'
    (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hM.eventually_gt_atTop 0] with N hMN
  have hρN := hρ N
  refine (h N _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := ha N
  calc C * a N * M N ^ 2 ≤ C * ρ N ^ 2 * M N ^ 2 := by gcongr
    _ = C * (M N * ρ N) ^ 2 := by ring

/-- Markov-type tail bounds give O_p(1). -/
lemma BigOp.of_markov {Z : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hZ0 : ∀ N ω, 0 ≤ Z N ω)
    (h : ∀ N t, 0 < t → P {ω | t ≤ Z N ω} ≤ ENNReal.ofReal (C / t)) :
    BigOp P Z (fun _ => 1) := by
  intro M hM
  have t0 : Tendsto (fun N => C / M N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hM
  have t0' := ENNReal.tendsto_ofReal t0
  rw [ENNReal.ofReal_zero] at t0'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t0'
    (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hM.eventually_gt_atTop 0] with N hMN
  refine le_trans (measure_mono ?_) (h N (M N) hMN)
  intro ω hω
  simp only [Set.mem_setOf_eq, mul_one, abs_of_nonneg (hZ0 N ω)] at hω ⊢
  exact hω

end OpCalculus

section Mean

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Deterministic bound for the posterior mean: if |Ã(η) − Ã⁰| ≤ C_L r ζ̄ whenever
d(η,η⁰) < r ≤ r₀, then |Ã(η) − Ã⁰| ≤ C_L ζ̄ d(η,η⁰) whenever d < r₀ (r ↓ d), and
|∫Ã dΠ − Ã⁰| ≤ C_L ζ̄ ∫ d 1{d<r₀} dΠ + ∫ |Ã − Ã⁰| 1{d ≥ r₀} dΠ. -/
theorem mean_bound (μ : Measure Θ) [IsProbabilityMeasure μ] (dist Atil : Θ → ℝ) (A0 zbar CL r0 : ℝ)
    (hdm : Measurable dist) (hd0 : ∀ η, 0 ≤ dist η) (hz : 0 ≤ zbar) (hCL : 0 ≤ CL)
    (hAi : Integrable Atil μ)
    (hdi : Integrable (fun η => dist η * Set.indicator {η | dist η < r0} 1 η) μ)
    (Hstab : ∀ η r, 0 < r → r ≤ r0 → dist η < r → |Atil η - A0| ≤ CL * r * zbar) :
    |∫ η, Atil η ∂μ - A0| ≤
      CL * zbar * ∫ η, dist η * Set.indicator {η | dist η < r0} 1 η ∂μ +
        ∫ η, |Atil η - A0| * Set.indicator {η | r0 ≤ dist η} 1 η ∂μ := by
  -- pointwise bound with r ↓ d
  have hpt : ∀ η, dist η < r0 → |Atil η - A0| ≤ CL * dist η * zbar := by
    intro η hη
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    by_cases hc : CL * zbar = 0
    · have := Hstab η r0 (lt_of_le_of_lt (hd0 η) hη) le_rfl hη
      have h0 : CL * r0 * zbar = 0 := by rw [mul_right_comm, hc, zero_mul]
      rw [h0] at this
      have : CL * dist η * zbar = 0 := by rw [mul_right_comm, hc, zero_mul]
      linarith
    · have hpos : 0 < CL * zbar := lt_of_le_of_ne (mul_nonneg hCL hz) (Ne.symm hc)
      set r := min r0 (dist η + δ / (2 * (CL * zbar)))
      have hδ' : 0 < δ / (2 * (CL * zbar)) := by positivity
      have hr1 : dist η < r := lt_min hη (by linarith)
      have hr2 : r ≤ dist η + δ / (2 * (CL * zbar)) := min_le_right _ _
      have := Hstab η r (lt_of_le_of_lt (hd0 η) hr1) (min_le_left _ _) hr1
      calc |Atil η - A0| ≤ CL * r * zbar := this
        _ ≤ CL * (dist η + δ / (2 * (CL * zbar))) * zbar := by
            apply mul_le_mul_of_nonneg_right _ hz
            exact mul_le_mul_of_nonneg_left hr2 hCL
        _ = CL * dist η * zbar + δ / 2 := by
            have h1 : CL ≠ 0 := by rintro rfl; simp at hpos
            have h2 : zbar ≠ 0 := by rintro rfl; simp at hpos
            field_simp
        _ < CL * dist η * zbar + δ := by linarith
  have hsplit : ∀ η, |Atil η - A0| ≤
      CL * zbar * (dist η * Set.indicator {η | dist η < r0} 1 η) +
        |Atil η - A0| * Set.indicator {η | r0 ≤ dist η} 1 η := by
    intro η
    by_cases hη : dist η < r0
    · have h1 : Set.indicator {η | dist η < r0} (1 : Θ → ℝ) η = 1 :=
        Set.indicator_of_mem (show η ∈ {η | dist η < r0} from hη) _
      have h2 : Set.indicator {η | r0 ≤ dist η} (1 : Θ → ℝ) η = 0 :=
        Set.indicator_of_notMem (show η ∉ {η | r0 ≤ dist η} from not_le.mpr hη) _
      rw [h1, h2]; simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
      have := hpt η hη; linarith
    · push_neg at hη
      have h1 : Set.indicator {η | dist η < r0} (1 : Θ → ℝ) η = 0 :=
        Set.indicator_of_notMem (show η ∉ {η | dist η < r0} from not_lt.mpr hη) _
      have h2 : Set.indicator {η | r0 ≤ dist η} (1 : Θ → ℝ) η = 1 :=
        Set.indicator_of_mem (show η ∈ {η | r0 ≤ dist η} from hη) _
      rw [h1, h2]; simp
  have hAc : Integrable (fun η => Atil η - A0) μ := hAi.sub (integrable_const _)
  have hs : MeasurableSet {η | r0 ≤ dist η} := measurableSet_le measurable_const hdm
  have hind : Integrable (fun η => |Atil η - A0| * Set.indicator {η | r0 ≤ dist η} 1 η) μ := by
    refine hAc.abs.mono (hAc.abs.aestronglyMeasurable.mul
      (measurable_const.indicator hs).aestronglyMeasurable) (Eventually.of_forall fun η => ?_)
    by_cases h : η ∈ {η | r0 ≤ dist η}
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  calc |∫ η, Atil η ∂μ - A0| = |∫ η, (Atil η - A0) ∂μ| := by
        rw [integral_sub hAi (integrable_const _)]; simp
    _ ≤ ∫ η, |Atil η - A0| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ η, (CL * zbar * (dist η * Set.indicator {η | dist η < r0} 1 η) +
          |Atil η - A0| * Set.indicator {η | r0 ≤ dist η} 1 η) ∂μ :=
        integral_mono hAc.abs ((hdi.const_mul _).add hind) hsplit
    _ = _ := by rw [integral_add (hdi.const_mul _) hind, integral_const_mul]

/-- Rate scaling: O_p(c ρ) = O_p(ρ) for a constant c > 0. -/
lemma BigOp.of_const_mul {X : ℕ → Ω → ℝ} {ρ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hX : BigOp P X (fun N => c * ρ N)) : BigOp P X ρ := by
  intro M hM
  have := hX (fun N => M N / c) (hM.atTop_div_const hc)
  refine this.congr (fun N => ?_)
  congr 1; ext ω
  simp only [Set.mem_setOf_eq]
  rw [show M N / c * (c * ρ N) = M N * ρ N by field_simp]

/-- **Theorem "Rate of convergence", posterior mean θ̄_N** under (eq:meancond):
θ̄_N − θ_N − B_N = O_p(ρ_N). -/
theorem rate_mean (post : ℕ → Ω → Measure Θ) [∀ N ω, IsProbabilityMeasure (post N ω)]
    (dist Atil : ℕ → Ω → Θ → ℝ) (A0 tgt zbar : ℕ → Ω → ℝ) (B rN ρ : ℕ → ℝ)
    (CL Cz Cvar r0 : ℝ) (hCL : 0 ≤ CL) (hCz : 0 ≤ Cz) (hCvar : 0 ≤ Cvar)
    (hdm : ∀ N ω, Measurable (dist N ω)) (hd0 : ∀ N ω η, 0 ≤ dist N ω η)
    (hz0 : ∀ N ω, 0 ≤ zbar N ω) (hAi : ∀ N ω, Integrable (Atil N ω) (post N ω))
    (hdi : ∀ N ω, Integrable (fun η => dist N ω η * Set.indicator {η | dist N ω η < r0} 1 η)
      (post N ω))
    (Hstab : ∀ N ω η r, 0 < r → r ≤ r0 → dist N ω η < r →
      |Atil N ω η - A0 N ω| ≤ CL * r * zbar N ω)
    (hρ : ∀ N, 0 < ρ N) (hrρ : ∀ N, rN N ≤ ρ N) (hr : ∀ N, 0 ≤ rN N)
    (aN : ℕ → ℝ) (ha : ∀ N, aN N ≤ ρ N ^ 2) (ha0 : ∀ N, 0 ≤ aN N)
    (Horacle : ∀ N t, 0 < t →
      P {ω | t ≤ |A0 N ω - tgt N ω - B N|} ≤ ENNReal.ofReal (Cvar * aN N / t ^ 2))
    (Hz : ∀ N t, 0 < t → P {ω | t ≤ zbar N ω} ≤ ENNReal.ofReal (Cz / t))
    (Hmc1 : BigOp P (fun N ω =>
      ∫ η, dist N ω η * Set.indicator {η | dist N ω η < r0} 1 η ∂(post N ω)) rN)
    (Hmc2 : BigOp P (fun N ω =>
      ∫ η, |Atil N ω η - A0 N ω| * Set.indicator {η | r0 ≤ dist N ω η} 1 η ∂(post N ω)) rN) :
    BigOp P (fun N ω => ∫ η, Atil N ω η ∂(post N ω) - tgt N ω - B N) ρ := by
  set I1 := fun N ω => ∫ η, dist N ω η * Set.indicator {η | dist N ω η < r0} 1 η ∂(post N ω)
  set I2 := fun N ω =>
    ∫ η, |Atil N ω η - A0 N ω| * Set.indicator {η | r0 ≤ dist N ω η} 1 η ∂(post N ω)
  have hI1 : ∀ N ω, 0 ≤ I1 N ω := fun N ω => integral_nonneg fun η => by
    have := hd0 N ω η
    by_cases h : η ∈ {η | dist N ω η < r0}
    · simp [Set.indicator_of_mem h, this]
    · simp [Set.indicator_of_notMem h]
  have hI2 : ∀ N ω, 0 ≤ I2 N ω := fun N ω => integral_nonneg fun η => by
    by_cases h : η ∈ {η | r0 ≤ dist N ω η}
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  -- O_p pieces
  have hZ : BigOp P (fun N ω => CL * zbar N ω) (fun _ => 1) := by
    rcases hCL.eq_or_lt with h0 | hpos
    · intro M hM
      simp only [← h0, zero_mul, abs_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
        (Eventually.of_forall fun N => zero_le) ?_
      filter_upwards [hM.eventually_gt_atTop 0] with N hN
      apply le_of_eq; rw [measure_eq_zero_iff_ae_notMem.mpr]
      exact Eventually.of_forall fun ω h => by simp at h; linarith
    · refine BigOp.of_markov P (C := CL * Cz) (by positivity)
        (fun N ω => mul_nonneg hCL (hz0 N ω)) (fun N t ht => ?_)
      have := Hz N (t / CL) (by positivity)
      refine le_trans (measure_mono ?_) (this.trans (le_of_eq ?_))
      · intro ω hω
        simp only [Set.mem_setOf_eq] at hω ⊢
        rw [div_le_iff₀ hpos]; linarith
      · congr 1; field_simp
  have hT1 : BigOp P (fun N ω => CL * zbar N ω * I1 N ω) rN := BigOp.mul P hr hZ Hmc1
  have hT12 : BigOp P (fun N ω => CL * zbar N ω * I1 N ω + I2 N ω) (fun N => rN N + rN N) :=
    BigOp.add P hr hr hT1 Hmc2
  have hT3 : BigOp P (fun N ω => |A0 N ω - tgt N ω - B N|) ρ :=
    BigOp.of_le P (fun N ω => by simp) (BigOp.of_chebyshev P hCvar hρ ha ha0 Horacle)
  have hsum : BigOp P (fun N ω => (CL * zbar N ω * I1 N ω + I2 N ω) + |A0 N ω - tgt N ω - B N|)
      (fun N => 3 * ρ N) := by
    refine BigOp.mono P (fun N => ?_) (BigOp.add P (fun N => by linarith [hr N])
      (fun N => (hρ N).le) hT12 hT3)
    linarith [hrρ N]
  refine BigOp.of_const_mul P (by norm_num : (0:ℝ) < 3) (BigOp.of_le P (fun N ω => ?_) hsum)
  have hb := mean_bound (post N ω) (dist N ω) (Atil N ω) (A0 N ω) (zbar N ω) CL r0 (hdm N ω)
    (hd0 N ω) (hz0 N ω) hCL (hAi N ω) (hdi N ω) (Hstab N ω)
  have hnn : 0 ≤ CL * zbar N ω * I1 N ω + I2 N ω + |A0 N ω - tgt N ω - B N| := by
    have := hI1 N ω; have := hI2 N ω; have := hz0 N ω; positivity
  rw [abs_of_nonneg hnn]
  calc |∫ η, Atil N ω η ∂(post N ω) - tgt N ω - B N|
      = |(∫ η, Atil N ω η ∂(post N ω) - A0 N ω) + (A0 N ω - tgt N ω - B N)| := by ring_nf
    _ ≤ |∫ η, Atil N ω η ∂(post N ω) - A0 N ω| + |A0 N ω - tgt N ω - B N| := abs_add_le _ _
    _ ≤ _ := by simp only [I1, I2]; linarith [hb]

end Mean

end GscFpca
