/-
GSC-FPCA, Appendix C, Theorem "Rate of convergence" (thm:supp-rate): the probabilistic argument.

Setting. Data live on (Ω, P) (the law given the design). For each N and data ω:
* `post N ω` is the posterior Π_N of the components η (a probability measure on Θ);
* `K N ω η` is the conditional law of the draw A^fit given η and the data (a Markov kernel);
  the joint posterior law of A^fit is Q = Π_N.bind K;
* `dist N ω η` = d(η, η⁰), `Atil N ω η` = Ã(η), `A0 N ω` = Ã⁰, `tgt N ω` = θ_N (or θ_N^†),
  `B N` = B_N, `zbar N ω` = ζ̄_N.

Inputs, each proved elsewhere or an assumption of the paper:
* (Hrate)  Assumption "Component rate": Π_N(d ≥ M_N r_N) → 0 in probability for every M_N → ∞.
* (Hstab)  Lemma "Stability" averaged over O (`stability_dist`, `aggregate_stability`):
           d(η,η⁰) < r ≤ r₀  ⇒  |Ã(η) − Ã⁰| ≤ C_L r ζ̄_N.
* (Hdraw)  Chebyshev for the draws given η, with v(η) ≤ C(w_N + |O|⁻¹) from Lemma "Stability"
           (`stability_variance`) and the σ²/|O| term for A^pred (`draw_chebyshev` below).
* (Horacle) Lemma "Oracle expansion" + Chebyshev (`oracle_chebyshev`, `var_aggregate`):
           P(|Ã⁰ − θ_N − B_N| ≥ t) ≤ C(|O|⁻¹ + w_N)/t².
* (Hz)     ζ̄_N = O_p(1) via Markov's inequality (`zbar_markov` below).

Conclusion (the theorem's three displays, in one form): for every M_N → ∞,
  Π_N(|A^fit − θ_N − B_N| ≥ M_N ρ_N) → 0 in probability, ρ_N = |O|^{-1/2} + w_N^{1/2} + r_N,
and for a posterior median θ̂_N:  θ̂_N − θ_N − B_N = O_p(ρ_N).
(With θ_N^† as target, Horacle holds with |O|⁻¹ dropped; the same proof then gives ρ_N^†.)
-/
import GscFpca.Rate
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ProbabilityTheory Filter Topology

namespace GscFpca

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `X_N = O_p(ρ_N)`: P(|X_N| ≥ M_N ρ_N) → 0 for every M_N → ∞ (the paper's usage). -/
def BigOp (P : Measure Ω) (X : ℕ → Ω → ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
    Tendsto (fun N => P {ω | M N * ρ N ≤ |X N ω|}) atTop (𝓝 0)

/-- Random probabilities p_N(ω) tend to 0 in P-probability. -/
def TendstoZeroInProb (P : Measure Ω) (p : ℕ → Ω → ENNReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N => P {ω | ENNReal.ofReal ε ≤ p N ω}) atTop (𝓝 0)

/-- Markov's inequality for ζ̄_N: if ζ̄ ≥ 0 and E ζ̄ ≤ C then P(ζ̄ ≥ t) ≤ C/t. -/
theorem zbar_markov (P : Measure Ω) [IsProbabilityMeasure P] (z : Ω → ℝ) (Cz : ℝ)
    (hz0 : ∀ ω, 0 ≤ z ω) (hzi : Integrable z P) (hE : ∫ ω, z ω ∂P ≤ Cz) (t : ℝ) (ht : 0 < t) :
    P {ω | t ≤ z ω} ≤ ENNReal.ofReal (Cz / t) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hz0) hzi t
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by
    have := (integral_nonneg hz0).trans hE; positivity)]
  rw [le_div_iff₀ ht, mul_comm]
  have : t * (P {ω | t ≤ z ω}).toReal = t * P.real {ω | t ≤ z ω} := rfl
  linarith

/-- Chebyshev for the posterior draw given η: if the conditional law of the draw has mean Ã(η)
and variance ≤ V, then K{|x − Ã(η)| ≥ b} ≤ V/b². -/
theorem draw_chebyshev (Q : Measure ℝ) [IsProbabilityMeasure Q] (Atil V b : ℝ) (hb : 0 < b)
    (hL : MemLp id 2 Q) (hmean : ∫ x, x ∂Q = Atil) (hvar : Var[id; Q] ≤ V) :
    Q {x | b ≤ |x - Atil|} ≤ ENNReal.ofReal (V / b ^ 2) := by
  have := meas_ge_le_variance_div_sq hL hb
  simp only [id] at this
  rw [hmean] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

section Main

variable (P : Measure Ω) [IsProbabilityMeasure P]
variable {Θ : Type*} [MeasurableSpace Θ]

/-- **Theorem "Rate of convergence", posterior statement.** -/
theorem rate_posterior
    (post : ℕ → Ω → Measure Θ) [hpost : ∀ N ω, IsProbabilityMeasure (post N ω)]
    (K : ℕ → Ω → Kernel Θ ℝ) [hK : ∀ N ω, IsMarkovKernel (K N ω)]
    (dist Atil : ℕ → Ω → Θ → ℝ) (hdm : ∀ N ω, Measurable (dist N ω))
    (A0 tgt zbar : ℕ → Ω → ℝ) (B : ℕ → ℝ)
    (rN wN Osz : ℕ → ℝ) (hr : ∀ N, 0 < rN N) (hr0 : Tendsto rN atTop (𝓝 0))
    (hw : ∀ N, 0 ≤ wN N) (hO : ∀ N, 0 < Osz N)
    (CL Cv Cvar Cz r0 : ℝ) (hCL : 0 < CL) (hCv : 0 ≤ Cv) (hCvar : 0 ≤ Cvar) (hCz : 0 ≤ Cz)
    (hr0pos : 0 < r0)
    (Hrate : ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
      TendstoZeroInProb P (fun N ω => post N ω {η | M N * rN N ≤ dist N ω η}))
    (Hstab : ∀ N ω η r, 0 < r → r ≤ r0 → dist N ω η < r →
      |Atil N ω η - A0 N ω| ≤ CL * r * zbar N ω)
    (Hdraw : ∀ N ω η, dist N ω η < r0 → ∀ b, 0 < b →
      K N ω η {x | b ≤ |x - Atil N ω η|} ≤ ENNReal.ofReal (Cv * (1 / Osz N + wN N) / b ^ 2))
    (Horacle : ∀ N t, 0 < t →
      P {ω | t ≤ |A0 N ω - tgt N ω - B N|} ≤ ENNReal.ofReal (Cvar * (1 / Osz N + wN N) / t ^ 2))
    (Hz : ∀ N t, 0 < t → P {ω | t ≤ zbar N ω} ≤ ENNReal.ofReal (Cz / t)) :
    let ρ := fun N => 1 / Real.sqrt (Osz N) + Real.sqrt (wN N) + rN N
    ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
      TendstoZeroInProb P (fun N ω =>
        ∫⁻ η, K N ω η {x | M N * ρ N ≤ |x - tgt N ω - B N|} ∂(post N ω)) := by
  intro ρ M hM ε hε
  -- basic facts about ρ
  have hρpos : ∀ N, 0 < ρ N := fun N => by
    have := hr N; have := Real.sqrt_nonneg (wN N); have := hO N
    simp only [ρ]; positivity
  have hρsq : ∀ N, 1 / Osz N + wN N ≤ ρ N ^ 2 := fun N => by
    have h1 : (1 / Real.sqrt (Osz N)) ^ 2 = 1 / Osz N := by
      rw [div_pow, Real.sq_sqrt (hO N).le]; ring
    have h2 : Real.sqrt (wN N) ^ 2 = wN N := Real.sq_sqrt (hw N)
    have a := Real.sqrt_nonneg (wN N)
    have b : 0 ≤ 1 / Real.sqrt (Osz N) := by positivity
    have c := (hr N).le
    simp only [ρ]; nlinarith
  have hrρ : ∀ N, rN N ≤ ρ N := fun N => by
    have := Real.sqrt_nonneg (wN N); have : 0 ≤ 1 / Real.sqrt (Osz N) := by
      have := hO N; positivity
    simp only [ρ]; linarith
  -- M' = min(√M, r_N^{-1/2}) → ∞, and r := M' r_N → 0
  set M' : ℕ → ℝ := fun N => min (Real.sqrt (M N)) (1 / Real.sqrt (rN N)) with hM'
  have hsqM : Tendsto (fun N => Real.sqrt (M N)) atTop atTop := Real.tendsto_sqrt_atTop.comp hM
  have hinvr : Tendsto (fun N => 1 / Real.sqrt (rN N)) atTop atTop := by
    have h1 : Tendsto (fun N => Real.sqrt (rN N)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => ?_⟩
      · have := (Real.continuous_sqrt.tendsto 0).comp hr0
        rw [Real.sqrt_zero] at this; exact this
      · exact Real.sqrt_pos.mpr (hr N)
    refine (tendsto_inv_nhdsGT_zero.comp h1).congr ?_
    intro N; simp [one_div]
  have hM'top : Tendsto M' atTop atTop := by
    rw [tendsto_atTop]
    intro b
    exact ((tendsto_atTop.1 hsqM b).and (tendsto_atTop.1 hinvr b)).mono
      fun N h => le_min h.1 h.2
  have hM'pos : ∀ᶠ N in atTop, 0 < M' N := hM'top.eventually_gt_atTop 0
  have hMpos : ∀ᶠ N in atTop, 1 ≤ M N := hM.eventually_ge_atTop 1
  set r : ℕ → ℝ := fun N => M' N * rN N with hrdef
  have hr_le : ∀ N, 0 ≤ M N → r N ≤ Real.sqrt (rN N) := fun N hMN => by
    have hs := Real.sqrt_pos.mpr (hr N)
    have : M' N ≤ 1 / Real.sqrt (rN N) := min_le_right _ _
    calc r N = M' N * rN N := rfl
      _ ≤ 1 / Real.sqrt (rN N) * rN N := by gcongr; exact (hr N).le
      _ = Real.sqrt (rN N) := by
          field_simp; rw [Real.sq_sqrt (hr N).le]
  have hsqr0 : Tendsto (fun N => Real.sqrt (rN N)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hr0
    rw [Real.sqrt_zero] at this; exact this
  have hr_small : ∀ᶠ N in atTop, Real.sqrt (rN N) ≤ r0 :=
    hsqr0.eventually (ge_mem_nhds hr0pos)
  -- the three exceptional data events
  set G1 : ℕ → Set Ω := fun N =>
    {ω | ENNReal.ofReal (ε / 2) ≤ post N ω {η | M' N * rN N ≤ dist N ω η}}
  set G2 : ℕ → Set Ω := fun N => {ω | M N * ρ N / (3 * CL * r N) ≤ zbar N ω}
  set G3 : ℕ → Set Ω := fun N => {ω | M N * ρ N / 3 ≤ |A0 N ω - tgt N ω - B N|}
  have hG1 : Tendsto (fun N => P (G1 N)) atTop (𝓝 0) := Hrate M' hM'top (ε / 2) (by linarith)
  -- bounds for G2 and G3
  have hG2le : ∀ᶠ N in atTop, P (G2 N) ≤ ENNReal.ofReal (3 * CL * Cz / Real.sqrt (M N)) := by
    filter_upwards [hM'pos, hMpos] with N h1 h2
    have hrpos : 0 < r N := mul_pos h1 (hr N)
    have ht : 0 < M N * ρ N / (3 * CL * r N) := by
      have := hρpos N; positivity
    refine (Hz N _ ht).trans (ENNReal.ofReal_le_ofReal ?_)
    -- Cz / (Mρ/(3 CL r)) = 3 CL Cz r/(Mρ) ≤ 3 CL Cz M'/M ≤ 3 CL Cz/√M
    have hsM : 0 < Real.sqrt (M N) := Real.sqrt_pos.mpr (by linarith)
    have hM'le : M' N ≤ Real.sqrt (M N) := min_le_left _ _
    have hrr : r N ≤ M' N * ρ N := by
      simp only [hrdef]; exact mul_le_mul_of_nonneg_left (hrρ N) h1.le
    have hMsq : Real.sqrt (M N) * Real.sqrt (M N) = M N := Real.mul_self_sqrt (by linarith)
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by have := hρpos N; positivity) hsM]
    have hρ := hρpos N
    calc Cz * (3 * CL * r N) * Real.sqrt (M N)
        ≤ Cz * (3 * CL * (M' N * ρ N)) * Real.sqrt (M N) := by gcongr
      _ ≤ Cz * (3 * CL * (Real.sqrt (M N) * ρ N)) * Real.sqrt (M N) := by gcongr
      _ = 3 * CL * Cz * (M N * ρ N) := by linear_combination (3 * CL * Cz * ρ N) * hMsq
  have hG3le : ∀ᶠ N in atTop, P (G3 N) ≤ ENNReal.ofReal (9 * Cvar / M N ^ 2) := by
    filter_upwards [hMpos] with N h2
    have ht : 0 < M N * ρ N / 3 := by have := hρpos N; positivity
    refine (Horacle N _ ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hρ := hρpos N
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hρsq N
    calc Cvar * (1 / Osz N + wN N) * M N ^ 2 ≤ Cvar * ρ N ^ 2 * M N ^ 2 := by gcongr
      _ = 9 * Cvar * (M N * ρ N / 3) ^ 2 := by ring
  -- the deterministic inclusion
  have hsmall : Tendsto (fun N => 9 * Cv / M N ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun N => M N ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hM
    exact tendsto_const_nhds.div_atTop this
  have hsmall' : ∀ᶠ N in atTop, 9 * Cv / M N ^ 2 < ε / 2 :=
    hsmall.eventually (gt_mem_nhds (by linarith))
  have hincl : ∀ᶠ N in atTop,
      {ω | ENNReal.ofReal ε ≤ ∫⁻ η, K N ω η {x | M N * ρ N ≤ |x - tgt N ω - B N|} ∂(post N ω)}
        ⊆ G1 N ∪ G2 N ∪ G3 N := by
    filter_upwards [hM'pos, hMpos, hr_small, hsmall'] with N h1 h2 h3 h4
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, G1, G2, G3, Set.mem_setOf_eq, not_le] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    have hrpos : 0 < r N := mul_pos h1 (hr N)
    have hrr0 : r N ≤ r0 := (hr_le N (by linarith)).trans h3
    have hρ := hρpos N
    have hb : 0 < M N * ρ N / 3 := by positivity
    -- CL r ζ̄ < Mρ/3
    have c2' : CL * r N * zbar N ω < M N * ρ N / 3 := by
      rw [lt_div_iff₀ (by positivity)] at c2
      nlinarith
    -- pointwise bound on the kernel
    have hpt : ∀ η, K N ω η {x | M N * ρ N ≤ |x - tgt N ω - B N|} ≤
        Set.indicator {η | r N ≤ dist N ω η} 1 η + ENNReal.ofReal (9 * Cv / M N ^ 2) := by
      intro η
      by_cases hd : r N ≤ dist N ω η
      · rw [Set.indicator_of_mem (show η ∈ {η | r N ≤ dist N ω η} from hd)]
        exact le_add_right prob_le_one
      · push_neg at hd
        rw [Set.indicator_of_notMem (show η ∉ {η | r N ≤ dist N ω η} from not_le.mpr hd),
          zero_add]
        have hst := Hstab N ω η (r N) hrpos hrr0 hd
        have hsub : {x | M N * ρ N ≤ |x - tgt N ω - B N|} ⊆
            {x | M N * ρ N / 3 ≤ |x - Atil N ω η|} := by
          intro x hx
          simp only [Set.mem_setOf_eq] at hx ⊢
          by_contra hlt; push_neg at hlt
          have : |x - tgt N ω - B N| < M N * ρ N := by
            calc |x - tgt N ω - B N|
                = |(x - Atil N ω η) + (Atil N ω η - A0 N ω) + (A0 N ω - tgt N ω - B N)| := by
                  ring_nf
              _ ≤ |x - Atil N ω η| + |Atil N ω η - A0 N ω| + |A0 N ω - tgt N ω - B N| :=
                  abs_add_three _ _ _
              _ < M N * ρ N / 3 + M N * ρ N / 3 + M N * ρ N / 3 := by
                  have := c3; linarith
              _ = M N * ρ N := by ring
          linarith
        refine (measure_mono hsub).trans ((Hdraw N ω η (hd.trans_le hrr0) _ hb).trans ?_)
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := hρsq N
        calc Cv * (1 / Osz N + wN N) * M N ^ 2 ≤ Cv * ρ N ^ 2 * M N ^ 2 := by gcongr
          _ = 9 * Cv * (M N * ρ N / 3) ^ 2 := by ring
    have hint : ∫⁻ η, K N ω η {x | M N * ρ N ≤ |x - tgt N ω - B N|} ∂(post N ω) ≤
        post N ω {η | r N ≤ dist N ω η} + ENNReal.ofReal (9 * Cv / M N ^ 2) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_one (measurableSet_le measurable_const (hdm N ω))]
    have hlt : post N ω {η | r N ≤ dist N ω η} + ENNReal.ofReal (9 * Cv / M N ^ 2) <
        ENNReal.ofReal ε := by
      calc post N ω {η | r N ≤ dist N ω η} + ENNReal.ofReal (9 * Cv / M N ^ 2)
          < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add c1 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h4)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    exact absurd (hω.trans hint) (not_le.mpr hlt)
  -- conclude
  have hbound : ∀ᶠ N in atTop,
      P {ω | ENNReal.ofReal ε ≤
        ∫⁻ η, K N ω η {x | M N * ρ N ≤ |x - tgt N ω - B N|} ∂(post N ω)} ≤
      P (G1 N) + ENNReal.ofReal (3 * CL * Cz / Real.sqrt (M N)) +
        ENNReal.ofReal (9 * Cvar / M N ^ 2) := by
    filter_upwards [hincl, hG2le, hG3le] with N h1 h2 h3
    calc _ ≤ P (G1 N ∪ G2 N ∪ G3 N) := measure_mono h1
      _ ≤ P (G1 N) + P (G2 N) + P (G3 N) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add le_rfl h2) h3
  have hlim : Tendsto (fun N => P (G1 N) + ENNReal.ofReal (3 * CL * Cz / Real.sqrt (M N)) +
      ENNReal.ofReal (9 * Cvar / M N ^ 2)) atTop (𝓝 0) := by
    have t2 : Tendsto (fun N => 3 * CL * Cz / Real.sqrt (M N)) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop hsqM
    have t3 : Tendsto (fun N => 9 * Cvar / M N ^ 2) atTop (𝓝 0) := by
      have : Tendsto (fun N => M N ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hM
      exact tendsto_const_nhds.div_atTop this
    have t2' := ENNReal.tendsto_ofReal t2
    have t3' := ENNReal.tendsto_ofReal t3
    simp only [ENNReal.ofReal_zero] at t2' t3'
    simpa using (hG1.add t2').add t3'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => zero_le) hbound

/-- **Posterior median.** Under the hypotheses of `rate_posterior`, any posterior median θ̂_N of
A^fit satisfies θ̂_N − θ_N − B_N = O_p(ρ_N). -/
theorem rate_median
    (post : ℕ → Ω → Measure Θ) [hpost : ∀ N ω, IsProbabilityMeasure (post N ω)]
    (K : ℕ → Ω → Kernel Θ ℝ) [hK : ∀ N ω, IsMarkovKernel (K N ω)]
    (tgt med : ℕ → Ω → ℝ) (B : ℕ → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ N, 0 < ρ N)
    (hmed : ∀ N ω, (1 / 2 : ENNReal) ≤ (post N ω).bind (K N ω) (Set.Iic (med N ω)) ∧
      (1 / 2 : ENNReal) ≤ (post N ω).bind (K N ω) (Set.Ici (med N ω)))
    (hrate : ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
      TendstoZeroInProb P (fun N ω =>
        ∫⁻ η, K N ω η {x | M N * ρ N ≤ |x - tgt N ω - B N|} ∂(post N ω))) :
    BigOp P (fun N ω => med N ω - tgt N ω - B N) ρ := by
  intro M hM
  have hM2 : Tendsto (fun N => M N / 2) atTop atTop := hM.atTop_div_const two_pos
  have h := hrate (fun N => M N / 2) hM2 (1 / 2) one_half_pos
  have hMpos : ∀ᶠ N in atTop, 0 < M N := hM.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hMpos] with N hMN
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hlt
  push_neg at hlt
  set Q := (post N ω).bind (K N ω)
  haveI : IsProbabilityMeasure Q := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (K N ω).measurable.aemeasurable]
    simp
  set c := tgt N ω + B N
  set bad := {x : ℝ | M N / 2 * ρ N ≤ |x - tgt N ω - B N|}
  have hbadm : MeasurableSet bad :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_id.sub_const _).sub_const _))
  have hQbad : Q bad = ∫⁻ η, K N ω η bad ∂(post N ω) :=
    Measure.bind_apply hbadm (K N ω).measurable.aemeasurable
  rw [← hQbad] at hlt
  -- Q(Icc) ≥ Q(badᶜ) = 1 − Q(bad) > 1/2
  have hsub : badᶜ ⊆ Set.Icc (c - M N / 2 * ρ N) (c + M N / 2 * ρ N) := by
    intro x hx
    simp only [bad, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hx
    rw [show x - tgt N ω - B N = x - c by simp only [c]; ring] at hx
    constructor <;> linarith [abs_lt.mp hx]
  have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [hhalf] at hlt
  have hI : (1 / 2 : ENNReal) < Q (Set.Icc (c - M N / 2 * ρ N) (c + M N / 2 * ρ N)) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have hsum := measure_add_measure_compl (μ := Q) hbadm
    rw [measure_univ] at hsum
    by_contra hle; push_neg at hle
    have : Q bad + Q badᶜ < 1 := by
      calc Q bad + Q badᶜ < 1 / 2 + Q badᶜ := ENNReal.add_lt_add_right (measure_ne_top _ _) hlt
        _ ≤ 1 / 2 + 1 / 2 := add_le_add le_rfl hle
        _ = 1 := ENNReal.add_halves 1
    rw [hsum] at this; exact lt_irrefl _ this
  have hm := median_mem Q (med N ω) _ _ (hmed N ω).1 (hmed N ω).2 hI
  have : |med N ω - tgt N ω - B N| ≤ M N / 2 * ρ N := by
    rw [show med N ω - tgt N ω - B N = med N ω - c by simp only [c]; ring]
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
  have := hρ N
  nlinarith

end Main

end GscFpca
