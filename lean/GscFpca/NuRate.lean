/-
GSC-FPCA, Appendix C, Theorem "Rate of convergence (ν)" (thm:supp-rate-nu).

The paper: "Follow the proof of Theorem (Rate) with A^{fit,ν}, A^{pred,ν}, Ã^ν. By Lemma
Stability (ν), |Ã^ν(η) − Ã^{ν,0}| ≤ C r(ζ̄_N + h_N ζ̄_T) on E_N, and ζ̄_T = O_p(1). ...
Lemma Oracle (ν), Chebyshev's inequality, and h_N²/N_tr ≤ w_N bound Ã^{ν,0} − θ_N − B^ν_N."

Here: (1) averaging the per-observation bound of `stability_nu` gives the C r(ζ̄_N + h_N ζ̄_T)
form; (2) the oracle tail bound for Ã^{ν,0} − θ − B^ν is assembled from the Chebyshev bounds
for ε̄ − T₂ + T₃ (`oracle_chebyshev`) and for T₄ (`T4_var_bound`), with h_N²/N_tr ≤ w_N
(`hN_sq_le`); (3) ζ̄_N + h_N ζ̄_T = O_p(1) by Markov; then `rate_posterior` and `rate_median`
give the theorem for the posterior and the posterior median θ̂^ν_N.
-/
import GscFpca.NuLipschitz
import GscFpca.RateProb
import GscFpca.RateMean

open MeasureTheory ProbabilityTheory Filter Topology

namespace GscFpca

variable {Ω : Type*} [MeasurableSpace Ω]

/-- P(|X + Y| ≥ t) ≤ P(|X| ≥ t/2) + P(|Y| ≥ t/2). -/
lemma tail_add (P : Measure Ω) (X Y : Ω → ℝ) (t : ℝ) :
    P {ω | t ≤ |X ω + Y ω|} ≤ P {ω | t / 2 ≤ |X ω|} + P {ω | t / 2 ≤ |Y ω|} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
  by_contra hc; push_neg at hc
  have := abs_add_le (X ω) (Y ω)
  linarith [hc.1, hc.2]

/-- (1) Averaging the bound of Lemma Stability (ν):
|O|⁻¹ Σ_{(i,j)∈O} |d_ij| with |d_ij| ≤ C r(ζ_i + ζ̄_T/m_i) is ≤ C r(ζ̄_N + ζ̄_T h_N). -/
theorem aggregate_stability_nu {ι J : Type*} (s : Finset ι) (O : ι → Finset J)
    (dif : ι → J → ℝ) (ζ m : ι → ℝ) (ζT C r : ℝ)
    (hO : 0 < ∑ i ∈ s, ((O i).card : ℝ))
    (hb : ∀ i ∈ s, ∀ j ∈ O i, |dif i j| ≤ C * r * (ζ i + ζT / m i)) :
    let Osz := ∑ i ∈ s, ((O i).card : ℝ)
    |(∑ i ∈ s, ∑ j ∈ O i, dif i j) / Osz| ≤
      C * r * ((∑ i ∈ s, ((O i).card : ℝ) * ζ i) / Osz +
        ζT * ((∑ i ∈ s, ((O i).card : ℝ) / m i) / Osz)) := by
  intro Osz
  have := aggregate_stability s O dif (fun i => ζ i + ζT / m i) (C * r) hO hb
  refine this.trans (le_of_eq ?_)
  congr 1
  rw [mul_div_assoc', ← add_div]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

section Rate

variable (P : Measure Ω) [IsProbabilityMeasure P]
variable {Θ : Type*} [MeasurableSpace Θ]

/-- **Theorem "Rate of convergence (ν)".** -/
theorem rate_nu
    (post : ℕ → Ω → Measure Θ) [∀ N ω, IsProbabilityMeasure (post N ω)]
    (K : ℕ → Ω → Kernel Θ ℝ) [∀ N ω, IsMarkovKernel (K N ω)]
    (dist Atil : ℕ → Ω → Θ → ℝ) (hdm : ∀ N ω, Measurable (dist N ω))
    (A0 tgt zN zT : ℕ → Ω → ℝ) (B : ℕ → ℝ)
    (rN wN Osz hNN Ntr : ℕ → ℝ) (hr : ∀ N, 0 < rN N) (hr0 : Tendsto rN atTop (𝓝 0))
    (hw : ∀ N, 0 ≤ wN N) (hO : ∀ N, 0 < Osz N) (hh0 : ∀ N, 0 ≤ hNN N) (hh1 : ∀ N, hNN N ≤ 1)
    (hNtr : ∀ N, 0 < Ntr N) (hhw : ∀ N, hNN N ^ 2 / Ntr N ≤ wN N)
    (CL Cv C123 C4 Cz r0 : ℝ) (hCL : 0 < CL) (hCv : 0 ≤ Cv) (hC123 : 0 ≤ C123) (hC4 : 0 ≤ C4)
    (hCz : 0 ≤ Cz) (hr0pos : 0 < r0)
    (Hrate : ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
      TendstoZeroInProb P (fun N ω => post N ω {η | M N * rN N ≤ dist N ω η}))
    -- Lemma Stability (ν), averaged (`stability_nu`, `aggregate_stability_nu`)
    (Hstab : ∀ N ω η r, 0 < r → r ≤ r0 → dist N ω η < r →
      |Atil N ω η - A0 N ω| ≤ CL * r * (zN N ω + zT N ω * hNN N))
    -- Chebyshev for the draws, v^ν(η) ≤ Cv(|O|⁻¹ + w_N) (`stability_variance`,
    -- `stability_nu_variance`, `draw_chebyshev`)
    (Hdraw : ∀ N ω η, dist N ω η < r0 → ∀ b, 0 < b →
      K N ω η {x | b ≤ |x - Atil N ω η|} ≤ ENNReal.ofReal (Cv * (1 / Osz N + wN N) / b ^ 2))
    -- Lemma Oracle (ν): Ã^{ν,0} − θ − B^ν = (ε̄ − T₂ + T₃) − T₄, with Chebyshev bounds
    -- (`oracle_chebyshev`, `var_aggregate`; `T4_var_bound`)
    (X123 X4 : ℕ → Ω → ℝ) (hsplit : ∀ N ω, A0 N ω - tgt N ω - B N = X123 N ω - X4 N ω)
    (H123 : ∀ N t, 0 < t →
      P {ω | t ≤ |X123 N ω|} ≤ ENNReal.ofReal (C123 * (1 / Osz N + wN N) / t ^ 2))
    (H4 : ∀ N t, 0 < t → P {ω | t ≤ |X4 N ω|} ≤ ENNReal.ofReal (C4 * (hNN N ^ 2 / Ntr N) / t ^ 2))
    -- ζ̄_N, ζ̄_T = O_p(1) (`zeta_mean_bound`, `zbar_markov`)
    (hz0 : ∀ N ω, 0 ≤ zN N ω) (hzT0 : ∀ N ω, 0 ≤ zT N ω)
    (HzN : ∀ N t, 0 < t → P {ω | t ≤ zN N ω} ≤ ENNReal.ofReal (Cz / t))
    (HzT : ∀ N t, 0 < t → P {ω | t ≤ zT N ω} ≤ ENNReal.ofReal (Cz / t)) :
    let ρ := fun N => 1 / Real.sqrt (Osz N) + Real.sqrt (wN N) + rN N
    ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
      TendstoZeroInProb P (fun N ω =>
        ∫⁻ η, K N ω η {x | M N * ρ N ≤ |x - tgt N ω - B N|} ∂(post N ω)) := by
  intro ρ
  -- the oracle tail bound
  have Horacle : ∀ N t, 0 < t → P {ω | t ≤ |A0 N ω - tgt N ω - B N|} ≤
      ENNReal.ofReal (4 * (C123 + C4) * (1 / Osz N + wN N) / t ^ 2) := by
    intro N t ht
    have hO' : 0 < 1 / Osz N := by have := hO N; positivity
    have e : {ω | t ≤ |A0 N ω - tgt N ω - B N|} = {ω | t ≤ |X123 N ω + (-X4 N ω)|} := by
      ext ω; simp only [Set.mem_setOf_eq]; rw [hsplit N ω, sub_eq_add_neg]
    rw [e]
    refine (tail_add P _ _ t).trans ?_
    have h1 := H123 N (t / 2) (by positivity)
    have h2 := H4 N (t / 2) (by positivity)
    simp only [abs_neg] at h2 ⊢
    refine (add_le_add h1 h2).trans ?_
    have hOw : 0 ≤ 1 / Osz N + wN N := by linarith [hw N]
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg hC123 hOw) (sq_nonneg _))
      (div_nonneg (mul_nonneg hC4 (div_nonneg (sq_nonneg _) (hNtr N).le)) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hw4 : C4 * (hNN N ^ 2 / Ntr N) ≤ C4 * (1 / Osz N + wN N) :=
      mul_le_mul_of_nonneg_left (by linarith [hhw N]) hC4
    have ht2 : 0 < (t / 2) ^ 2 := by positivity
    rw [← add_div, div_le_div_iff₀ ht2 (by positivity)]
    nlinarith [mul_nonneg hC123 hO'.le, hw N]
  -- the O_p(1) term ζ̄_N + h_N ζ̄_T
  have Hz : ∀ N t, 0 < t → P {ω | t ≤ zN N ω + zT N ω * hNN N} ≤ ENNReal.ofReal (4 * Cz / t) := by
    intro N t ht
    have hsub : {ω | t ≤ zN N ω + zT N ω * hNN N} ⊆ {ω | t / 2 ≤ zN N ω} ∪ {ω | t / 2 ≤ zT N ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
      by_contra hc; push_neg at hc
      have : zT N ω * hNN N ≤ zT N ω := by
        have := hzT0 N ω; nlinarith [hh1 N, hh0 N]
      linarith [hc.1, hc.2]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (HzN N (t / 2) (by positivity)) (HzT N (t / 2) (by positivity))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show Cz / (t / 2) + Cz / (t / 2) = 4 * Cz / t by field_simp; ring]
  exact rate_posterior P post K dist Atil hdm A0 tgt (fun N ω => zN N ω + zT N ω * hNN N) B
    rN wN Osz hr hr0 hw hO CL Cv (4 * (C123 + C4)) (4 * Cz) r0 hCL hCv (by positivity)
    (by positivity) hr0pos Hrate Hstab Hdraw Horacle Hz

end Rate

section T4

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {Pr : Measure Ω} [IsProbabilityMeasure Pr]
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {P : ι → Type*} [∀ i, Fintype (P i)]
  [∀ i, DecidableEq (P i)] [∀ i, Nonempty (P i)]

/-- **Var(T_4N | design) ≤ C h_N²/N_tr, via Chebyshev.** With b = (D⁰)⁻¹(G⁰)⁻¹ℓ,
T₄ = ℓᵀ(ν̂⁰ − ν*) = Σ_{i∈T} [bᵀ(I−R_i)(α_i − ν_i) + bᵀW_iε_i] (by (eq:nuhat) and symmetry of
D⁰, G⁰), and under the model's moment assumptions and Σ_i ⪯ C_Σ D⁰,
P(|T₄| ≥ t) ≤ C_Σ‖ℓ‖²/(γN_tr t²); with ‖ℓ‖ ≤ C h_N (`PooledSetting.norm_ell`) this is the
bound C h_N²/(N_tr t²) used in `rate_nu`. -/
theorem T4_chebyshev {T : Finset ι} {F0 : ∀ i, Matrix (P i) κ ℝ} {D0 : Matrix κ κ ℝ}
    {σ02 fbar dmin kap γ : ℝ} (hpool : PooledSetting T F0 D0 σ02 fbar dmin kap γ)
    (Sig : ι → Matrix κ κ ℝ) (CS : ℝ) (hCS : 1 ≤ CS)
    (hSig : ∀ i ∈ T, ∀ v : EuclideanSpace ℝ κ, ⟪v, act (Sig i) v⟫ ≤ CS * ⟪v, act D0 v⟫)
    (ℓ : EuclideanSpace ℝ κ)
    (α : ι → Ω → EuclideanSpace ℝ κ) (ν : ι → EuclideanSpace ℝ κ)
    (ε : ∀ i, Ω → EuclideanSpace ℝ (P i))
    (hα : ∀ i, Measurable (α i)) (hε : ∀ i, Measurable (ε i))
    (hαm : ∀ i a, ∫ ω, ⟪a, α i ω - ν i⟫ ∂Pr = 0)
    (hαv : ∀ i a, ∫ ω, ⟪a, α i ω - ν i⟫ ^ 2 ∂Pr = ⟪a, act (Sig i) a⟫)
    (hαL : ∀ i a, MemLp (fun ω => ⟪a, α i ω - ν i⟫) 2 Pr)
    (hεm : ∀ i b, ∫ ω, ⟪b, ε i ω⟫ ∂Pr = 0)
    (hεv : ∀ i b, ∫ ω, ⟪b, ε i ω⟫ ^ 2 ∂Pr = σ02 * ‖b‖ ^ 2)
    (hεL : ∀ i b, MemLp (fun ω => ⟪b, ε i ω⟫) 2 Pr)
    (iαε : ∀ i, IndepFun (α i) (ε i) Pr)
    (iunits : iIndepFun (fun i ω => (α i ω, ε i ω)) Pr) (t : ℝ) (ht : 0 < t) :
    let b := act (D0⁻¹ * (Gmat T F0 D0 σ02)⁻¹) ℓ
    Pr {ω | t ≤ |∑ i ∈ T, (⟪b, act (1 - Rmat (F0 i) D0 σ02) (α i ω - ν i)⟫ +
        ⟪b, act (Wmat (F0 i) D0 σ02) (ε i ω)⟫)|} ≤
      ENNReal.ofReal (CS * ‖ℓ‖ ^ 2 / (γ * T.card) / t ^ 2) := by
  intro b
  have hunits3 : iIndepFun (fun i ω => (α i ω, ε i ω, (0 : ℝ))) Pr := by
    have := iunits.comp (fun i (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ (P i)) => (p.1, p.2, (0:ℝ)))
      (fun i => measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact this
  have hO := oracle_chebyshev (Pr := Pr) T α ν Sig ε (fun _ _ => (0 : ℝ)) σ02 (fun _ => 0)
    (fun _ => b) (fun i => -Wmat (F0 i) D0 σ02) (fun i => 1 - Rmat (F0 i) D0 σ02)
    hα hε (fun _ => measurable_const) hαm hαv hαL hεm hεv hεL (fun _ => by simp)
    (fun _ => by simp) (fun _ => MemLp.zero') iαε (fun i => indepFun_const_right _ _)
    (fun i => indepFun_const_right _ _) hunits3 1 t one_pos ht
  simp only at hO
  obtain ⟨-, -, hcheb⟩ := hO
  have hset : {ω | t ≤ |∑ i ∈ T, (⟪b, act (1 - Rmat (F0 i) D0 σ02) (α i ω - ν i)⟫ +
      ⟪b, act (Wmat (F0 i) D0 σ02) (ε i ω)⟫)|} =
      {ω | t ≤ |(∑ i ∈ T, ((0:ℝ) - ⟪b, act (-Wmat (F0 i) D0 σ02) (ε i ω)⟫ +
        ⟪b, act (1 - Rmat (F0 i) D0 σ02) (α i ω - ν i)⟫)) / 1|} := by
    ext ω
    simp only [Set.mem_setOf_eq, div_one]
    have hs : ∑ i ∈ T, (⟪b, act (1 - Rmat (F0 i) D0 σ02) (α i ω - ν i)⟫ +
        ⟪b, act (Wmat (F0 i) D0 σ02) (ε i ω)⟫) =
        ∑ i ∈ T, ((0:ℝ) - ⟪b, act (-Wmat (F0 i) D0 σ02) (ε i ω)⟫ +
          ⟪b, act (1 - Rmat (F0 i) D0 σ02) (α i ω - ν i)⟫) := by
      apply Finset.sum_congr rfl; intro i _
      have : act (-Wmat (F0 i) D0 σ02) (ε i ω) = -act (Wmat (F0 i) D0 σ02) (ε i ω) := by
        simp [act_def, neg_mulVec]
      rw [this, inner_neg_right]; ring
    rw [hs]
  rw [hset]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hv := hpool.T4_var_bound Sig CS hCS hSig ℓ
  simp only at hv
  have hsum : ∑ i ∈ T, (σ02 * (0:ℝ) + ⟪b, act (σ02 • (-Wmat (F0 i) D0 σ02 *
      (-Wmat (F0 i) D0 σ02)ᵀ) + (1 - Rmat (F0 i) D0 σ02) * Sig i *
        (1 - Rmat (F0 i) D0 σ02)ᵀ) b⟫) =
      ∑ i ∈ T, ⟪b, act ((1 - Rmat (F0 i) D0 σ02) * Sig i * (1 - Rmat (F0 i) D0 σ02)ᵀ +
        σ02 • (Wmat (F0 i) D0 σ02 * (Wmat (F0 i) D0 σ02)ᵀ)) b⟫ := by
    apply Finset.sum_congr rfl; intro i _
    rw [mul_zero, zero_add, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm]
  rw [hsum, one_pow, one_mul]
  exact div_le_div_of_nonneg_right hv (sq_nonneg t)

end T4

end GscFpca
