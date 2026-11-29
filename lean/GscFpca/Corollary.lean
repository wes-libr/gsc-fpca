/-
GSC-FPCA, Appendix C, Corollary "When convergence occurs" (cor:regimes).

Under Theorem "Rate of convergence", θ̂_N − θ_N − B_N = O_p(ρ_N) (`rate_median`), with B_N a
deterministic function of the design. Along a sequence with ρ_N → 0:
(a) θ̂_N − θ_N → 0 in probability  ⟺  B_N → 0;
(b) ν_i ≡ 0 ⇒ B_N = 0 ⇒ θ̂_N − θ_N = O_p(ρ_N), for any m_i ≥ 1;
(c) |B_N| ≤ C ν̄ h_N ⇒ θ̂_N − θ_N = O_p(ρ_N + ν̄ h_N); consistent if h_N → 0;
(d) B_N ↛ 0 ⇒ θ̂_N − θ_N does not → 0 in probability, while θ̂_N − θ_N − B_N → 0;
(e) individual counterfactuals: error f⁰(t)ᵀ(a_i(η⁰) − α_i) = −f⁰(t)ᵀR_iα_i + f⁰(t)ᵀW_iε_i^pre,
    variance f⁰(t)ᵀ(R_iΣ_iR_iᵀ + σ₀²W_iW_iᵀ)f⁰(t) ≥ c‖R_iᵀf⁰(t)‖² when Σ_i ⪰ cI, with
    ‖R_iᵀx‖ ≥ σ₀²/{d_max λ_max(M_i⁰)} ‖x‖ and λ_max(M_i⁰) ≤ m_i f̄² + σ₀²/d_min; and the variance
    is ≤ C/m_i when λ_min(F_i⁰ᵀF_i⁰) ≥ λ m_i.
-/
import GscFpca.RateProb
import GscFpca.OracleBounds
import GscFpca.OracleProb
import GscFpca.Algebra

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace GscFpca

section Regimes

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- X_N → 0 in probability. -/
def TendstoInProb (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N => P {ω | ε ≤ |X N ω|}) atTop (𝓝 0)

/-- O_p(ρ_N) with ρ_N → 0 implies convergence to 0 in probability. -/
lemma BigOp.tendstoInProb {X : ℕ → Ω → ℝ} {ρ : ℕ → ℝ} (h : BigOp P X ρ) (hρ : ∀ N, 0 < ρ N)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) : TendstoInProb P X := by
  intro ε hε
  have hM : Tendsto (fun N => ε / ρ N) atTop atTop := by
    have h1 : Tendsto ρ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hρ0, Eventually.of_forall hρ⟩
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hε
  have := h _ hM
  refine this.congr (fun N => ?_)
  congr 1; ext ω
  simp only [Set.mem_setOf_eq, div_mul_cancel₀ ε (hρ N).ne']

/-- (c) O_p(ρ_N) plus a deterministic term bounded by C s_N is O_p(ρ_N + s_N). -/
lemma BigOp.add_det {Y : ℕ → Ω → ℝ} {ρ s b : ℕ → ℝ} {C : ℝ} (h : BigOp P Y ρ)
    (hs : ∀ N, 0 ≤ s N) (hb : ∀ N, |b N| ≤ C * s N) :
    BigOp P (fun N ω => Y N ω + b N) (fun N => ρ N + s N) := by
  intro M hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h M hM)
    (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hM.eventually_ge_atTop C] with N hN
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have h1 : |Y N ω + b N| ≤ |Y N ω| + |b N| := abs_add_le _ _
  have h2 : C * s N ≤ M N * s N := mul_le_mul_of_nonneg_right hN (hs N)
  nlinarith [hb N]

/-- (a, ⇐) If X − B = O_p(ρ), ρ → 0 and B → 0 then X → 0 in probability. -/
theorem consistent_of_bias_tendsto {X : ℕ → Ω → ℝ} {B ρ : ℕ → ℝ}
    (h : BigOp P (fun N ω => X N ω - B N) ρ) (hρ : ∀ N, 0 < ρ N)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0)) : TendstoInProb P X := by
  intro ε hε
  have h1 := BigOp.tendstoInProb P h hρ hρ0 (ε / 2) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun N => zero_le) ?_
  have hB' : ∀ᶠ N in atTop, |B N| < ε / 2 := by
    have := hB.abs
    simpa using this.eventually (gt_mem_nhds (by simpa using (by linarith : (0:ℝ) < ε / 2)))
  filter_upwards [hB'] with N hN
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have := abs_sub_abs_le_abs_sub (X N ω) (B N)
  linarith

/-- (a, ⇒) If X → 0 and X − B → 0 in probability, with B deterministic, then B → 0. -/
theorem bias_tendsto_of_consistent {X : ℕ → Ω → ℝ} {B : ℕ → ℝ}
    (hX : TendstoInProb P X) (hXB : TendstoInProb P (fun N ω => X N ω - B N)) :
    Tendsto B atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := hX (ε / 2) (by linarith)
  have h2 := hXB (ε / 2) (by linarith)
  have h12 := h1.add h2
  rw [add_zero] at h12
  have hev : ∀ᶠ N in atTop, P {ω | ε / 2 ≤ |X N ω|} + P {ω | ε / 2 ≤ |X N ω - B N|} < 1 :=
    h12.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun N hN => ?_⟩
  have hlt := hN0 N hN
  -- some ω lies outside both bad events
  have hne : ({ω | ε / 2 ≤ |X N ω|} ∪ {ω | ε / 2 ≤ |X N ω - B N|})ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have : P Set.univ ≤ P {ω | ε / 2 ≤ |X N ω|} + P {ω | ε / 2 ≤ |X N ω - B N|} := by
      rw [← hemp]; exact measure_union_le _ _
    rw [measure_univ] at this
    exact absurd hlt (not_lt.mpr this)
  obtain ⟨ω, hω⟩ := hne
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hω
  rw [Real.dist_eq, sub_zero]
  have := abs_sub (X N ω) (X N ω - B N)
  calc |B N| = |X N ω - (X N ω - B N)| := by ring_nf
    _ ≤ |X N ω| + |X N ω - B N| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hω.1 hω.2
    _ = ε := by ring

/-- (a) The equivalence. -/
theorem regimes_a {X : ℕ → Ω → ℝ} {B ρ : ℕ → ℝ}
    (h : BigOp P (fun N ω => X N ω - B N) ρ) (hρ : ∀ N, 0 < ρ N)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    TendstoInProb P X ↔ Tendsto B atTop (𝓝 0) :=
  ⟨fun hX => bias_tendsto_of_consistent P hX (BigOp.tendstoInProb P h hρ hρ0),
   fun hB => consistent_of_bias_tendsto P h hρ hρ0 hB⟩

/-- (b) No latent selection: B_N = 0 gives θ̂_N − θ_N = O_p(ρ_N). -/
theorem regimes_b {X : ℕ → Ω → ℝ} {B ρ : ℕ → ℝ}
    (h : BigOp P (fun N ω => X N ω - B N) ρ) (hB : ∀ N, B N = 0) : BigOp P X ρ := by
  simpa [hB] using h

/-- (c) |B_N| ≤ C ν̄ h_N gives θ̂_N − θ_N = O_p(ρ_N + ν̄ h_N). -/
theorem regimes_c {X : ℕ → Ω → ℝ} {B ρ hN : ℕ → ℝ} {C νbar : ℝ} (hν : 0 ≤ νbar)
    (h : BigOp P (fun N ω => X N ω - B N) ρ) (hh : ∀ N, 0 ≤ hN N)
    (hB : ∀ N, |B N| ≤ C * (νbar * hN N)) :
    BigOp P X (fun N => ρ N + νbar * hN N) := by
  have := BigOp.add_det P h (fun N => mul_nonneg hν (hh N)) hB
  simpa using this

/-- (d) Non-vanishing bias: no consistency, but θ̂_N − θ_N − B_N → 0 in probability. -/
theorem regimes_d {X : ℕ → Ω → ℝ} {B ρ : ℕ → ℝ}
    (h : BigOp P (fun N ω => X N ω - B N) ρ) (hρ : ∀ N, 0 < ρ N)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) (hB : ¬ Tendsto B atTop (𝓝 0)) :
    ¬ TendstoInProb P X ∧ TendstoInProb P (fun N ω => X N ω - B N) :=
  ⟨fun hX => hB ((regimes_a P h hρ hρ0).mp hX), BigOp.tendstoInProb P h hρ hρ0⟩

/-- B_N = 0 when every ν_i = 0 (the bias formula B_N = |O|⁻¹ Σ c_iᵀR_iν_i). -/
lemma bias_zero_of_nu_zero {ι κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset ι)
    (c : ι → EuclideanSpace ℝ κ) (R : ι → Matrix κ κ ℝ) (Osz : ℝ) :
    (∑ i ∈ s, ⟪c i, act (R i) 0⟫) / Osz = 0 := by
  simp [act_def]

end Regimes

section Individual

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [Fintype P] [DecidableEq P] [Nonempty P]

/-- (e) Lower bound on the smallest singular value of R_iᵀ:
‖R_iᵀx‖ ≥ σ₀²/{d_max(m_i f̄² + σ₀²/d_min)} ‖x‖, using λ_max(D⁰) ≤ d_max (‖D⁰‖ ≤ d_max). -/
theorem RT_lower {F0 : Matrix P κ ℝ} {D0 : Matrix κ κ ℝ} {σ02 fbar dmin dmax kap : ℝ}
    (h : TruthSetting F0 D0 σ02 fbar dmin kap) (hdmax : 0 < dmax) (hD : ‖D0‖ ≤ dmax)
    (rows0 : ∀ j, ‖(toLp 2 (F0 j) : EuclideanSpace ℝ κ)‖ ≤ fbar) (x : EuclideanSpace ℝ κ) :
    σ02 / (dmax * (Fintype.card P * fbar ^ 2 + σ02 / dmin)) * ‖x‖ ≤
      ‖act ((F0ᵀ * F0 + σ02 • D0⁻¹)⁻¹ * (σ02 • D0⁻¹))ᵀ x‖ := by
  set M := F0ᵀ * F0 + σ02 • D0⁻¹
  have hdm := h.dmin_pos; have hσ := h.σ02_pos; have hm := h.mR_ge_one; have hfb := h.fbar_nn
  have hMu := h.M0_unit
  have hDu := h.D0_unit
  -- ‖M‖ ≤ m f̄² + σ₀²/d_min
  have hF : ‖F0‖ ≤ Real.sqrt (Fintype.card P) * fbar := norm_le_of_rows F0 hfb rows0
  have hMn : ‖M‖ ≤ Fintype.card P * fbar ^ 2 + σ02 / dmin := by
    calc ‖M‖ ≤ ‖F0ᵀ * F0‖ + ‖σ02 • D0⁻¹‖ := norm_add_le _ _
      _ ≤ ‖F0‖ * ‖F0‖ + σ02 * (1 / dmin) := by
          apply add_le_add
          · calc ‖F0ᵀ * F0‖ ≤ ‖F0ᵀ‖ * ‖F0‖ := l2_opNorm_mul _ _
              _ = ‖F0‖ * ‖F0‖ := by rw [norm_transpose]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
            exact mul_le_mul_of_nonneg_left h.norm_D0inv hσ.le
      _ ≤ (Real.sqrt (Fintype.card P) * fbar) * (Real.sqrt (Fintype.card P) * fbar) +
          σ02 * (1 / dmin) := by gcongr
      _ = Fintype.card P * fbar ^ 2 + σ02 / dmin := by
          rw [show (Real.sqrt (Fintype.card P) * fbar) * (Real.sqrt (Fintype.card P) * fbar) =
            Real.sqrt (Fintype.card P) ^ 2 * fbar ^ 2 by ring, Real.sq_sqrt (by positivity)]
          ring
  have hMpos : 0 < Fintype.card P * fbar ^ 2 + σ02 / dmin := by positivity
  -- Rᵀ = σ₀² D⁻¹ M⁻¹ (M, D symmetric)
  have hRT : ((M⁻¹ * (σ02 • D0⁻¹)))ᵀ = σ02 • (D0⁻¹ * M⁻¹) := by
    rw [transpose_mul, transpose_smul, transpose_nonsing_inv, h.D0s, transpose_nonsing_inv,
      h.M0_symm, Matrix.smul_mul]
  rw [hRT]
  set y := act M⁻¹ x
  have hy : act M y = x := act_inv_cancel hMu x
  have hxy : ‖x‖ ≤ ‖M‖ * ‖y‖ := by rw [← hy]; exact norm_act_le _ _
  set z := act D0⁻¹ y
  have hz : act D0 z = y := act_inv_cancel hDu y
  have hyz : ‖y‖ ≤ dmax * ‖z‖ := by
    rw [← hz]; exact (norm_act_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hval : act (σ02 • (D0⁻¹ * M⁻¹)) x = σ02 • z := by
    rw [act_smul, act_mul]
  rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  have h1 : ‖x‖ ≤ (Fintype.card P * fbar ^ 2 + σ02 / dmin) * (dmax * ‖z‖) :=
    hxy.trans (mul_le_mul hMn hyz (norm_nonneg _) hMpos.le)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

/-- (e) Variance lower bound: if Σ ⪰ c I then cᵀ(RΣRᵀ + σ₀²WWᵀ)c ≥ c₀ ‖Rᵀc‖². -/
theorem indiv_var_lower (R : Matrix κ κ ℝ) (W : Matrix κ P ℝ) (Sig : Matrix κ κ ℝ) (σ2 c0 : ℝ)
    (hσ : 0 ≤ σ2) (hSig : ∀ v : EuclideanSpace ℝ κ, c0 * ‖v‖ ^ 2 ≤ ⟪v, act Sig v⟫)
    (f : EuclideanSpace ℝ κ) :
    c0 * ‖act Rᵀ f‖ ^ 2 ≤ ⟪f, act (R * Sig * Rᵀ + σ2 • (W * Wᵀ)) f⟫ := by
  have e1 : ⟪f, act (R * Sig * Rᵀ) f⟫ = ⟪act Rᵀ f, act Sig (act Rᵀ f)⟫ := by
    rw [act_mul, act_mul, ← inner_act_transpose R f]
  have e2 : ⟪f, act (W * Wᵀ) f⟫ = ‖act Wᵀ f‖ ^ 2 := by
    rw [act_mul, ← inner_act_transpose W f, real_inner_self_eq_norm_sq]
  rw [act_add, act_smul, inner_add_right, real_inner_smul_right, e1, e2]
  have := hSig (act Rᵀ f)
  nlinarith [sq_nonneg ‖act Wᵀ f‖, mul_nonneg hσ (sq_nonneg ‖act Wᵀ f‖)]

/-- (e) Individual counterfactual error at η⁰: f⁰(t)ᵀ(a_i − α_i) = −f⁰(t)ᵀR_iα_i + f⁰(t)ᵀW_iε. -/
theorem indiv_error (F : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (σ2 : ℝ)
    (hM : IsUnit (Mmat F D σ2).det) (α : κ → ℝ) (ε : P → ℝ) (φ : κ → ℝ) :
    φ ⬝ᵥ (avec F D σ2 (F *ᵥ α + ε) - α) =
      -(φ ⬝ᵥ (Rmat F D σ2 *ᵥ α)) + φ ⬝ᵥ (Wmat F D σ2 *ᵥ ε) := by
  rw [avec_truth F D σ2 hM α ε]
  simp only [dotProduct_add, dotProduct_sub]
  ring

/-- (e) The variance is O(1/m_i) when λ_min(F⁰ᵀF⁰) ≥ λ m_i:
f⁰ᵀ(RΣRᵀ + σ₀²WWᵀ)f⁰ ≤ f̄²(Σ̄σ₀⁴/(d_min²λ²) + σ₀²/λ)/m_i. -/
theorem indiv_var_upper {F0 : Matrix P κ ℝ} {D0 : Matrix κ κ ℝ} {σ02 fbar dmin kap lam Sbar : ℝ}
    (h : TruthSetting F0 D0 σ02 fbar dmin kap) (hlam : 0 < lam)
    (hFF : ∀ v : EuclideanSpace ℝ κ, lam * Fintype.card P * ‖v‖ ^ 2 ≤ ⟪v, act (F0ᵀ * F0) v⟫)
    (Sig : Matrix κ κ ℝ) (hSig : ‖Sig‖ ≤ Sbar) (f : EuclideanSpace ℝ κ) (hf : ‖f‖ ≤ fbar) :
    let M := F0ᵀ * F0 + σ02 • D0⁻¹
    let R := M⁻¹ * (σ02 • D0⁻¹)
    let W := M⁻¹ * F0ᵀ
    ⟪f, act (R * Sig * Rᵀ + σ02 • (W * Wᵀ)) f⟫ ≤
      fbar ^ 2 * (Sbar * σ02 ^ 2 / (dmin ^ 2 * lam ^ 2) + σ02 / lam) / Fintype.card P := by
  intro M R W
  have hdm := h.dmin_pos; have hσ := h.σ02_pos; have hm := h.mR_ge_one; have hfb := h.fbar_nn
  set mR : ℝ := ((Fintype.card P : ℕ) : ℝ) with hmR
  have hS0 : 0 ≤ Sbar := le_trans (norm_nonneg _) hSig
  -- λ_min(M) ≥ λ m since σ₀²D⁻¹ ⪰ 0
  have hMq : ∀ v : EuclideanSpace ℝ κ, (lam * mR) * ‖v‖ ^ 2 ≤ ⟪v, act M v⟫ := by
    intro v
    have := hFF v
    have h2 := h.Lam0_psd v
    simp only [M, act_add, inner_add_right]; linarith
  have hMinv : ‖M⁻¹‖ ≤ 1 / (lam * mR) := norm_inv_le_of_quad (by positivity) hMq
  have hW2 : ‖W‖ ^ 2 ≤ 1 / (lam * mR) :=
    (norm_W_sq_le F0 (σ02 • D0⁻¹) h.Lam0_psd h.M0_unit h.M0_symm).trans hMinv
  have hR : ‖R‖ ≤ σ02 / (dmin * lam * mR) := by
    calc ‖R‖ ≤ ‖M⁻¹‖ * ‖σ02 • D0⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ (1 / (lam * mR)) * (σ02 * (1 / dmin)) := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
          exact mul_le_mul_of_nonneg_left h.norm_D0inv hσ.le
      _ = σ02 / (dmin * lam * mR) := by field_simp
  have hA : ‖R * Sig * Rᵀ + σ02 • (W * Wᵀ)‖ ≤
      (σ02 / (dmin * lam * mR)) ^ 2 * Sbar + σ02 * (1 / (lam * mR)) := by
    calc ‖R * Sig * Rᵀ + σ02 • (W * Wᵀ)‖ ≤ ‖R * Sig * Rᵀ‖ + ‖σ02 • (W * Wᵀ)‖ := norm_add_le _ _
      _ ≤ (‖R‖ * ‖Sig‖) * ‖R‖ + σ02 * ‖W‖ ^ 2 := by
          apply add_le_add
          · calc ‖R * Sig * Rᵀ‖ ≤ ‖R * Sig‖ * ‖Rᵀ‖ := l2_opNorm_mul _ _
              _ ≤ (‖R‖ * ‖Sig‖) * ‖R‖ := by
                  rw [norm_transpose]; gcongr; exact l2_opNorm_mul _ _
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
            apply mul_le_mul_of_nonneg_left _ hσ.le
            calc ‖W * Wᵀ‖ ≤ ‖W‖ * ‖Wᵀ‖ := l2_opNorm_mul _ _
              _ = ‖W‖ ^ 2 := by rw [norm_transpose]; ring
      _ ≤ (σ02 / (dmin * lam * mR) * Sbar) * (σ02 / (dmin * lam * mR)) +
          σ02 * (1 / (lam * mR)) := by
          gcongr
      _ = (σ02 / (dmin * lam * mR)) ^ 2 * Sbar + σ02 * (1 / (lam * mR)) := by ring
  have hq := abs_quad_le (R * Sig * Rᵀ + σ02 • (W * Wᵀ)) f
  have hf2 : ‖f‖ ^ 2 ≤ fbar ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
  have hm2 : (σ02 / (dmin * lam * mR)) ^ 2 * Sbar ≤ Sbar * σ02 ^ 2 / (dmin ^ 2 * lam ^ 2) / mR := by
    have hmpos : 0 < mR := by linarith
    have e1 : (σ02 / (dmin * lam * mR)) ^ 2 * Sbar =
        (Sbar * σ02 ^ 2 / (dmin ^ 2 * lam ^ 2)) / mR ^ 2 := by field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left (by positivity) hmpos (by nlinarith)
  calc ⟪f, act (R * Sig * Rᵀ + σ02 • (W * Wᵀ)) f⟫
      ≤ ‖R * Sig * Rᵀ + σ02 • (W * Wᵀ)‖ * ‖f‖ ^ 2 := le_trans (le_abs_self _) hq
    _ ≤ (Sbar * σ02 ^ 2 / (dmin ^ 2 * lam ^ 2) / mR + σ02 * (1 / (lam * mR))) * fbar ^ 2 := by
        have hmpos : 0 < mR := by linarith
        exact mul_le_mul (by linarith) hf2 (sq_nonneg _) (by positivity)
    _ = fbar ^ 2 * (Sbar * σ02 ^ 2 / (dmin ^ 2 * lam ^ 2) + σ02 / lam) / mR := by
        have hmpos : 0 < mR := by linarith
        field_simp

end Individual

end GscFpca
