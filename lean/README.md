# Lean verification of Appendix C (GSC-FPCA): convergence results

Machine-checked in Lean 4 (v4.37.0-rc1) with Mathlib (commit `02a839bc624a28155c9f37ede1e7945c955633f4`).
`lake build` completes with no errors and no `sorry`. Every theorem listed in `Check.lean` (45 headline
results) depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
About 4,300 lines in 20 modules.

Matrix norms are L2 operator norms, as in the paper. A bound λ_min(M) ≥ c is stated as
c‖v‖² ≤ ⟨v, Mv⟩ for all v. The model's moment assumptions are stated through linear forms:
E⟨a, α_i − ν_i⟩ = 0, E⟨a, α_i − ν_i⟩² = aᵀΣ_ia, E⟨b, ε_i⟩² = σ₀²‖b‖², together with independence.
These encode "mean ν_i, covariance Σ_i" and "independent errors with variance σ₀²".

## Prior mean zero (Sections "Setup" to "Rates and conditions for consistency")

| Paper | Lean | File |
|---|---|---|
| N* ≤ \|O\|, N* ≤ #units, h_N ≤ 1/m̲, w_N ≤ (N* m̲)⁻¹ | `Nstar_le_Osz`, `Nstar_le_card`, `hN_le`, `wN_le` | `Design` |
| Lemma Invariance | `predictor_invariant`, `variance_invariant` | `Algebra` |
| Lemma Oracle expansion: algebra, (eq:identity) | `avec_truth`, `oracle_expansion`, `oracle_identity` | `Algebra` |
| Lemma Oracle expansion: mean zero, uncorrelated, variance formula, Chebyshev | `unit_moments`, `oracle_chebyshev` | `OracleProb` |
| (eq:bias), (eq:var) | `TruthSetting.bias_unit`, `var_unit`; `bias_aggregate`, `var_aggregate` | `OracleBounds`, `Rate` |
| Lemma Stability (explicit constants C_Λ, C_M, C₁, C₂, C₃, C_L, r₀) | `stability`, `stability_variance` | `Lipschitz` |
| Lemma Stability with the hypothesis d(η,η⁰) < r (infimum over H) | `stability_dist` | `Alignment` |
| Theorem Rate: E ζ_i ≤ C and ζ̄_N = O_p(1) | `zeta_mean_bound`, `zbar_markov` | `ZetaBound`, `RateProb` |
| Theorem Rate: Chebyshev for the draws given η | `draw_chebyshev` | `RateProb` |
| Theorem Rate: for every M_N → ∞, Π_N(\|A^fit − θ_N − B_N\| ≥ M_Nρ_N) → 0 in probability | `rate_posterior` | `RateProb` |
| Theorem Rate: posterior median θ̂_N − θ_N − B_N = O_p(ρ_N) | `rate_median` | `RateProb` |
| Theorem Rate: posterior mean under (eq:meancond) | `mean_bound`, `rate_mean` | `RateMean` |
| Corollary When convergence occurs (a)–(d) | `regimes_a` … `regimes_d`, `bias_zero_of_nu_zero` | `Corollary` |
| Corollary (e): error formula, variance ≥ c‖R_iᵀf⁰‖², singular-value bound, variance ≤ C/m_i | `indiv_error`, `indiv_var_lower`, `RT_lower`, `indiv_var_upper` | `Corollary` |
| Proposition Sharpness | `sharp_formula`, `sharp_bounds`, `sharp_kappa`, `sharp_const_m` | `Sharp` |

## Separate prior mean ν (Section "A separate prior mean for treated scores")

| Paper | Lean | File |
|---|---|---|
| W_iF_i = I − R_i, (eq:varid), Woodbury (G is the GLS information) | `W_mul_F`, `varid`, `woodbury` | `NuAlgebra` |
| Lemma Invariance (ν): R ↦ HRH⁻¹, G ↦ H⁻ᵀGH⁻¹, χ ↦ H⁻ᵀχ, ν̂ ↦ Hν̂, ℓ ↦ H⁻ᵀℓ; predictor and ℓᵀG⁻¹ℓ unchanged | `Rmat_reparam`, `Gmat_reparam`, `chivec_reparam`, `nuhat_reparam`, `predictor_nu_invariant`, `ell_nu_invariant` | `NuAlgebra` |
| Lemma Oracle (ν): (eq:nuhat), expansion with T₄, T₄ as a sum over units | `nuhat_truth`, `oracle_expansion_nu`, `T4_repr` | `NuAlgebra` |
| Lemma Oracle (ν): ‖D⁰⁻¹(I−R)‖ ≤ d_min⁻¹, ‖ν*‖ ≤ ν̄/(γd_min), ‖ℓ‖ ≤ Ch_N, \|B^ν\| ≤ Ch_N max‖ν_i−ν*‖ | `TruthSetting.norm_DinvIR`, `PooledSetting.norm_nustar`, `norm_ell`, `bias_nu` | `NuBounds` |
| Lemma Oracle (ν): Var(T₄) ≤ C_Σℓᵀ(G⁰)⁻¹ℓ ≤ Ch_N²/N_tr, Chebyshev; h_N²/N_tr ≤ w_N | `T4_var_bound`, `T4_chebyshev`, `hN_sq_le` | `NuBounds`, `NuRate` |
| Lemma Stability (ν): λ_min(G) ≥ γN_tr/2, \|ŷ^{ν,η} − ŷ^{ν,η⁰}\| ≤ Cr(ζ_k + ζ̄_T/m_k), v_c^ν ≤ Cw_N | `G_bounds`, `stability_nu`, `stability_nu_variance` | `NuLipschitz` |
| Lemma Stability (ν) for the original representative | `stability_nu_dist` | `NuAlignment` |
| Theorem Rate (ν) | `aggregate_stability_nu`, `rate_nu` (+ `rate_median`, `rate_mean`) | `NuRate` |

## Sanity checks

- **Hypotheses not contradictory:** both sets of hypotheses can hold at the same time:
  - `Nonvacuous` gives an instance of the stability lemma's hypotheses.
  - `NonvacuousNu` gives an instance of Assumption "Pooled pre-period".
- **No errors in the paper:** the explicit constants and every inequality in the stability lemmas hold as written.

## What is not verified

- **Assumption "Component rate":** it remains an assumption. Propositions fixedq and fixedq-ν, which verify it, are not formalized.
- **Coverage results:** Lemmas lyapunov, lyapunov-ν and second, Theorems oracle, oracle-ν, coverage and coverage-ν, and Corollary realized. Mathlib has only the i.i.d. central limit theorem, so a triangular-array (Lyapunov) CLT would have to be built first.
- **Growing bases:** the paper claims no result here, so there is nothing to verify.
- **Modular assembly:** the top-level rate theorems (`rate_posterior`, `rate_nu`) take as hypotheses the conclusions of the lemmas listed above. Each of those lemmas is proved, but they are not composed into a single end-to-end statement about one probability model.
  - Inputs from the posterior's construction rather than from the model: the posterior draws are modelled as a Markov kernel given η, with mean Ã(η) and variance v(η), which is the working-model Gaussian conditional law in the paper.
  - Notation not joined in one place: the sum Σ_i Z_i in `oracle_chebyshev` (inner-product notation) and |O|(ε̄ − T₂ + T₃) in `oracle_expansion` (dot-product notation) are the same quantity written in two notations. Lean does not check that correspondence in one theorem.
- **Alignment step for ν:** `stability_nu_dist` takes the reparameterization H as given. The step from d(η,η⁰) < r to such an H is the same infimum argument as `exists_align`, which is not repeated for the multi-unit discrepancy.

## Running it

From this folder: `lake exe cache get && lake build`, then `lake env lean Check.lean` to print
the axioms each headline theorem depends on. `lakefile.toml` pins Mathlib to commit
`02a839bc624a28155c9f37ede1e7945c955633f4` (Lean toolchain in `lean-toolchain`).
