/-
GSC-FPCA, Appendix C, Theorem "Rate of convergence" (thm:supp-rate): the deterministic steps.

The theorem's proof combines three pieces with the triangle inequality and then passes to a
posterior median. We formalize:
1. aggregation of the per-observation stability bound into |Ã(η) − Ã⁰| ≤ C_L r ζ̄_N;
2. aggregation of the per-unit bias and variance bounds into |B_N| ≤ C ν̄ h_N and
   |O|⁻² Σ_i q_i ≤ C w_N  (eq:bias, eq:var);
3. the posterior union bound: on E_N = {d(η,η⁰) < r}, if C_L r ζ̄ ≤ a and
   |Ã⁰ − θ − B_N| ≤ c, then
     Π(|A^fit − θ − B_N| ≥ a + b + c) ≤ Π(d ≥ r) + Π(|A^fit − Ã(η)| ≥ b);
4. "If the posterior mass of an interval exceeds 1/2, the posterior median lies in it."
The probabilistic inputs (Π(d ≥ M_N r_N) → 0, Chebyshev's inequality for the middle term,
ζ̄_N = O_p(1), and the O_p bookkeeping over M_N → ∞) are not formalized; they enter as the
terms on the right-hand side of (3).
-/
import GscFpca.Design
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open Finset MeasureTheory

namespace GscFpca

section Aggregate

variable {ι J : Type*} (s : Finset ι) (O : ι → Finset J)

/-- (1) If |ŷ^η − ŷ^{η⁰}| ≤ C_L r ζ_i at every (i,j) ∈ O, then
|Ã(η) − Ã⁰| = ||O|⁻¹ Σ (ŷ^η − ŷ^{η⁰})| ≤ C_L r ζ̄_N, ζ̄_N = |O|⁻¹ Σ_i n_i ζ_i. -/
theorem aggregate_stability (dif : ι → J → ℝ) (ζ : ι → ℝ) (CLr : ℝ)
    (hO : 0 < ∑ i ∈ s, ((O i).card : ℝ))
    (hb : ∀ i ∈ s, ∀ j ∈ O i, |dif i j| ≤ CLr * ζ i) :
    |(∑ i ∈ s, ∑ j ∈ O i, dif i j) / ∑ i ∈ s, ((O i).card : ℝ)| ≤
      CLr * ((∑ i ∈ s, ((O i).card : ℝ) * ζ i) / ∑ i ∈ s, ((O i).card : ℝ)) := by
  rw [abs_div, abs_of_pos hO, mul_div_assoc', div_le_div_iff_of_pos_right hO]
  calc |∑ i ∈ s, ∑ j ∈ O i, dif i j| ≤ ∑ i ∈ s, |∑ j ∈ O i, dif i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ O i, |dif i j| := sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ s, ∑ _j ∈ O i, CLr * ζ i := sum_le_sum (fun i hi => sum_le_sum (hb i hi))
    _ = CLr * ∑ i ∈ s, ((O i).card : ℝ) * ζ i := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; simp; ring

end Aggregate

section BiasVar

variable {ι : Type*} {s : Finset ι} {n m : ι → ℝ}

/-- (2a) |B_N| ≤ K ν̄ h_N from per-unit bounds |b_i| ≤ K ν̄ n_i/m_i (eq:bias). -/
theorem bias_aggregate (b : ι → ℝ) (K νbar : ℝ) (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i)
    (hb : ∀ i ∈ s, |b i| ≤ K * νbar * (n i / m i)) :
    |(∑ i ∈ s, b i) / Osz s n| ≤ K * νbar * hN s n m := by
  have hO := Osz_pos hs hn
  unfold hN
  rw [abs_div, abs_of_pos hO, mul_div_assoc', div_le_div_iff_of_pos_right hO, mul_sum]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hb)

/-- (2b) |O|⁻² Σ_i q_i ≤ K w_N from per-unit bounds q_i ≤ K n_i²/m_i (eq:var), and likewise
v_c(η) ≤ C w_N in the stability lemma. -/
theorem var_aggregate (q : ι → ℝ) (K : ℝ) (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i)
    (hq : ∀ i ∈ s, q i ≤ K * (n i ^ 2 / m i)) :
    (∑ i ∈ s, q i) / (Osz s n) ^ 2 ≤ K * wN s n m := by
  have hO := Osz_pos hs hn
  unfold wN
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), mul_sum]
  exact sum_le_sum hq

end BiasVar

section Posterior

variable {Θ : Type*} [MeasurableSpace Θ]

/-- (3) The union bound at the heart of Theorem "Rate of convergence".
`Pi` is the posterior Π (joint law of η, α*, ε̃ given the data); `dist θ = d(η, η⁰)`,
`Atil θ = Ã(η)`, `Afit θ = A^fit`; `A0 = Ã⁰`, `target = θ_N` (or θ_N^†), `B = B_N`. -/
theorem posterior_union_bound (Pi : Measure Θ) (dist Atil Afit : Θ → ℝ)
    (A0 target B r a b c : ℝ)
    (hstab : ∀ x, dist x < r → |Atil x - A0| ≤ a)
    (horacle : |A0 - target - B| ≤ c) :
    Pi {x | a + b + c ≤ |Afit x - target - B|} ≤
      Pi {x | r ≤ dist x} + Pi {x | b ≤ |Afit x - Atil x|} := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x hx
  simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := hstab x h1
  have : |Afit x - target - B| < a + b + c := by
    calc |Afit x - target - B| = |(Afit x - Atil x) + (Atil x - A0) + (A0 - target - B)| := by
          ring_nf
      _ ≤ |Afit x - Atil x| + |Atil x - A0| + |A0 - target - B| := abs_add_three _ _ _
      _ < b + a + c := by linarith
      _ = a + b + c := by ring
  linarith

/-- (4) If a probability measure on ℝ gives an interval [lo, hi] mass > 1/2, every median of it
lies in [lo, hi]. (Used to pass from the posterior of A^fit to its posterior median θ̂_N.) -/
theorem median_mem (Pi : Measure ℝ) [IsProbabilityMeasure Pi] (med lo hi : ℝ)
    (hmed1 : (1 / 2 : ENNReal) ≤ Pi (Set.Iic med)) (hmed2 : (1 / 2 : ENNReal) ≤ Pi (Set.Ici med))
    (hI : (1 / 2 : ENNReal) < Pi (Set.Icc lo hi)) : lo ≤ med ∧ med ≤ hi := by
  constructor
  · by_contra hlt
    push_neg at hlt
    have hdisj : Disjoint (Set.Iic med) (Set.Icc lo hi) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact absurd (lt_of_le_of_lt (Set.mem_Iic.mp hx) hlt) (not_lt.mpr hx'.1)
    have hsum := measure_union hdisj measurableSet_Icc (μ := Pi)
    have hle : Pi (Set.Iic med ∪ Set.Icc lo hi) ≤ 1 := prob_le_one
    rw [hsum] at hle
    have : (1 / 2 : ENNReal) + 1 / 2 < Pi (Set.Iic med) + Pi (Set.Icc lo hi) :=
      ENNReal.add_lt_add_of_le_of_lt (by norm_num) hmed1 hI
    rw [ENNReal.add_halves] at this
    exact absurd hle (not_le.mpr this)
  · by_contra hlt
    push_neg at hlt
    have hdisj : Disjoint (Set.Ici med) (Set.Icc lo hi) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact absurd (lt_of_lt_of_le hlt (Set.mem_Ici.mp hx)) (not_lt.mpr hx'.2)
    have hsum := measure_union hdisj measurableSet_Icc (μ := Pi)
    have hle : Pi (Set.Ici med ∪ Set.Icc lo hi) ≤ 1 := prob_le_one
    rw [hsum] at hle
    have : (1 / 2 : ENNReal) + 1 / 2 < Pi (Set.Ici med) + Pi (Set.Icc lo hi) :=
      ENNReal.add_lt_add_of_le_of_lt (by norm_num) hmed2 hI
    rw [ENNReal.add_halves] at this
    exact absurd hle (not_le.mpr this)

end Posterior

end GscFpca
