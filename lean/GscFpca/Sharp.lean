/-
GSC-FPCA, Appendix C, Proposition "Sharpness of the bias order" (prop:sharp).

k = 1, f⁰ ≡ 1, D⁰ = d, ν_i ≡ ν > 0, arbitrary m_i ≥ 1.  Then F_iᵀF_i = m_i,
Λ = σ₀²/d, M_i = m_i + Λ, R_i = M_i⁻¹Λ, c_i = n_i, and
  B_N = |O|⁻¹ Σ c_i R_i ν = (ν/|O|) Σ n_i σ₀²/(d m_i + σ₀²),
  ν σ₀²/(d+σ₀²) · h_N ≤ B_N ≤ ν σ₀²/d · h_N,
and Assumption (Informative pre-period) holds with κ̄ = 1: m_i / M_i ≤ 1.
-/
import GscFpca.Design

open Finset

namespace GscFpca

variable {ι : Type*} {s : Finset ι} {n m : ι → ℝ}

/-- R_i = Λ/(m_i+Λ) with Λ = σ₀²/d equals σ₀²/(d m_i + σ₀²). -/
lemma sharp_R (d σ2 mi : ℝ) (hd : 0 < d) (hσ : 0 < σ2) (hm : 1 ≤ mi) :
    (σ2 / d) / (mi + σ2 / d) = σ2 / (d * mi + σ2) := by
  have : 0 < mi := by linarith
  field_simp

/-- κ̄ = 1 works: m_i / λ_min(M_i) = m_i/(m_i + σ₀²/d) ≤ 1. -/
lemma sharp_kappa (d σ2 mi : ℝ) (hd : 0 < d) (hσ : 0 < σ2) (hm : 1 ≤ mi) :
    mi / (mi + σ2 / d) ≤ 1 := by
  have : 0 < σ2 / d := div_pos hσ hd
  rw [div_le_one (by linarith)]; linarith

/-- The bias in the sharpness example, B_N = |O|⁻¹ Σ_i c_i R_i ν with c_i = n_i. -/
noncomputable def sharpBias (s : Finset ι) (n m : ι → ℝ) (d σ2 ν : ℝ) : ℝ :=
  (∑ i ∈ s, n i * ((σ2 / d) / (m i + σ2 / d)) * ν) / Osz s n

theorem sharp_formula (d σ2 ν : ℝ) (hd : 0 < d) (hσ : 0 < σ2) (hm : ∀ i ∈ s, 1 ≤ m i) :
    sharpBias s n m d σ2 ν = ν / Osz s n * ∑ i ∈ s, n i * σ2 / (d * m i + σ2) := by
  unfold sharpBias
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sharp_R d σ2 (m i) hd hσ (hm i hi)]
  ring

theorem sharp_bounds (d σ2 ν : ℝ) (hd : 0 < d) (hσ : 0 < σ2) (hν : 0 < ν)
    (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) (hm : ∀ i ∈ s, 1 ≤ m i) :
    ν * σ2 / (d + σ2) * hN s n m ≤ sharpBias s n m d σ2 ν ∧
      sharpBias s n m d σ2 ν ≤ ν * σ2 / d * hN s n m := by
  have hO := Osz_pos hs hn
  rw [sharp_formula d σ2 ν hd hσ hm]
  unfold hN
  constructor
  · -- per unit: σ₀²/((d+σ₀²) m_i) ≤ σ₀²/(d m_i + σ₀²), since d m_i + σ₀² ≤ (d+σ₀²) m_i
    rw [← mul_div_assoc, Finset.mul_sum, div_mul_eq_mul_div, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hO.le
    apply Finset.sum_le_sum
    intro i hi
    have hmi := hm i hi; have hni := hn i hi
    have hmpos : 0 < m i := by linarith
    have h1 : d * m i + σ2 ≤ (d + σ2) * m i := by nlinarith
    have hpos : 0 < d * m i + σ2 := by positivity
    rw [show ν * σ2 / (d + σ2) * (n i / m i) = ν * (n i * σ2) / ((d + σ2) * m i) by
      field_simp]
    rw [show ν * (n i * σ2 / (d * m i + σ2)) = ν * (n i * σ2) / (d * m i + σ2) by ring]
    apply div_le_div_of_nonneg_left (by positivity) hpos h1
  · -- per unit: σ₀²/(d m_i + σ₀²) ≤ σ₀²/(d m_i)
    have eL : ν / Osz s n * ∑ i ∈ s, n i * σ2 / (d * m i + σ2) =
        (∑ i ∈ s, ν * (n i * σ2 / (d * m i + σ2))) / Osz s n := by
      rw [div_mul_eq_mul_div, Finset.mul_sum]
    have eR : ν * σ2 / d * ((∑ i ∈ s, n i / m i) / Osz s n) =
        (∑ i ∈ s, ν * σ2 / d * (n i / m i)) / Osz s n := by
      rw [← mul_div_assoc, Finset.mul_sum]
    rw [eL, eR]
    apply div_le_div_of_nonneg_right _ hO.le
    apply Finset.sum_le_sum
    intro i hi
    have hmi := hm i hi; have hni := hn i hi
    have hmpos : 0 < m i := by linarith
    rw [show ν * σ2 / d * (n i / m i) = ν * (n i * σ2) / (d * m i) by field_simp]
    rw [show ν * (n i * σ2 / (d * m i + σ2)) = ν * (n i * σ2) / (d * m i + σ2) by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- With m_i ≡ m and n_i arbitrary, B_N = ν σ₀² /(d m + σ₀²) ≠ 0 for every finite m. -/
theorem sharp_const_m (d σ2 ν mm : ℝ) (hd : 0 < d) (hσ : 0 < σ2) (hν : 0 < ν) (hmm : 1 ≤ mm)
    (hs : s.Nonempty) (hn : ∀ i ∈ s, 1 ≤ n i) :
    sharpBias s n (fun _ => mm) d σ2 ν = ν * σ2 / (d * mm + σ2) ∧
      sharpBias s n (fun _ => mm) d σ2 ν ≠ 0 := by
  have hO := Osz_pos hs hn
  have hval : sharpBias s n (fun _ => mm) d σ2 ν = ν * σ2 / (d * mm + σ2) := by
    rw [sharp_formula d σ2 ν hd hσ (fun _ _ => hmm)]
    rw [show (∑ i ∈ s, n i * σ2 / (d * mm + σ2)) = Osz s n * (σ2 / (d * mm + σ2)) by
      unfold Osz; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring]
    field_simp
  refine ⟨hval, ?_⟩
  rw [hval]
  have : 0 < d * mm + σ2 := by nlinarith
  positivity

end GscFpca
