module

public import KPZ.Defs.Sec09a.Setting
public import Mathlib.Probability.Moments.Variance
import KPZ.Proofs.Sec09a.ForecastTwo.Orthogonality
import KPZ.Proofs.Sec09a.SampledInterval.Average
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Data.Nat.ModEq

/-!
# Temporal orthogonality for a run of forecast tests

Tests whose locations have the same residue modulo the reveal length are
orthogonal. Equation (9.7) in the proof of Lemma 9.11 then bounds the
average pairing with the height.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- Average covariance bound for a test from the noise revealed by time
`k+d`, centred given the noise by time `k`. -/
public theorem forecastTwo_temporal_covariance {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) {a n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {F : Ω → ℝ} (hF : MemLp F 2 P) {V : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hVm : ∀ k ∈ Finset.Ico a (a + n), Measurable[noiseSigma ξ (timeSlab 0 ((k + d : ℕ) : ℝ))] (V k))
    (hV2 : ∀ k ∈ Finset.Ico a (a + n), MemLp (V k) 2 P)
    (hV0 : ∀ k ∈ Finset.Ico a (a + n),
      condExp (noiseSigma ξ (timeSlab 0 k)) P (V k) =ᵐ[P] 0)
    (hvar : ∀ k ∈ Finset.Ico a (a + n), (∫ ω, V k ω ^ 2 ∂P) ≤ B) :
    runAverage a n (fun k => ∫ ω, F ω * V k ω ∂P) ≤
      Real.sqrt (variance F P) * Real.sqrt ((d : ℝ) * B / n) := by
  let c (k : ℕ) : Fin d := ⟨k % d, Nat.mod_lt _ hd⟩
  have hmean (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) : (∫ ω, V k ω ∂P) = 0 := by
    rw [← integral_condExp (Foundations.Regional.noiseSigma_le hξ), integral_congr_ae (hV0 k hk)]
    exact integral_zero _ _
  have hfar (i : ℕ) (hi : i ∈ Finset.Ico a (a + n)) (j : ℕ) (hj : j ∈ Finset.Ico a (a + n))
      (hij : i < j) (hc : c i = c j) : (∫ ω, V i ω * V j ω ∂P) = 0 := by
    have hc' : i ≡ j [MOD d] := congrArg Fin.val hc
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hc'.dvd'
    have hfield : noiseSigma ξ (timeSlab 0 ((i + d : ℕ) : ℝ)) ≤ noiseSigma ξ (timeSlab 0 j) :=
      Foundations.Regional.noiseSigma_mono fun p hp =>
        ⟨⟨hp.1.1, hp.1.2.trans (by exact_mod_cast (show i + d ≤ j by omega))⟩, hp.2⟩
    exact forecastTwo_centered_product (Foundations.Regional.noiseSigma_le hξ)
      ((hVm i hi).mono hfield le_rfl).stronglyMeasurable.aestronglyMeasurable
      (hV2 i hi) (hV2 j hj) (hV0 j hj)
  have hc := forecastTwo_color_covariance (S := Finset.Ico a (a + n)) c hF hV2 hmean
    (fun i hi j hj hne heq => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hfar i hi j hj h heq
      · simpa only [mul_comm] using hfar j hj i hi h heq.symm)
  have hsum : (∑ k ∈ Finset.Ico a (a + n), ∫ ω, V k ω ^ 2 ∂P) ≤ (n : ℝ) * B := by
    rw [← SampledIntervalProof.sum_run_const a n B]
    exact Finset.sum_le_sum hvar
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound := hc.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum (by positivity)))
      (Real.sqrt_nonneg _))
  rw [Fintype.card_fin] at hbound
  unfold runAverage
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hN.le)).trans_eq ?_
  have hBd : 0 ≤ (d : ℝ) * B := mul_nonneg (by positivity) hB
  have heq : (d : ℝ) * ((n : ℝ) * B) = (d : ℝ) * B * n := by ring
  rw [heq, Real.sqrt_mul hBd, Real.sqrt_div hBd, ← mul_assoc, mul_comm ((n : ℝ)⁻¹),
    div_eq_mul_inv]
  have hsq := Real.sq_sqrt hN.le
  have hsq0 := (Real.sqrt_pos.mpr hN).ne'
  field_simp
  simp only [hsq]
  ring

end KPZ
