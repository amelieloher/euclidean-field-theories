module

public import Phi44.Proofs.S12.OneForm.WeightedApproximation
import Phi44.Proofs.S12.OneForm.Estimate
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

/-! The drift is square integrable on the weak (W^{1,2}) domain in (e.oneform). -/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

@[expose] noncomputable def driftWeight (H : (X → ℝ) → ℝ) (z : X → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ j, (sitePartial j H z)^2)

theorem driftWeightSq (H : (X → ℝ) → ℝ) (z : X → ℝ) :
    driftWeight H z ^ 2 = 1 + ∑ j, (sitePartial j H z)^2 := by
  refine Real.sq_sqrt (add_nonneg zero_le_one ?_)
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem driftWeightPositive (H : (X → ℝ) → ℝ) (z : X → ℝ) :
    0 < driftWeight H z :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem driftWeightContinuous {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) :
    Continuous (driftWeight H) :=
  Real.continuous_sqrt.comp (continuous_const.add
    (continuous_finsetSum _ fun i _ => (smoothPartial hH i).continuous.pow 2))

private theorem smoothWeightEstimate {H : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ} {C : ℝ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    [IsFiniteMeasure (gibbsLaw H)]
    (hTrace : ∀ z, (∑ i, sitePartial i (sitePartial i H) z) ≤
      C + (1 / 4) * ∑ i, (sitePartial i H z)^2) :
    (∫ z, ‖driftWeight H z • a z‖ ^ 2 ∂gibbsLaw H) ≤
      (1 + 2 * C) * (∫ z, ‖a z‖ ^ 2 ∂gibbsLaw H) +
        8 * ∑ i, ∫ z, ‖partialAt a i z‖ ^ 2 ∂gibbsLaw H := by
  have he (z : X → ℝ) : ‖driftWeight H z • a z‖ ^ 2 =
      ‖a z‖ ^ 2 + (∑ i, (sitePartial i H z)^2) * ‖a z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, driftWeightSq, add_mul, one_mul]
  let q := fun z => ∑ i, (sitePartial i H z)^2
  have hf : Continuous (fun z => ‖a z‖ ^ 2) := ha.continuous.norm.pow 2
  have hfc : HasCompactSupport (fun z => ‖a z‖ ^ 2) :=
    hac.mono fun z hz hzero => hz (by simp [hzero])
  have hq : Continuous q := continuous_finsetSum _ fun i _ => (smoothPartial hH i).continuous.pow _
  simp_rw [he]
  have hi : Integrable (fun z => q z * ‖a z‖ ^ 2) (gibbsLaw H) :=
    (hq.mul hf).integrable_of_hasCompactSupport hfc.mul_left
  rw [integral_add (hf.integrable_of_hasCompactSupport hfc) hi]
  have he' := smoothDriftEstimate hH ha hac hTrace
  linarith only [he']

private theorem compactWeightEstimate {H : (X → ℝ) → ℝ} {C : ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    (hTrace : ∀ z, (∑ i, sitePartial i (sitePartial i H) z) ≤
      C + (1 / 4) * ∑ i, (sitePartial i H z)^2)
    {a : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (ha : IsWeakGrad (gibbsLaw H) a G)
    (hac : HasCompactSupport a) (hGc : ∀ i, HasCompactSupport (fun z => G z i)) :
    MemLp (fun z => driftWeight H z • a z) 2 (gibbsLaw H) ∧
      (∫ z, ‖driftWeight H z • a z‖ ^ 2 ∂gibbsLaw H) ≤
        (1 + 2 * C) * (∫ z, ‖a z‖ ^ 2 ∂gibbsLaw H) +
          8 * ∑ i, ∫ z, ‖G z i‖ ^ 2 ∂gibbsLaw H := by
  have := hd.isProbabilityMeasure
  let ρ := fun n => (mollifier n).normed (volume : Measure (X → ℝ))
  have haV := gibbsMemLpCompact hH.continuous hd ha.1 hac
  have hGV (i : X) := gibbsMemLpCompact hH.continuous hd (ha.2.1 i) (hGc i)
  obtain ⟨hm, hg, ht⟩ := compactMollifyLimit hH.continuous hd (driftWeightContinuous hH) haV hac
  obtain ⟨hf, hfa, htf⟩ := compactMollifyLimit (p := fun _ => 1) hH.continuous hd
    continuous_const haV hac
  choose hGN hGa htG using fun i => compactMollifyLimit (p := fun _ => 1) hH.continuous hd
    continuous_const (hGV i) (hGc i)
  have ht₁ := tendstoIntegralNormSq hm hg ht
  have ht₂ : Tendsto (fun n => ∫ z, ‖mollify (ρ n) a z‖ ^ 2 ∂gibbsLaw H) atTop
      (𝓝 (∫ z, ‖a z‖ ^ 2 ∂gibbsLaw H)) := by
    simpa only [one_smul, ρ] using tendstoIntegralNormSq hf hfa htf
  have ht₃ (i : X) : Tendsto (fun n => ∫ z, ‖mollify (ρ n) (fun y => G y i) z‖ ^ 2 ∂gibbsLaw H)
      atTop (𝓝 (∫ z, ‖G z i‖ ^ 2 ∂gibbsLaw H)) := by
    simpa only [one_smul, ρ] using tendstoIntegralNormSq (hGN i) (hGa i) (htG i)
  refine ⟨hg, le_of_tendsto_of_tendsto' ht₁
    ((ht₂.const_mul (1 + 2 * C)).add ((tendsto_finsetSum _ (fun i _ => ht₃ i)).const_mul 8))
    fun n => ?_⟩
  have hρs : ContDiff ℝ ∞ (ρ n) := (mollifier n).contDiff_normed
  have hρc : HasCompactSupport (ρ n) := (mollifier n).hasCompactSupport_normed
  have haL := haV.locallyIntegrable (by norm_num)
  have he (i : X) (z : X → ℝ) :=
    mollifyPartial hρs hρc haL ha i z
  simpa only [he] using smoothWeightEstimate hH (mollifySmooth hρs hρc haL)
    (mollifyCompact hρc hac) hTrace


private theorem cutoffGraphRhs {μ : Measure (X → ℝ)}
    {a : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGrad μ a G) (C : ℝ) :
    let A := fun n z => cutoff n z • a z
    let B := fun n z i => cutoff n z • G z i + partialAt (cutoff n) i z • a z
    Tendsto (fun n => (1 + 2 * C) * (∫ z, ‖A n z‖ ^ 2 ∂μ) +
        8 * ∑ i, ∫ z, ‖B n z i‖ ^ 2 ∂μ) atTop
      (𝓝 ((1 + 2 * C) * (∫ z, ‖a z‖ ^ 2 ∂μ) + 8 * ∑ i, ∫ z, ‖G z i‖ ^ 2 ∂μ)) := by
  let A := fun n z => cutoff n z • a z
  let B := fun n z i => cutoff n z • G z i + partialAt (cutoff n) i z • a z
  have hA (n : ℕ) : MemLp (A n) 2 μ :=
    compactMultiplierMemLp ha.1 (cutoffSmooth n).continuous (cutoffCompact n)
  have hB (n : ℕ) (i : X) : MemLp (fun z => B n z i) 2 μ :=
    (compactMultiplierMemLp (ha.2.1 i) (cutoffSmooth n).continuous (cutoffCompact n)).add
      (compactMultiplierMemLp ha.1 (smoothPartial (cutoffSmooth n) i).continuous
        (compactPartial (cutoffCompact n) i))
  have htB (i : X) : Tendsto (fun n => (hB n i).toLp (fun z => B n z i)) atTop
      (𝓝 ((ha.2.1 i).toLp (fun z => G z i))) := by
    have ht := (cutoffL2 (ha.2.1 i)).add (cutoffDerivativeL2 ha.1 i)
    simp only [← MemLp.toLp_add, add_zero, B] at ht ⊢
    exact ht
  exact
    ((tendstoIntegralNormSq hA ha.1 (cutoffL2 ha.1)).const_mul (1 + 2 * C)).add
      ((tendsto_finsetSum _ fun i _ =>
        tendstoIntegralNormSq (fun n => hB n i) (ha.2.1 i) (htB i)).const_mul 8)

theorem weakWeightEstimate {H : (X → ℝ) → ℝ} {C : ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    (hTrace : ∀ z, (∑ i, sitePartial i (sitePartial i H) z) ≤
      C + (1 / 4) * ∑ i, (sitePartial i H z)^2)
    {a : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGrad (gibbsLaw H) a G) :
    MemLp (fun z => driftWeight H z • a z) 2 (gibbsLaw H) ∧
      (∫ z, ‖driftWeight H z • a z‖ ^ 2 ∂gibbsLaw H) ≤
        (1 + 2 * C) * (∫ z, ‖a z‖ ^ 2 ∂gibbsLaw H) +
          8 * ∑ i, ∫ z, ‖G z i‖ ^ 2 ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let A := fun n z => cutoff n z • a z
  let B := fun n z i => cutoff n z • G z i + partialAt (cutoff n) i z • a z
  have hN (n : ℕ) : IsWeakGrad μ (A n) (B n) :=
    weakGradCutoff hH.continuous hd ha (cutoffSmooth n) (cutoffCompact n)
  have hAc (n : ℕ) : HasCompactSupport (A n) := (cutoffCompact n).smul_right
  have hBc (n : ℕ) (i : X) : HasCompactSupport (fun z => B n z i) :=
    (cutoffCompact n).smul_right.add (compactPartial (cutoffCompact n) i).smul_right
  have h (n : ℕ) := compactWeightEstimate hH hd hTrace (hN n) (hAc n) (hBc n)
  let W := fun z => driftWeight H z • a z
  let Wn := fun n z => driftWeight H z • A n z
  have hWa : AEStronglyMeasurable W μ :=
    (driftWeightContinuous hH).aestronglyMeasurable.smul ha.1.aestronglyMeasurable
  let R := (1 + 2 * C) * (∫ z, ‖a z‖ ^ 2 ∂μ) + 8 * ∑ i, ∫ z, ‖G z i‖ ^ 2 ∂μ
  let Rn := fun n => (1 + 2 * C) * (∫ z, ‖A n z‖ ^ 2 ∂μ) +
    8 * ∑ i, ∫ z, ‖B n z i‖ ^ 2 ∂μ
  have htR : Tendsto Rn atTop (𝓝 R) :=
    cutoffGraphRhs ha C
  have hWle : (∫⁻ z, ‖W z‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal R := by
    have he (z : X → ℝ) : Tendsto (fun n => ‖Wn n z‖ₑ ^ 2) atTop (𝓝 (‖W z‖ₑ ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoffEventuallyOne z] with n hn
      simp only [Wn, W, A, hn z (Metric.mem_ball_self zero_lt_one), one_smul]
    calc
      _ = ∫⁻ z, liminf (fun n => ‖Wn n z‖ₑ ^ 2) atTop ∂μ :=
        lintegral_congr fun z => (he z).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z, ‖Wn n z‖ₑ ^ 2 ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (h n).1.aestronglyMeasurable.enorm.pow_const _)
      _ ≤ liminf (fun n => ENNReal.ofReal (Rn n)) atTop := by
        exact liminf_le_liminf (Eventually.of_forall fun n => by
          rw [← ofRealIntegralSq (h n).1]
          exact ENNReal.ofReal_le_ofReal (h n).2)
      _ = _ := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htR).liminf_eq
  have hNorm : eLpNorm W 2 μ < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hWa]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hWle.trans_lt ENNReal.ofReal_lt_top).ne
  have hwm : MemLp W 2 μ := hNorm
  have hR : 0 ≤ R := le_of_tendsto_of_tendsto' tendsto_const_nhds htR fun n =>
    (integral_nonneg fun _ => sq_nonneg _).trans (h n).2
  exact ⟨hwm, by
    rw [← ofRealIntegralSq hwm] at hWle
    exact (ENNReal.ofReal_le_ofReal_iff hR).mp hWle⟩

end Phi44.Proofs.OneForm
