module

public import KPZ.Statements.PathMass
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Sec08.StationaryRemoval.Geometry
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Endpoint mixtures and the logarithmic moments of removal ratios
(Steps 3 and 6 of the proof of Lemma 8.11). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof

open Foundations

/-- The probability kernel of a tilted initial point and a fixed terminal point. -/
public theorem endpoint_kernel {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Height} (hH : Measurable H) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hp : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    {S : ℝ} (hS : 0 < S) (y : Plane) :
    ∃ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν ∧
      ∀ᵐ ω ∂P, ν ω = (maximiser S (H ω) y).prod (Measure.dirac y) := by
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 S hS l hl hlt y
  let := hκ
  let ν := (κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H hH
  refine ⟨ν, inferInstance, ?_⟩
  filter_upwards [hp] with ω hω
  simp only [ν, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκeq _ hω]

/-- The path mass at a fixed point of the experiment, integrated against its
tilted initial marginal. -/
public theorem mass_endpoints {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {s S : ℝ}
    {J : Set ℝ} (hJ : MeasurableSet J)
    {ν : Kernel Ω (Plane × Plane)} {ω : Ω} {μ : Measure Plane} {y : Plane}
    (hν : ν ω = μ.prod (Measure.dirac y)) :
    mass η d v ξ J s S ν ω =
      ∫⁻ x, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc s S) X ω) ∂bridge s S x y ∂μ := by
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ (J ∩ Icc s S) X ω)
  have hJ' : MeasurableSet (J ∩ Icc s S) := hJ.inter measurableSet_Icc
  have hb : Bornology.IsBounded (J ∩ Icc s S) :=
    (Metric.isBounded_Icc s S).subset inter_subset_right
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Measurability.measurable_weight_path η hd hv hl hξ hJ' hb ω)
  have hM : Measurable (fun z : Plane × Plane => ∫⁻ X, W X ∂bridge s S z.1 z.2) := by
    simpa only [Measurability.bridgeKernel_apply] using
      (hW.lintegral_kernel (κ := bridgeKernel s S))
  rw [mass, hν, lintegral_prod _ hM.aemeasurable]
  simp only [lintegral_dirac, W]

/-- The full mass is the exponential of the noisy height increment at positive time. -/
public theorem mass_full {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (y : Plane)
    {H : Ω → Height} (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    {ν : Kernel Ω (Plane × Plane)}
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t + b) (H ω) y).prod (Measure.dirac y)) :
    ∀ᵐ ω ∂P, mass η d v ξ (Icc 0 t) 0 (t + b) ν ω =
      ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ξ 0 t (H ω) ω) y -
        smoothedHeight (t + b) (H ω) y)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hBasic := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1
  filter_upwards [hper, hν, hBasic, flowMass η d v l hd hv hdl hlt Ω P ξ hξ 0 t b ht hb y]
    with ω hω hνω hflow hM
  have hEq := hM (H ω) hω 1 measurable_const
  have hfper := (hflow (H ω) hω).1
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := _) hfper
  let : IsProbabilityMeasure (maximiser b (flow η d v ξ 0 t (H ω) ω) y) :=
    HeightHeat.maximiser_probability hb (ContinuousMap.continuous _).measurable
      (fun x => (le_abs_self _).trans (hB x)) y
  simp only [Pi.one_apply, lintegral_const, measure_univ, mul_one, one_mul, sub_zero] at hEq
  have hI : Icc 0 t ∩ Icc 0 (t + b) = Icc 0 t :=
    inter_eq_left.mpr (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hb.le))
  rw [mass_endpoints (η := η) hd hv hl hξ.measurable_uncurry measurableSet_Icc hνω, hI]
  exact hEq.symm

/-- From the second and inverse-first moment of a mass ratio, every positive
moment of its logarithm is bounded. -/
public theorem log_ratio_norm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ≥0∞} (hM : Measurable M)
    (hfin : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤) {C q : ℝ} (hC : 0 < C) (hq : 1 ≤ q)
    (hmom : ∫⁻ ω, (M ω ^ (2 : ℝ) + M ω ^ (-1 : ℝ)) ∂P ≤ ENNReal.ofReal C) :
    eLpNorm (fun ω => Real.log (M ω).toReal) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (q * (C + 1) ^ (1 / q : ℝ)) := by
  have hf := (hM.ennreal_toReal).log
  have he : ∫⁻ ω, ENNReal.ofReal (Real.exp (1 * |Real.log (M ω).toReal| / 1)) ∂P ≤ ENNReal.ofReal (C + 1) := by
    calc
      _ ≤ ∫⁻ ω, (M ω ^ (2 : ℝ) + M ω ^ (-1 : ℝ)) + 1 ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hfin] with ω hω
        have hp : 0 < (M ω).toReal := ENNReal.toReal_pos hω.1 hω.2
        have hreal : Real.exp |Real.log (M ω).toReal| ≤ (M ω).toReal ^ 2 + ((M ω).toReal)⁻¹ + 1 := by
          have hInv : 0 ≤ ((M ω).toReal)⁻¹ := by positivity
          have hs := sq_nonneg ((M ω).toReal - 1 / 2)
          by_cases h : 0 ≤ Real.log (M ω).toReal
          · rw [abs_of_nonneg h, Real.exp_log hp]
            linarith only [hs, hInv]
          · rw [abs_of_neg (lt_of_not_ge h), Real.exp_neg, Real.exp_log hp]
            linarith only [sq_nonneg ((M ω).toReal)]
        simp only [one_mul, div_one]
        calc
          _ ≤ ENNReal.ofReal ((M ω).toReal ^ 2 + ((M ω).toReal)⁻¹ + 1) :=
            ENNReal.ofReal_le_ofReal hreal
          _ = _ := by
            have htwo : ENNReal.ofReal ((M ω).toReal ^ 2) = M ω ^ (2 : ℝ) := by
              rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_toReal hω.2]
            have hinv : ENNReal.ofReal (M ω).toReal⁻¹ = M ω ^ (-1 : ℝ) := by
              rw [← Real.rpow_neg_one, ← ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_toReal hω.2]
            rw [ENNReal.ofReal_add (by positivity) (by norm_num),
              ENNReal.ofReal_add (by positivity) (by positivity), htwo, hinv, ENNReal.ofReal_one]
      _ ≤ _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_add hC.le (by norm_num), ENNReal.ofReal_one]
        exact add_le_add_left hmom _
  simpa only [one_mul, div_one] using Rough.eLpNorm_le_of_exp_moment hf
    one_pos one_pos (show 0 < C + 1 by linarith) he hq

end KPZ.BoundedInputProof
