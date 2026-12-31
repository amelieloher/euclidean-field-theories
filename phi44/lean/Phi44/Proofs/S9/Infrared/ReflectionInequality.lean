module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
import Phi44.Proofs.S9.Infrared.GaussianFactor
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FunProp

/-! # Reflection inequality for arbitrary finite half-volume measures -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace Phi44.Proofs.Infrared

variable {B X Y : Type*} [Fintype B] [MeasurableSpace X] [MeasurableSpace Y]

/-- The integral coupling two half-volume measures along their boundary coordinates. -/
@[expose] noncomputable def coupledPartition (J : ℝ) (μ : Measure X) (ν : Measure Y)
    (u : X → B → ℝ) (v : Y → B → ℝ) : ℝ≥0∞ :=
  ∫⁻ xy, ENNReal.ofReal
    (Real.exp (-(J / 2) * ∑ b, (u xy.1 b - v xy.2 b)^2)) ∂(μ.prod ν)

private noncomputable def boundaryFactor (J : ℝ) (u z : B → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ b, gaussianFactor J (u b) (z b))

private theorem boundaryFactor_pair_integral {J : ℝ} (hJ : 0 < J) (u v : B → ℝ) :
    (∫⁻ z : B → ℝ, boundaryFactor J u z * boundaryFactor J v z) =
      ENNReal.ofReal (Real.exp (-(J / 2) * ∑ b, (u b - v b)^2)) := by
  let K (u z : B → ℝ) := ∏ b, gaussianFactor J (u b) (z b)
  have hK (u z : B → ℝ) : 0 ≤ K u z :=
    Finset.prod_nonneg fun b _ => gaussianFactor_nonneg J (u b) (z b)
  have hp : Integrable (fun z => K u z * K v z) (volume : Measure (B → ℝ)) :=
    integrable_prod_gaussianFactor_mul hJ u v
  have hnonneg : 0 ≤ᵐ[(volume : Measure (B → ℝ))] (fun z => K u z * K v z) :=
    Filter.Eventually.of_forall fun z => mul_nonneg (hK u z) (hK v z)
  calc
    _ = ∫⁻ z : B → ℝ, ENNReal.ofReal (K u z * K v z) := by
      apply lintegral_congr
      intro z
      exact (ENNReal.ofReal_mul (hK u z)).symm
    _ = ENNReal.ofReal (∫ z : B → ℝ, K u z * K v z) :=
      (ofReal_integral_eq_lintegral_ofReal hp hnonneg).symm
    _ = _ := congrArg ENNReal.ofReal (integral_prod_gaussianFactor_mul hJ u v)

private theorem measurable_boundaryFactor_comp {S : Type*} [MeasurableSpace S]
    (J : ℝ) {u z : S → B → ℝ} (hu : Measurable u) (hz : Measurable z) :
    Measurable (fun x => boundaryFactor J (u x) (z x)) := by
  have hu' (b : B) : Measurable (fun x => u x b) := (measurable_pi_apply b).comp hu
  have hz' (b : B) : Measurable (fun x => z x b) := (measurable_pi_apply b).comp hz
  unfold boundaryFactor gaussianFactor
  fun_prop

private theorem coupledPartition_factor {J : ℝ} (hJ : 0 < J)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {u : X → B → ℝ} {v : Y → B → ℝ} (hu : Measurable u) (hv : Measurable v) :
    coupledPartition J μ ν u v =
      ∫⁻ z : B → ℝ, (∫⁻ x, boundaryFactor J (u x) z ∂μ) *
        (∫⁻ y, boundaryFactor J (v y) z ∂ν) := by
  let F (xy : X × Y) (z : B → ℝ) := boundaryFactor J (u xy.1) z * boundaryFactor J (v xy.2) z
  have hu' : Measurable (fun p : (X × Y) × (B → ℝ) => u p.1.1) :=
    hu.comp (measurable_fst.comp measurable_fst)
  have hv' : Measurable (fun p : (X × Y) × (B → ℝ) => v p.1.2) :=
    hv.comp (measurable_snd.comp measurable_fst)
  have hz' : Measurable (fun p : (X × Y) × (B → ℝ) => p.2) := measurable_snd
  have hm : Measurable (Function.uncurry F) :=
    (measurable_boundaryFactor_comp J hu' hz').mul (measurable_boundaryFactor_comp J hv' hz')
  calc
    coupledPartition J μ ν u v = ∫⁻ xy, ∫⁻ z, F xy z ∂(volume : Measure (B → ℝ)) ∂(μ.prod ν) := by
      unfold coupledPartition
      apply lintegral_congr
      intro xy
      exact (boundaryFactor_pair_integral hJ (u xy.1) (v xy.2)).symm
    _ = _ := ?_
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro z
  exact lintegral_prod_mul
    (measurable_boundaryFactor_comp J hu (measurable_const (a := z))).aemeasurable
    (measurable_boundaryFactor_comp J hv (measurable_const (a := z))).aemeasurable

/-- Cauchy–Schwarz for the Gaussian boundary coupling. The square removes the
square roots, and each factor on the right couples a half to its own reflection. -/
theorem coupledPartition_sq_le {J : ℝ} (hJ : 0 < J)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {u : X → B → ℝ} {v : Y → B → ℝ} (hu : Measurable u) (hv : Measurable v) :
    (coupledPartition J μ ν u v)^2 ≤
      coupledPartition J μ μ u u * coupledPartition J ν ν v v := by
  let A (z : B → ℝ) := ∫⁻ x, boundaryFactor J (u x) z ∂μ
  let C (z : B → ℝ) := ∫⁻ y, boundaryFactor J (v y) z ∂ν
  have hA : Measurable A := Measurable.lintegral_prod_right'
    (measurable_boundaryFactor_comp J (hu.comp measurable_snd) measurable_fst)
  have hC : Measurable C := Measurable.lintegral_prod_right'
    (measurable_boundaryFactor_comp J (hv.comp measurable_snd) measurable_fst)
  have hholder : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hholder hA.aemeasurable hC.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two, pow_two] at hb
  rw [coupledPartition_factor hJ μ ν hu hv, coupledPartition_factor hJ μ μ hu hu,
    coupledPartition_factor hJ ν ν hv hv]
  change (∫⁻ z, A z * C z)^2 ≤ (∫⁻ z, A z * A z) * (∫⁻ z, C z * C z)
  calc
    _ ≤ (((∫⁻ z, A z * A z) ^ (1 / (2 : ℝ))) *
      ((∫⁻ z, C z * C z) ^ (1 / (2 : ℝ))))^2 := pow_le_pow_left' hb 2
    _ = _ := by
      rw [mul_pow]
      simp only [← ENNReal.rpow_mul_natCast, Nat.cast_ofNat]
      norm_num

/-- Translating both boundary maps by the same boundary vector preserves the coupling. -/
theorem coupledPartition_add_same (J : ℝ) (μ : Measure X) (ν : Measure Y)
    (u : X → B → ℝ) (v : Y → B → ℝ) (h : B → ℝ) :
    coupledPartition J μ ν (fun x => u x + h) (fun y => v y + h) =
      coupledPartition J μ ν u v := by
  unfold coupledPartition
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

end Phi44.Proofs.Infrared
