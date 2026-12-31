module

public import SigmaModel.Statements.Range.Weighted
public import SigmaModel.Proofs.Point.HeatPlane.Weighted
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Weighted L² estimates for RelaxHeatWeight, RelaxHeatCross and RelaxHeatComponent,
P2:L6580–6611 and L6554. The norms and integrals allow infinite values. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace SigmaModel.RangeWeight

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {n : ℕ} {μ : Measure (Config ι n)}

theorem weighted_sq_integral (w : ι → ℝ) (d : FormL2 μ) :
    rangeWeightedNorm w d ^ 2 =
      ∫⁻ z, ENNReal.ofReal (‖w z.2 • d z‖ ^ 2) ∂μ.prod Measure.count :=
  CostAdjoint.eLpNorm_two_sq
    (((measurable_of_countable w).comp measurable_snd).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable d))

theorem lp_sq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} (d : Lp E 2 ν) :
    ENNReal.ofReal (‖d‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖d z‖ ^ 2) ∂ν := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact CostAdjoint.eLpNorm_two_sq (Lp.aestronglyMeasurable d)

theorem weighted_sq_const_mul (a : ℝ) (w : ι → ℝ) (d : FormL2 μ) :
    rangeWeightedNorm (fun x => a * w x) d ^ 2 =
      ENNReal.ofReal (a ^ 2) * rangeWeightedNorm w d ^ 2 := by
  have hm : Measurable (fun z : Config ι n × ι => ENNReal.ofReal (‖w z.2 • d z‖ ^ 2)) :=
    ((((measurable_of_countable w).comp measurable_snd).smul
      (Lp.stronglyMeasurable d).measurable).norm.pow_const 2).ennreal_ofReal
  rw [weighted_sq_integral, weighted_sq_integral, ← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro z
  rw [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _)]

noncomputable local instance : MeasurableSpace (FormL2 μ) := borel _
local instance : BorelSpace (FormL2 μ) := ⟨rfl⟩

theorem weighted_sq_measurable (w : ι → ℝ) :
    Measurable (fun d : FormL2 μ => rangeWeightedNorm w d ^ 2) := by
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro b
  apply IsSeqClosed.isClosed
  intro D d hD hlim
  exact HeatPlane.weighted_sq_le_of_tendsto w d D hlim b hD

theorem energy_aemeasurable {ι : Type} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)}
    (r : ι → ℕ) (c h ell v : ℝ) (U : ℝ → FormL2 μ)
    (hU : ContinuousOn U (Set.Ioi 0)) :
    AEMeasurable (relaxWeightedEnergy r c h ell v U) (volume.restrict (Set.Ioi 0)) := by
  let w := fun x : ι => Real.exp (c * (r x : ℝ) / (2 * ell))
  have heq (t : ℝ) : relaxWeightedEnergy r c h ell v U t =
      ENNReal.ofReal (Real.exp (c * h * t / 2 - v * t) ^ 2) *
        rangeWeightedNorm w (U t) ^ 2 := by
    unfold relaxWeightedEnergy
    rw [← weighted_sq_const_mul]
    congr 2
    funext x
    dsimp [w]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [funext heq]
  exact (by measurability : Measurable
    (fun t : ℝ => ENNReal.ofReal (Real.exp (c * h * t / 2 - v * t) ^ 2))).aemeasurable.mul
      ((weighted_sq_measurable w).comp_aemeasurable (hU.aemeasurable measurableSet_Ioi))

end SigmaModel.RangeWeight
