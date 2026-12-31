module

public import Phi44.Proofs.P1.W2.Lower
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Second moments of scalar readouts and their comparison under the common
noise coupling, as used in paper lines 3411 and 3421. -/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {s : ℝ} {Q : Set (Fin 4 → ℝ)}

private theorem real_eLpNorm_two {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The norm of an (L^2) real random variable is the square root of its second moment. -/
theorem eLpNorm_two_of_integrable_sq {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => f x ^ 2) μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [real_eLpNorm_two hf, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => sq_nonneg _), Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)]

/-- A continuum evaluation has the Gaussian second moment specified by its law. -/
theorem continuum_readout_norm {ν : ℝ} {P : Measure (SobolevDual s Q)}
    (hP : IsContinuumGFFLaw ν P) (u : TestFn Q) :
    eLpNorm (fun U => evalDual U u) 2 P =
      ENNReal.ofReal (Real.sqrt (gffVariance ν u).toReal) := by
  have hm := measurable_readout (s := s) u
  have hmap : P.map (fun U => evalDual U u) =
      gaussianReal 0 (gffVariance ν u).toNNReal := hP.2 u
  change eLpNorm (id ∘ fun U => evalDual U u) 2 P = _
  rw [← eLpNorm_map_measure (p := 2) (g := id) (by fun_prop) hm.aemeasurable, hmap]
  have hi := (memLp_two_iff_integrable_sq (f := id) (by fun_prop)).1
    (memLp_id_gaussianReal (μ := 0) (v := (gffVariance ν u).toNNReal) 2)
  rw [eLpNorm_two_of_integrable_sq (by fun_prop) hi]
  have hv := variance_of_integral_eq_zero
    (μ := gaussianReal 0 (gffVariance ν u).toNNReal) (X := id) aemeasurable_id (by simp)
  rw [variance_id_gaussianReal] at hv
  rw [← hv]
  rfl

/-- The Sobolev cost bounds the difference of the two marginal readout norms. -/
theorem readout_norm_gaps_of_cost (π : Measure (α × SobolevDual s Q))
    {l : α → SobolevDual s Q} (hl : Measurable l) (u : TestFn Q)
    {B : ℝ} (hB : 0 < B) (hU : sobolevNorm s u ^ 2 ≤ ENNReal.ofReal B) :
    let F := eLpNorm (fun x => evalDual (l x) u) 2 π.fst
    let G := eLpNorm (fun U => evalDual U u) 2 π.snd
    let E := ((∫⁻ z, sobolevDualDistSq (l z.1) z.2 ∂π) * ENNReal.ofReal B) ^ (1 / 2 : ℝ)
    F ≤ G + E ∧ G ≤ F + E := by
  dsimp only
  let f (z : α × SobolevDual s Q) := evalDual (l z.1) u
  let g (z : α × SobolevDual s Q) := evalDual z.2 u
  have hfm : Measurable f := (measurable_readout u).comp (hl.comp measurable_fst)
  have hgm : Measurable g := (measurable_readout u).comp measurable_snd
  rw [Measure.fst, Measure.snd,
    eLpNorm_map_measure (g := fun x : α => evalDual (l x) u)
      ((measurable_readout u).comp hl).aestronglyMeasurable measurable_fst.aemeasurable,
    eLpNorm_map_measure (g := fun U : SobolevDual s Q => evalDual U u)
      (measurable_readout u).aestronglyMeasurable measurable_snd.aemeasurable]
  have hcost (z : α × SobolevDual s Q) :
      ENNReal.ofReal ((f z - g z) ^ 2) ≤
        sobolevDualDistSq (l z.1) z.2 * ENNReal.ofReal B := by
    refine (ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.mpr hB).ne')
      (.inl ENNReal.ofReal_ne_top)).1 ?_
    exact (ENNReal.div_le_div le_rfl hU).trans
      (le_iSup (fun v : TestFn Q => ENNReal.ofReal
        ((evalDual (l z.1) v - evalDual z.2 v) ^ 2) / sobolevNorm s v ^ 2) u)
  have hnorm : eLpNorm (f - g) 2 π ≤
      ((∫⁻ z, sobolevDualDistSq (l z.1) z.2 ∂π) * ENNReal.ofReal B) ^ (1 / 2 : ℝ) := by
    rw [real_eLpNorm_two (hfm.sub hgm).aestronglyMeasurable]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    refine (lintegral_mono hcost).trans_eq ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hr : eLpNorm (g - f) 2 π = eLpNorm (f - g) 2 π := by
    rw [← neg_sub, eLpNorm_neg]
  change eLpNorm f 2 π ≤ eLpNorm g 2 π + _ ∧ eLpNorm g 2 π ≤ eLpNorm f 2 π + _
  constructor
  · have htriangle := eLpNorm_add_le (μ := π) (f := f - g) (g := g)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [sub_add_cancel] at htriangle
    exact htriangle.trans ((add_le_add hnorm le_rfl).trans_eq (add_comm _ _))
  · have htriangle := eLpNorm_add_le (μ := π) (f := g - f) (g := f)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [sub_add_cancel, hr] at htriangle
    exact htriangle.trans ((add_le_add hnorm le_rfl).trans_eq (add_comm _ _))

end Phi44.Proofs.W2
