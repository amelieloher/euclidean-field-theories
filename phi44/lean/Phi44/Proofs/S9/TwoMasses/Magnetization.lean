module

public import Phi44.Statements.Foundations.S9.SumOfLevelField
public import Phi44.Proofs.S9.TwoMasses.Pressure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp

/-! Transfer of the mean absolute spin from level `n` to the bare torus, paper line 2849. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace Phi44.Proofs

private theorem abs_gaussian_le_sqrt (v : ℝ≥0) :
    (∫ x, |x| ∂gaussianReal 0 v) ≤ Real.sqrt v := by
  let μ := gaussianReal 0 v
  have hI : Integrable (fun x : ℝ => |x|) μ :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable (by norm_num)).abs
  have h₂ : (∫ x, x ^ 2 ∂μ) = v := by
    have hh := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, integral_id_gaussianReal] at hh
    simpa only [sub_zero] using hh
  have hs : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x ^ (2 : ℕ)) := convexOn_pow 2
  have hj := ConvexOn.map_integral_le (μ := μ) hs (continuous_id.pow 2).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall fun x => Set.mem_Ici.mpr (abs_nonneg x))
    hI (by simpa only [Function.comp_def, sq_abs, id_eq] using
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq)
  rw [← Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]
  apply Real.sqrt_le_sqrt
  simpa only [sq_abs, h₂] using hj

private theorem abs_conv_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ x, |x| ∂(μ ∗ ν)) ≤ (∫ x, |x| ∂μ) + ∫ y, |y| ∂ν := by
  rw [Measure.conv, integral_map (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1 + z.2)).aemeasurable
    (by fun_prop : Measurable (fun x : ℝ => |x|)).aestronglyMeasurable]
  have h₁ : Integrable (fun z : ℝ × ℝ => z.1) (μ.prod ν) := hμ.comp_fst ν
  have h₂ : Integrable (fun z : ℝ × ℝ => z.2) (μ.prod ν) := hν.comp_snd μ
  have h₁₂ : Integrable (fun z : ℝ × ℝ => |z.1| + |z.2|) (μ.prod ν) := h₁.abs.add h₂.abs
  refine (integral_mono (h₁.add h₂).abs h₁₂ (fun z => abs_add_le z.1 z.2)).trans_eq ?_
  rw [integral_add h₁.abs h₂.abs, integral_fun_fst (fun x : ℝ => |x|),
    integral_fun_snd (fun x : ℝ => |x|), probReal_univ, probReal_univ, one_smul, one_smul]

/-- At every depth the absolute mean at level `n` is bounded above by the
rescaled spin mean plus the standard deviation of the averaged observation noise. -/
public theorem twoMasses_abs_mean_transfer
    (hs : SumOfLevelField.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {b Q M n : ℕ} [NeZero b] [NeZero Q] (hb : Odd b) (hn : n ≤ M)
    {g mass : ℝ} (hg : 0 < g) :
    let N := (levelSide Q b M n : ℝ)
    let L := (levelSide Q b M 0 : ℝ)
    let R := (b : ℝ) ^ n
    N⁻¹ ^ 4 * (∫ φ, |twoMassesSpinSum φ| ∂levelLaw b Q M mass g n) ≤
      R * L⁻¹ ^ 4 * (∫ φ, |twoMassesSpinSum φ| ∂spinLaw b Q M mass g) +
        N⁻¹ ^ 2 * Real.sqrt (tau b n + R⁻¹ ^ 2 / 64) := by
  intro N L R
  let μ := spinLaw b Q M mass g
  let κ := levelLaw b Q M mass g n
  let S := twoMassesSpinSum (N := levelSide Q b M 0)
  let U := twoMassesSpinSum (N := levelSide Q b M n)
  let F : TorusField (levelSide Q b M 0) → ℝ := fun φ => R⁻¹ ^ 3 * S φ
  let v : ℝ≥0 := Real.toNNReal (N ^ 4 * (tau b n + R⁻¹ ^ 2 / 64))
  have hR : 0 < R := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hN : 0 < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hτ : 0 ≤ tau b n := Finset.sum_nonneg fun _ _ => by positivity
  have hD := (hd g hg).2.2 (levelSide Q b M 0) mass
  let : IsProbabilityMeasure μ := (hD 0).2.isProbabilityMeasure
  have hS : Integrable S μ := by
    have hz : (0 : ℝ) ∈ interior (integrableExpSet S μ) := by
      change 0 ∈ interior (integrableExpSet S (torusGibbs (levelSide Q b M 0) mass g))
      rw [twoMasses_integrableExpSet (fun h => (hD h).1) (hD 0).2, interior_univ]
      exact Set.mem_univ _
    simpa only [pow_one, zero_mul, Real.exp_zero, mul_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz (1 : ℕ)
  have hF : Measurable F := twoMasses_spinSum_measurable.const_mul _
  have hU : Measurable U := twoMasses_spinSum_measurable
  have he : κ.map U = μ.map F ∗ gaussianReal 0 v := (hs b Q M hb mass g hg n hn).2.2.2
  let : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hFI : Integrable id (μ.map F) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable).2 (hS.const_mul _)
  have hi := (abs_conv_le (μ.map F) (gaussianReal 0 v) hFI
    ((memLp_id_gaussianReal 1).integrable (by norm_num))).trans
      (add_le_add_right (abs_gaussian_le_sqrt v) _)
  rw [← he, integral_map hF.aemeasurable (by fun_prop : Measurable (fun x : ℝ => |x|)).aestronglyMeasurable,
    integral_map hU.aemeasurable (by fun_prop : Measurable (fun x : ℝ => |x|)).aestronglyMeasurable] at hi
  simp only [F, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hR) _), integral_const_mul] at hi
  have hL : L = R * N := by
    dsimp [L, R, N, levelSide]
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hn]
  have hv : (v : ℝ) = N ^ 4 * (tau b n + R⁻¹ ^ 2 / 64) :=
    Real.coe_toNNReal _ (by positivity)
  have hv' : Real.sqrt (v : ℝ) = N ^ 2 * Real.sqrt (tau b n + R⁻¹ ^ 2 / 64) := by
    rw [hv, show N ^ 4 = (N ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  change N⁻¹ ^ 4 * _ ≤ R * L⁻¹ ^ 4 * (∫ φ, |S φ| ∂μ) + _
  rw [hL]
  rw [hv'] at hi
  generalize Real.sqrt (tau b n + R⁻¹ ^ 2 / 64) = w at hi ⊢
  convert mul_le_mul_of_nonneg_left hi (show 0 ≤ N⁻¹ ^ 4 by positivity) using 1
  field_simp [hR.ne', hN.ne']

end Phi44.Proofs
