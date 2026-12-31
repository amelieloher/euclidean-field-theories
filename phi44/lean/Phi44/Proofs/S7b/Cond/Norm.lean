module

public import Phi44.Statements.S7b.ConditionalLawBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The two Hölder inequalities in the weighted covariance estimate,
paper lines 1267–1271. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι]

/-- The spatial fourth norm. -/
@[expose] public noncomputable def condNormFour (f : ι → ℝ) : ℝ :=
  (∑ i, |f i| ^ (4 : ℝ)) ^ (1 / 4 : ℝ)

/-- The spatial dual norm. -/
@[expose] public noncomputable def condNormDual (f : ι → ℝ) : ℝ :=
  (∑ i, |f i| ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)

public theorem condNormFour_sq (f : ι → ℝ) :
    condNormFour f ^ 2 = √(∑ i, f i ^ 4) := by
  rw [condNormFour, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
  norm_num [Real.rpow_natCast]
  have h (x : ℝ) : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  simp only [h]

private theorem condNormDual_sq (f : ι → ℝ) :
    condNormDual f ^ 2 = (∑ i, |f i| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  rw [condNormDual, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

public theorem condNormDual_torus_sq {N : ℕ} [NeZero N] (f : TorusField N) :
    condNormDual f ^ 2 = sqNormFourThirds f := condNormDual_sq f

private theorem cond_four_eq (f : ι → ℝ) :
    condNormFour f = ‖WithLp.toLp 4 f‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (4 : ℝ≥0∞).toReal)]
  norm_num [condNormFour, Real.norm_eq_abs]

private theorem cond_dual_eq (f : ι → ℝ) :
    condNormDual f = ‖WithLp.toLp (ENNReal.ofReal (4 / 3 : ℝ)) f‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (ENNReal.ofReal (4 / 3 : ℝ)).toReal)]
  norm_num [condNormDual, Real.norm_eq_abs]

public theorem condNormFour_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ι → ℝ} (hf : ∀ i, MemLp (fun z => f z i) 2 μ) :
    MemLp (fun z => condNormFour (f z)) 2 μ := by
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  simp only [cond_four_eq]
  have hm : MemLp (fun z => WithLp.toLp 4 (f z)) 2 μ :=
    MemLp.of_eval_piLp hf
  exact hm.norm

public theorem condNormDual_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ι → ℝ} (hf : ∀ i, MemLp (fun z => f z i) 2 μ) :
    MemLp (fun z => condNormDual (f z)) 2 μ := by
  let : Fact (1 ≤ ENNReal.ofReal (4 / 3 : ℝ)) := ⟨by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)]
    norm_num⟩
  simp only [cond_dual_eq]
  have hm : MemLp (fun z => WithLp.toLp (ENNReal.ofReal (4 / 3 : ℝ)) (f z)) 2 μ :=
    MemLp.of_eval_piLp hf
  exact hm.norm

public theorem cond_spatial_holder (u v : ι → ℝ) :
    |∑ i, u i * v i| ≤ condNormFour u * condNormDual v := by
  have hh : (4 : ℝ).HolderConjugate (4 / 3) := Real.holderConjugate_iff.mpr (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [condNormFour, condNormDual, abs_mul, abs_abs, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num] using
    (Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |u i|) (fun i => |v i|) hh)

public theorem cond_integral_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z) :
    (∫ z, f z * g z ∂μ) ≤ √(∫ z, f z ^ 2 ∂μ) * √(∫ z, g z ^ 2 ∂μ) := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he : ENNReal.ofReal 2 = 2 := by norm_num
  have hh' := integral_mul_le_Lp_mul_Lq_of_nonneg hh (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (he.symm ▸ hf) (he.symm ▸ hg)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using hh'

end Phi44.Proofs
