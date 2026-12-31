module

public import Phi44.Statements.Foundations.S9.Correlation
public import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-! The finite-torus pressure in a uniform field, as used in Proposition 9.3. -/

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {mass g h : ℝ}

/-- The sum of the spins to which the uniform field couples. -/
@[expose] public def twoMassesSpinSum (φ : TorusField N) : ℝ := ∑ x, φ x

public theorem twoMasses_spinSum_measurable : Measurable (twoMassesSpinSum (N := N)) := by
  unfold twoMassesSpinSum
  fun_prop

private theorem fieldEnergy_neg (h : ℝ) :
    (fun φ => -torusFieldEnergy N mass g h φ) =
      (fun φ => -gibbsEnergy N mass g φ) + (fun φ => h * twoMassesSpinSum φ) := by
  funext φ
  simp only [torusFieldEnergy, twoMassesSpinSum, Pi.add_apply]
  ring

public theorem twoMasses_field_tilt (h0 : HasGibbsDensity (gibbsEnergy N mass g)) (h : ℝ) :
    (torusGibbs N mass g).tilted (fun φ => h * twoMassesSpinSum φ) =
      torusGibbsField N mass g h := by
  unfold torusGibbs torusGibbsField
  rw [tilted_tilted h0.1, fieldEnergy_neg]

public theorem twoMasses_integrableExpSet
    (hd : ∀ h : ℝ, HasGibbsDensity (torusFieldEnergy N mass g h))
    (h0 : HasGibbsDensity (gibbsEnergy N mass g)) :
    integrableExpSet twoMassesSpinSum (torusGibbs N mass g) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro h
  change Integrable (fun φ => Real.exp (h * twoMassesSpinSum φ)) (torusGibbs N mass g)
  unfold torusGibbs
  rw [integrable_tilted_iff h0.1]
  convert (hd h).1 using 1
  ext φ
  rw [smul_eq_mul, ← Real.exp_add, torusFieldEnergy, twoMassesSpinSum]
  ring_nf

private theorem gibbsEnergy_neg (φ : TorusField N) :
    gibbsEnergy N mass g (-φ) = gibbsEnergy N mass g φ := by
  unfold gibbsEnergy
  refine Finset.sum_congr rfl fun x _ => ?_
  have hgrad (k : Fin 4) : torusGrad N (-φ) x k = -torusGrad N φ x k := by
    simp only [torusGrad, Pi.neg_apply]
    ring
  simp only [hgrad, Pi.neg_apply, neg_sq, Even.neg_pow (by decide : Even (4 : ℕ))]

private theorem spinSum_neg (φ : TorusField N) :
    twoMassesSpinSum (-φ) = -twoMassesSpinSum φ := by
  simp only [twoMassesSpinSum, Pi.neg_apply, Finset.sum_neg_distrib]

private theorem integral_spinFlip (F : TorusField N → ℝ) :
    (∫ φ, F (-φ) ∂torusGibbs N mass g) = ∫ φ, F φ ∂torusGibbs N mass g := by
  unfold torusGibbs
  rw [integral_tilted, integral_tilted]
  let w : TorusField N → ℝ := fun φ =>
    Real.exp (-gibbsEnergy N mass g φ) / ∫ ψ, Real.exp (-gibbsEnergy N mass g ψ)
  change (∫ φ, w φ • F (-φ)) = ∫ φ, w φ • F φ
  have he := (Measure.measurePreserving_neg (volume : Measure (TorusField N))).integral_comp
    (MeasurableEquiv.neg (TorusField N)).measurableEmbedding (fun φ => w φ • F φ)
  simpa only [MeasurableEquiv.neg_apply, w, gibbsEnergy_neg, Function.comp_def] using he

public theorem twoMasses_spinSum_mean :
    (∫ φ, twoMassesSpinSum φ ∂torusGibbs N mass g) = 0 := by
  have h := integral_spinFlip (mass := mass) (g := g) (twoMassesSpinSum (N := N))
  simp only [spinSum_neg, integral_neg] at h
  linarith

public theorem twoMasses_pressure_cgf (h0 : HasGibbsDensity (gibbsEnergy N mass g))
    (hD : HasGibbsDensity (torusFieldEnergy N mass g h)) :
    torusPressure N mass g h - torusPressure N mass g 0 =
      cgf twoMassesSpinSum (torusGibbs N mass g) h / (N : ℝ) ^ 4 := by
  unfold torusPressure torusPartition cgf mgf torusGibbs
  rw [integral_exp_tilted, ← fieldEnergy_neg, Real.log_div hD.2.ne' h0.2.ne']
  simp only [sub_div, torusFieldEnergy, zero_mul, sub_zero]

/-- The Jensen bound in Step 4, paper lines 2849–2851. -/
public theorem twoMasses_pressure_lower
    (hd : ∀ h : ℝ, HasGibbsDensity (torusFieldEnergy N mass g h))
    (h0 : HasGibbsDensity (gibbsEnergy N mass g)) :
    (h * (∫ φ, |twoMassesSpinSum φ| ∂torusGibbs N mass g) - Real.log 2) / (N : ℝ) ^ 4 ≤
      torusPressure N mass g h - torusPressure N mass g 0 := by
  let μ := torusGibbs N mass g
  let S := twoMassesSpinSum (N := N)
  let : IsProbabilityMeasure μ := h0.isProbabilityMeasure
  have he (t : ℝ) : Integrable (fun φ => Real.exp (t * S φ)) μ := by
    change t ∈ integrableExpSet S μ
    rw [twoMasses_integrableExpSet hd h0]
    exact Set.mem_univ _
  have hz : (0 : ℝ) ∈ interior (integrableExpSet S μ) := by
    rw [twoMasses_integrableExpSet hd h0, interior_univ]
    exact Set.mem_univ _
  have hS : Integrable S μ := by
    simpa only [pow_one, zero_mul, Real.exp_zero, mul_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz (1 : ℕ)
  have hp (φ : TorusField N) : Real.exp (h * |S φ|) ≤
      Real.exp (h * S φ) + Real.exp (-h * S φ) := by
    rcases le_total 0 (S φ) with hs | hs
    · rw [abs_of_nonneg hs]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hs, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hI : Integrable (fun φ => Real.exp (h * |S φ|)) μ :=
    ((he h).add (he (-h))).mono'
      (by
        have hme : Measurable S := twoMasses_spinSum_measurable
        exact (Real.measurable_exp.comp (hme.norm.const_mul h)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hp φ)
  have hj := ConvexOn.map_integral_le (s := Set.univ) convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (hS.abs.const_mul h) hI
  have hsym : (∫ φ, Real.exp (-h * S φ) ∂μ) = mgf S μ h := by
    simpa only [S, μ, mgf, spinSum_neg, mul_neg, neg_mul] using
      integral_spinFlip (mass := mass) (g := g) (fun φ => Real.exp (h * twoMassesSpinSum φ))
  have hi := integral_mono hI ((he h).add (he (-h))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (he h) (he (-h)), hsym] at hi
  change _ ≤ mgf S μ h + mgf S μ h at hi
  rw [integral_const_mul] at hj
  have hex : Real.exp (h * (∫ φ, |S φ| ∂μ) - Real.log 2) ≤ mgf S μ h := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [hj.trans hi]
  rw [twoMasses_pressure_cgf h0 (hd h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Real.le_log_iff_exp_le (mgf_pos (he h))).mpr hex

end Phi44.Proofs
