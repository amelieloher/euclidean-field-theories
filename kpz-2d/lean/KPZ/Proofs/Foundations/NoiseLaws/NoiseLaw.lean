module

public import KPZ.Statements.Foundations.Noise
public import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Two white noises have the same law

Proof of the background statement `KPZ.Foundations.NoiseLaw.Stmt` (Section 8.3).

For a finite family of test functions the values of a white noise form a centred Gaussian vector
whose covariance is the Gram matrix of the family. So the finite-dimensional laws of two white
noises agree, and these determine the law on `NoiseSpace l → ℝ`.

Public besides the theorem: `map_eq_map_of_finite` (laws of two real processes agree when all finite
families have the same law) and `IsWhiteNoise.map_restrict_eq` (laws of finite families of values).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ

/-- Two real processes, on any two probability spaces, have the same law on `ι → ℝ` (product
σ-algebra) if all their finite families have the same law. -/
theorem map_eq_map_of_finite {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ} (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (h : ∀ J : Finset ι, P.map (fun ω (i : J) => X i ω) = P'.map (fun ω (i : J) => X' i ω)) :
    P.map (fun ω i => X i ω) = P'.map (fun ω i => X' i ω) := by
  have hm : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  have hm' : Measurable (fun ω i => X' i ω) := Measurable.of_eval hX'
  have : IsFiniteMeasure (P'.map (fun ω i => X' i ω)) := by infer_instance
  refine IsProjectiveLimit.unique (P := fun J => P.map (fun ω (i : J) => X i ω))
    (isProjectiveLimit_map hm.aemeasurable) fun J => ?_
  exact (isProjectiveLimit_map hm'.aemeasurable J).trans (h J).symm

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

open scoped Classical in
/-- The `h`-th unit vector of `J → ℝ`. -/
private noncomputable def unitVec (J : Finset (NoiseSpace l)) (h : J) : J → ℝ :=
  fun j => if j = h then 1 else 0

private theorem memLp_two (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) : MemLp (ξ h) 2 P :=
  (hξ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two

private theorem measurable_apply (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) :
    Measurable (ξ h) :=
  hξ.measurable_uncurry.of_uncurry_left

private theorem integral_lin [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (J : Finset (NoiseSpace l)) (c : J → ℝ) : (∫ ω, (∑ h : J, c h * ξ h ω) ∂P) = 0 := by
  have hi : ∀ h : J, Integrable (fun ω => c h * ξ h ω) P := fun h =>
    ((memLp_two hξ h).integrable one_le_two).const_mul _
  rw [integral_finsetSum _ fun h _ => hi h]
  simp [integral_const_mul, hξ.integral_eq_zero]

private theorem integral_lin_sq [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (J : Finset (NoiseSpace l)) (c : J → ℝ) :
    (∫ ω, (∑ h : J, c h * ξ h ω) ^ 2 ∂P) =
      ∑ h : J, ∑ h' : J, c h * c h' * ⟪(h : NoiseSpace l), (h' : NoiseSpace l)⟫_ℝ := by
  have hi : ∀ h h' : J, Integrable (fun ω => c h * ξ h ω * (c h' * ξ h' ω)) P := fun h h' => by
    refine (((memLp_two hξ h).integrable_mul (memLp_two hξ h')).const_mul (c h * c h')).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  simp only [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun h _ => integrable_finsetSum _ fun h' _ => hi h h']
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [integral_finsetSum _ fun h' _ => hi h h']
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [← hξ.integral_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)

/-- Mean and variance of a linear functional of finitely many values of the noise. -/
private theorem stats [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (J : Finset (NoiseSpace l)) (L : StrongDual ℝ (J → ℝ)) :
    (P.map fun ω (h : J) => ξ h ω)[L] = 0 ∧
    Var[L; P.map fun ω (h : J) => ξ h ω] =
      ∑ h : J, ∑ h' : J, L (unitVec J h) * L (unitVec J h') *
        ⟪(h : NoiseSpace l), (h' : NoiseSpace l)⟫_ℝ := by
  classical
  have hX : Measurable (fun ω (h : J) => ξ h ω) :=
    Measurable.of_eval fun h : J => measurable_apply hξ h
  have lin : ∀ ω, L (fun h : J => ξ h ω) = ∑ h : J, L (unitVec J h) * ξ h ω := by
    intro ω
    have hx : (fun h : J => ξ h ω) = ∑ h : J, ξ h ω • unitVec J h := by
      funext j
      simp [unitVec, Finset.sum_apply]
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hL : Measurable L := L.continuous.measurable
  have h0 : ∫ ω, L (fun h : J => ξ h ω) ∂P = 0 := by simp only [lin, integral_lin hξ]
  refine ⟨by rw [integral_map hX.aemeasurable hL.aestronglyMeasurable]; exact h0, ?_⟩
  rw [variance_map hL.aemeasurable hX.aemeasurable,
    variance_of_integral_eq_zero (hL.comp hX).aemeasurable (by simpa using h0)]
  simp only [Function.comp_apply, lin, integral_lin_sq hξ]

/-- Finite families of values of two white noises have the same law. -/
theorem IsWhiteNoise.map_restrict_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ' : NoiseSpace l → Ω' → ℝ}
    (hξ : IsWhiteNoise l ξ P) (hξ' : IsWhiteNoise l ξ' P') (J : Finset (NoiseSpace l)) :
    P.map (fun ω (h : J) => ξ h ω) = P'.map (fun ω (h : J) => ξ' h ω) := by
  have i1 : IsGaussian (P.map (fun ω (h : J) => ξ h ω)) :=
    (hξ.isGaussianProcess.hasGaussianLaw J).isGaussian_map
  have i2 : IsGaussian (P'.map (fun ω (h : J) => ξ' h ω)) :=
    (hξ'.isGaussianProcess.hasGaussianLaw J).isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have e1 : (P.map (fun ω (h : J) => ξ h ω))[L] = (P'.map (fun ω (h : J) => ξ' h ω))[L] := by
    rw [(stats hξ J L).1, (stats hξ' J L).1]
  have e2 : Var[L; P.map (fun ω (h : J) => ξ h ω)] = Var[L; P'.map (fun ω (h : J) => ξ' h ω)] := by
    rw [(stats hξ J L).2, (stats hξ' J L).2]
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal, e1, e2]

/-- **The law of a white noise.** Two white noises on `ℝ × 𝕋_l` have the same law on
`NoiseSpace l → ℝ`. -/
theorem Foundations.noiseLaw : KPZ.Foundations.NoiseLaw.Stmt := by
  intro l Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ'
  exact map_eq_map_of_finite (measurable_apply hξ) (measurable_apply hξ') (hξ.map_restrict_eq hξ')

end KPZ
