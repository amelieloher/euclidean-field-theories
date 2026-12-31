module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Infrared.Domination
import Phi44.Proofs.S9.Infrared.GradientPairing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-! The quartic spin weight and the exponential-moment form of e.infrared. -/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix

namespace Phi44.Proofs.Infrared

private theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    [SigmaFinite μ] {g : ℝ → ℝ} (hg' : Integrable g μ)
    (h0 : ∀ x, 0 ≤ g x) :
    Measure.pi (fun _ : ι => μ.withDensity (fun u => ENNReal.ofReal (g u))) =
    (Measure.pi (fun _ : ι => μ)).withDensity (fun v => ENNReal.ofReal (∏ i, g (v i))) := by
  have hfinite : IsFiniteMeasure (μ.withDensity (fun u => ENNReal.ofReal (g u))) :=
    isFiniteMeasure_withDensity (by
      change (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≠ ⊤
      rw [← ofReal_integral_eq_lintegral_ofReal hg' (Eventually.of_forall h0)]
      exact ENNReal.ofReal_ne_top)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hrest : ∀ i, Integrable g (μ.restrict (s i)) := fun i => hg'.restrict
  have hprod : Integrable (fun v : ι → ℝ => ∏ i, g (v i))
      (Measure.pi (fun i => μ.restrict (s i))) := Integrable.fintype_prod hrest
  rw [← ofReal_integral_eq_lintegral_ofReal hprod (Eventually.of_forall fun v =>
    Finset.prod_nonneg fun i _ => h0 (v i))]
  rw [integral_fintype_prod_eq_prod (fun _ => g)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg h0)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i)]
    exact ofReal_integral_eq_lintegral_ofReal (hrest i) (Eventually.of_forall h0)

private noncomputable def siteExponent (mass g u : ℝ) : ℝ := -(mass / 2 * u^2 + g / 4 * u^4)

private theorem integrable_siteWeight (mass : ℝ) {g : ℝ} (hg : 0 < g) :
    Integrable (fun u : ℝ => Real.exp (siteExponent mass g u)) := by
  let a := 1 - mass / 2
  have hbound (u : ℝ) : siteExponent mass g u ≤ a^2 / g - u^2 := by
    have hs : 0 ≤ g / 4 * (u^2 - 2 * a / g)^2 := by positivity
    unfold siteExponent
    field_simp [hg.ne'] at hs ⊢
    dsimp [a] at hs ⊢
    nlinarith only [hs]
  have hgauss : Integrable (fun u : ℝ => Real.exp (-(u^2))) := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  refine (hgauss.const_mul (Real.exp (a^2 / g))).mono' (by unfold siteExponent; fun_prop)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← sub_eq_add_neg]
  exact Real.exp_le_exp.mpr (hbound u)

private noncomputable def siteMeasure (mass g : ℝ) : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal (Real.exp (siteExponent mass g u))

private theorem siteMeasure_finite (mass : ℝ) {g : ℝ} (hg : 0 < g) :
    IsFiniteMeasure (siteMeasure mass g) := by
  refine isFiniteMeasure_withDensity ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_siteWeight mass hg)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

variable {N : ℕ} [NeZero N]

private noncomputable def spinMeasure (mass g : ℝ) : Measure (TorusField N) :=
  Measure.pi fun _ => siteMeasure mass g

private noncomputable def sumSiteExponent (mass g : ℝ) (φ : TorusField N) : ℝ :=
  ∑ x, siteExponent mass g (φ x)

private theorem spinMeasure_eq (mass : ℝ) {g : ℝ} (hg : 0 < g) :
    (spinMeasure mass g : Measure (TorusField N)) =
      volume.withDensity (fun φ => ENNReal.ofReal (Real.exp (sumSiteExponent mass g φ))) := by
  unfold spinMeasure siteMeasure
  rw [pi_withDensity_ofReal volume (integrable_siteWeight mass hg) (fun _ => (Real.exp_pos _).le),
    ← volume_pi]
  simp only [sumSiteExponent, Real.exp_sum]

private noncomputable def bondExponent (φ : TorusField N) : ℝ :=
  -(1 / 2 : ℝ) * ∑ b : Bond N, Bond.gradient φ b ^ 2

private theorem split_energy (mass g : ℝ) (φ : TorusField N) :
    -gibbsEnergy N mass g φ = sumSiteExponent mass g φ + bondExponent φ := by
  simp only [gibbsEnergy, sumSiteExponent, siteExponent, bondExponent,
    Fintype.sum_prod_type, Bond.gradient, torusGrad, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

private theorem shift_integrable (ν : Measure (TorusField N)) [IsFiniteMeasure ν]
    (k : Bond N → ℝ) :
    Integrable (fun φ => Real.exp (-(1 / 2 : ℝ) *
      ∑ b : Bond N, (Bond.gradient φ b - k b)^2)) ν := by
  have hm (b : Bond N) : Measurable (fun φ : TorusField N => Bond.gradient φ b) :=
    (measurable_pi_apply b).comp measurable_bondGradient
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun φ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Gaussian domination for a test in the range of the negative torus Laplacian. -/
theorem torus_exp_moment_le (hN : Even N) (mass : ℝ) {g : ℝ} (hg : 0 < g)
    (hGibbs : HasGibbsDensity (gibbsEnergy N mass g)) (v w : TorusField N)
    (hw : (-laplacian N) *ᵥ w = v) (t : ℝ) :
    Integrable (fun φ => Real.exp (t * (v ⬝ᵥ φ))) (torusGibbs N mass g) ∧
      (∫ φ, Real.exp (t * (v ⬝ᵥ φ)) ∂torusGibbs N mass g) ≤
        Real.exp (t^2 / 2 * (v ⬝ᵥ w)) := by
  let ν : Measure (TorusField N) := spinMeasure mass g
  let _ : IsFiniteMeasure (siteMeasure mass g) := siteMeasure_finite mass hg
  let _ : IsFiniteMeasure ν := by unfold ν spinMeasure; infer_instance
  let Z := shiftedPartition ν (fun φ b => Bond.gradient φ b) 1
  let k : Bond N → ℝ := fun b => t * Bond.gradient w b
  let C := t^2 / 2 * (v ⬝ᵥ w)
  let weight := fun φ : TorusField N => ENNReal.ofReal (Real.exp (sumSiteExponent mass g φ))
  have hweight : Measurable weight := by unfold weight sumSiteExponent siteExponent; fun_prop
  have hfinite : ∀ φ, weight φ < ∞ := fun _ => ENNReal.ofReal_lt_top
  have hνeq : ν = volume.withDensity weight := spinMeasure_eq mass hg
  have hzero : Z 0 = ∫ φ, Real.exp (-gibbsEnergy N mass g φ) := by
    change (∫ φ, Real.exp (-(1 / 2 : ℝ) *
      ∑ b : Bond N, (Bond.gradient φ b - (0 : Bond N → ℝ) b)^2) ∂ν) = _
    simp only [Pi.zero_apply, sub_zero]
    change (∫ φ, Real.exp (bondExponent φ) ∂ν) = _
    rw [hνeq, integral_withDensity_eq_integral_toReal_smul hweight (Filter.Eventually.of_forall hfinite)]
    simp only [weight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add,
      split_energy]
  have hν : ν ≠ 0 := by
    intro hn
    have hz : Z 0 = 0 := by simp [Z, hn, shiftedPartition]
    exact (ne_of_gt hGibbs.2) (hzero.symm.trans hz)
  have he (φ : TorusField N) :
      -gibbsEnergy N mass g φ + t * (v ⬝ᵥ φ) =
        sumSiteExponent mass g φ +
        (C + (-(1 / 2 : ℝ) * ∑ b : Bond N, (Bond.gradient φ b - k b)^2)) := by
    rw [split_energy]
    dsimp only [k, C, bondExponent]
    rw [shifted_gradient_exponent φ v w hw t]
    ring
  have hshift := shift_integrable ν k
  constructor
  · rw [torusGibbs, integrable_tilted_iff hGibbs.1]
    simp_rw [smul_eq_mul, ← Real.exp_add, he, Real.exp_add]
    have hi := hshift.const_mul (Real.exp C)
    rw [hνeq, integrable_withDensity_iff_integrable_smul' hweight (Eventually.of_forall hfinite)] at hi
    simpa only [weight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using hi
  · rw [torusGibbs, integral_exp_tilted]
    simp_rw [Pi.add_apply, he, Real.exp_add]
    have hZk : Real.exp C * Z k =
        ∫ φ, Real.exp (sumSiteExponent mass g φ) *
          (Real.exp C * Real.exp (-(1 / 2 : ℝ) *
            ∑ b : Bond N, (Bond.gradient φ b - k b)^2)) := by
      change Real.exp C * (∫ φ, Real.exp (-(1 / 2 : ℝ) *
        ∑ b : Bond N, (Bond.gradient φ b - k b)^2) ∂ν) = _
      rw [← integral_const_mul, hνeq,
        integral_withDensity_eq_integral_toReal_smul hweight (Filter.Eventually.of_forall hfinite)]
      simp only [weight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [← hZk, ← hzero]
    apply (div_le_iff₀ (hzero ▸ hGibbs.2)).2
    exact mul_le_mul_of_nonneg_left (shiftedPartition_le_zero hN _ hν one_pos k) (Real.exp_pos _).le

end Phi44.Proofs.Infrared
