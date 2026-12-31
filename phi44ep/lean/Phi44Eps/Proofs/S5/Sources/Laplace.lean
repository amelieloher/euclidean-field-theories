module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.Sources.Finite
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The influence of the source on means and Laplace transforms

Paper `paper/phi44eps.tex`, lines 929 and 1060. In a finite ferromagnet let `L(h,t) = E_h[e^{⟨t,φ⟩}]`. By Lemma 5.5(ii) the mean satisfies `|m(h+f)(x) - m(h)(x)| ≤ ∑_z G(0)(x,z)|f(z)|`.
The derivative of `log L(h,t)` in the source `h` in the direction `d` is `⟨d, m(h+t) - m(h)⟩`, because the weight `e^{⟨t,φ⟩}` is a change of the source. So
`|log L(h+d,t) - log L(h,t)| ≤ ∑_{x,z} |d(x)| G(0)(x,z) |t(z)|`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Sources

variable {X : Type} [Fintype X]

omit [Fintype X] in
private theorem hasDerivAt_shift {Φ : (X → ℝ) → ℝ} {h f : X → ℝ} {D r : ℝ} (H : HasDerivAt (fun u : ℝ => Φ (h + r • f + u • f)) D 0) :
    HasDerivAt (fun u : ℝ => Φ (h + u • f)) D r := by
  have h2 := HasDerivAt.comp_sub_const (x := r) (a := r) (f := fun u : ℝ => Φ (h + r • f + u • f)) (f' := D) (by rwa [sub_self])
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [add_assoc, ← add_smul, add_sub_cancel]

private theorem abs_sub_le_of_deriv {u u' : ℝ → ℝ} {C : ℝ} (hu : ∀ r, HasDerivAt u (u' r) r) (hC : ∀ r, |u' r| ≤ C) : |u 1 - u 0| ≤ C :=
  norm_image_sub_le_of_norm_deriv_le_segment_01' (fun r _ => (hu r).hasDerivWithinAt) fun r _ => hC r

/-- **The influence of the source on the mean.** -/
theorem abs_fieldMean_sub_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h f : X → ℝ) (x : X) :
    |fieldMean (ferroLaw g b J (h + f)) x - fieldMean (ferroLaw g b J h) x| ≤ ∑ z, pairMoment (ferroLaw g b J 0) x z * |f z| := by
  have key := abs_sub_le_of_deriv (u := fun r : ℝ => fieldMean (ferroLaw g b J (h + r • f)) x)
    (fun r => hasDerivAt_shift (Φ := fun k => fieldMean (ferroLaw g b J k) x) ((fieldDerivatives X g b J (h + r • f) f hgb hJ.1).2.1 x))
    (C := ∑ z, pairMoment (ferroLaw g b J 0) x z * |f z|) fun r => by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      obtain ⟨h1, h2⟩ := (arbitraryFieldCovariance X g b J (h + r • f) hgb hJ).2.2 x z
      rw [abs_mul, abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  simpa only [one_smul, zero_smul, add_zero] using key

private theorem continuous_linearSum (t : X → ℝ) : Continuous (linearSum univ t) := by
  unfold linearSum
  fun_prop

private theorem linearSum_eq_exponent (t : X → ℝ) : linearSum univ t = ferroExponent 0 t := by
  funext φ
  simp [linearSum, ferroExponent]

private theorem expBounded_linearSum (t : X → ℝ) : ExpBounded (linearSum univ t) := linearSum_eq_exponent t ▸ expBounded_ferroExponent 0 t

private theorem expBounded_exp_linearSum (t : X → ℝ) : ExpBounded fun φ => Real.exp (linearSum univ t φ) := by
  have hT : 0 ≤ ∑ i, |t i| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ i, |t i|, fun z => ?_⟩
  have h1 : linearSum univ t z ≤ (1 + ∑ i, |t i|) * ∑ i, |z i| := by
    rw [linearSum, mul_sum]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    have := single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    exact mul_le_mul_of_nonneg_right (this.trans (by linarith)) (abs_nonneg _)
  rw [Real.abs_exp]
  exact (Real.exp_le_exp.2 h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))

theorem integrable_exp_linearSum {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h t : X → ℝ) :
    Integrable (fun φ => Real.exp (linearSum univ t φ)) (ferroLaw g b J h) :=
  integrable_ferroLaw hg b J h (Real.continuous_exp.comp (continuous_linearSum t)) (expBounded_exp_linearSum t)

private theorem integral_linearSum {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h d : X → ℝ) :
    ∫ φ, linearSum univ d φ ∂ferroLaw g b J h = ∑ x, d x * fieldMean (ferroLaw g b J h) x := by
  unfold linearSum fieldMean
  rw [integral_finsetSum _ fun x _ => (integrable_ferroLaw hg b J h (continuous_apply x) (FieldCovariance.expBounded_apply x)).const_mul (d x)]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

/-- The derivative of the Laplace transform in the source, through the change of the mean under the weight. -/
private theorem covariance_exp {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h t d : X → ℝ) :
    cov[fun φ => Real.exp (linearSum univ t φ), linearSum univ d; ferroLaw g b J h] =
      (∫ φ, Real.exp (linearSum univ t φ) ∂ferroLaw g b J h) *
        ∑ x, d x * (fieldMean (ferroLaw g b J (h + t)) x - fieldMean (ferroLaw g b J h) x) := by
  have hP := isProbabilityMeasure_ferroLaw hg b J h
  set μ := ferroLaw g b J h with hμ
  have hL : 0 < ∫ φ, Real.exp (linearSum univ t φ) ∂μ := integral_exp_pos (integrable_exp_linearSum hg b J h t)
  have hc := Real.continuous_exp.comp (continuous_linearSum t)
  have m1 : MemLp (fun φ => Real.exp (linearSum univ t φ)) 2 μ :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ((integrable_ferroLaw hg b J h (hc.mul hc)
      (expBounded_mul (expBounded_exp_linearSum t) (expBounded_exp_linearSum t))).congr (ae_of_all _ fun φ => (sq _).symm))
  have m2 : MemLp (linearSum univ d) 2 μ :=
    (memLp_two_iff_integrable_sq (continuous_linearSum d).aestronglyMeasurable).2 ((integrable_ferroLaw hg b J h
      ((continuous_linearSum d).mul (continuous_linearSum d)) (expBounded_mul (expBounded_linearSum d) (expBounded_linearSum d))).congr
        (ae_of_all _ fun φ => (sq _).symm))
  have h1 : ∫ φ, linearSum univ d φ ∂ferroLaw g b J (h + t) =
      (∫ φ, Real.exp (linearSum univ t φ) * linearSum univ d φ ∂μ) / ∫ φ, Real.exp (linearSum univ t φ) ∂μ := by
    rw [ferroLaw_add_source hg, integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    change Real.exp _ / _ * _ = _
    ring
  rw [covariance_eq_sub m1 m2]
  simp only [mul_sub, sum_sub_distrib]
  rw [← integral_linearSum hg, ← integral_linearSum hg, h1, mul_div_cancel₀ _ hL.ne']
  rfl

/-- **The influence of the source on the Laplace transform.** -/
theorem abs_log_laplace_sub_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h d t : X → ℝ) :
    |Real.log (∫ φ, Real.exp (linearSum univ t φ) ∂ferroLaw g b J (h + d)) - Real.log (∫ φ, Real.exp (linearSum univ t φ) ∂ferroLaw g b J h)| ≤
      ∑ x, |d x| * ∑ z, pairMoment (ferroLaw g b J 0) x z * |t z| := by
  have hg := hgb.1
  have hpos (k : X → ℝ) : 0 < ∫ φ, Real.exp (linearSum univ t φ) ∂ferroLaw g b J k := by
    have := isProbabilityMeasure_ferroLaw hg b J k
    exact integral_exp_pos (integrable_exp_linearSum hg b J k t)
  have hder (r : ℝ) : HasDerivAt (fun u : ℝ => Real.log (∫ φ, Real.exp (linearSum univ t φ) ∂ferroLaw g b J (h + u • d)))
      (∑ x, d x * (fieldMean (ferroLaw g b J (h + r • d + t)) x - fieldMean (ferroLaw g b J (h + r • d)) x)) r := by
    have h1 := hasDerivAt_shift (Φ := fun k => ∫ φ, Real.exp (linearSum univ t φ) ∂ferroLaw g b J k)
      (hasDerivAt_integral_field hgb J (h + r • d) d (Real.continuous_exp.comp (continuous_linearSum t)) (expBounded_exp_linearSum t))
    refine (h1.log (hpos _).ne').congr_deriv ?_
    exact (congrArg (· / _) (covariance_exp hg b J (h + r • d) t d)).trans (mul_div_cancel_left₀ _ (hpos _).ne')
  have key := abs_sub_le_of_deriv hder (C := ∑ x, |d x| * ∑ z, pairMoment (ferroLaw g b J 0) x z * |t z|) fun r => by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_fieldMean_sub_le hgb hJ (h + r • d) t x) (abs_nonneg _)
  simpa only [one_smul, zero_smul, add_zero] using key

end Phi44Eps.Proofs.Sources
