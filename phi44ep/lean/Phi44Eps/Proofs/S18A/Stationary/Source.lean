module

public import Phi44Eps.Defs.Core.FreeState
public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.Sources.Laplace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The logarithm of the Laplace transform of a finite ferromagnet

Paper `paper/phi44eps.tex`, lines 7785–7793. For a ferromagnet with source `a` let `W(a) = log E[e^{⟨a,φ⟩}]`. Its derivative in the direction `d` is `⟨d, m(a)⟩`, and `m` is Lipschitz with the rows of `G` (e.exist.mlip). So `W` is
Lipschitz (`abs_logLaplace_sub_le`), and its differences determine the mean up to a second order error (`abs_taylor_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FrozenLimit

variable {X : Type} [Fintype X]

/-- `log E[e^{⟨a,φ⟩}]`. -/
@[expose] noncomputable def logLaplace (P : Measure (X → ℝ)) (a : X → ℝ) : ℝ := Real.log (∫ φ, Real.exp (∑ x, a x * φ x) ∂P)

variable {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

private theorem integrable_exp (hg : 0 < g) (h a : X → ℝ) : Integrable (fun φ => Real.exp (∑ x, a x * φ x)) (ferroLaw g b J h) := Sources.integrable_exp_linearSum hg b J h a

theorem laplace_pos (hg : 0 < g) (h a : X → ℝ) : 0 < ∫ φ, Real.exp (∑ x, a x * φ x) ∂ferroLaw g b J h := by
  have := isProbabilityMeasure_ferroLaw hg b J h
  exact integral_exp_pos (integrable_exp hg h a)

private theorem integrable_apply (hg : 0 < g) (h : X → ℝ) (x : X) : Integrable (fun φ : X → ℝ => φ x) (ferroLaw g b J h) := by
  have hE := hasExpMoments_ferroLaw hg b J h
  refine (hE.2 {x} 1).mono' (measurable_pi_apply x).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Finset.sum_singleton, one_mul, Real.norm_eq_abs]
  linarith only [Real.add_one_le_exp |φ x|]

/-- **The derivative of `W` is the mean.** -/
private theorem hasDerivAt_zero (hg : 0 < g) (a d : X → ℝ) :
    HasDerivAt (fun u : ℝ => logLaplace (ferroLaw g b J 0) (a + u • d)) (∑ x, d x * fieldMean (ferroLaw g b J a) x) 0 := by
  have hP := isProbabilityMeasure_ferroLaw hg b J a
  set ν := ferroLaw g b J a with hν
  let Y : (X → ℝ) → ℝ := fun φ => ∑ x, d x * φ x
  have hint (u : ℝ) : Integrable (fun φ => Real.exp (u * Y φ)) ν := by
    refine (integrable_exp hg a (u • d)).congr (ae_of_all _ fun φ => ?_)
    simp only [Y, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hset : integrableExpSet Y ν = Set.univ := Set.eq_univ_of_forall fun u => hint u
  have h1 := hasDerivAt_mgf (X := Y) (μ := ν) (t := 0) (by rw [hset, interior_univ]; exact Set.mem_univ _)
  have h0 : mgf Y ν 0 = 1 := by simp
  have h2 := h1.log (by rw [h0]; exact one_ne_zero)
  have e1 : ∫ φ, Y φ * Real.exp (0 * Y φ) ∂ν = ∑ x, d x * fieldMean ν x := by
    simp only [zero_mul, Real.exp_zero, mul_one, Y]
    rw [integral_finsetSum _ fun x _ => (integrable_apply hg a x).const_mul (d x)]
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
  have hZ := laplace_pos (b := b) (J := J) hg 0 a
  have e2 (u : ℝ) : logLaplace (ferroLaw g b J 0) (a + u • d) = logLaplace (ferroLaw g b J 0) a + Real.log (mgf Y ν u) := by
    have h3 : mgf Y ν u = (∫ φ, Real.exp (∑ x, (a + u • d) x * φ x) ∂ferroLaw g b J 0) / ∫ φ, Real.exp (∑ x, a x * φ x) ∂ferroLaw g b J 0 := by
      have h4 := Sources.ferroLaw_add_source hg b J 0 a
      rw [zero_add] at h4
      rw [mgf, hν, h4, integral_tilted, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      change Real.exp (∑ x, a x * φ x) / (∫ φ, Real.exp (∑ x, a x * φ x) ∂ferroLaw g b J 0) * Real.exp (u * ∑ x, d x * φ x) = Real.exp (∑ x, (a + u • d) x * φ x) / _
      have h5 : ∑ x, (a + u • d) x * φ x = ∑ x, a x * φ x + u * ∑ x, d x * φ x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h5, Real.exp_add]
      ring
    rw [h3, Real.log_div (laplace_pos hg 0 _).ne' hZ.ne', logLaplace, logLaplace]
    ring
  rw [h0, div_one] at h2
  exact ((h2.const_add (logLaplace (ferroLaw g b J 0) a)).congr_deriv e1).congr_of_eventuallyEq (Filter.Eventually.of_forall e2)

theorem hasDerivAt_logLaplace (hg : 0 < g) (a d : X → ℝ) (r : ℝ) :
    HasDerivAt (fun u : ℝ => logLaplace (ferroLaw g b J 0) (a + u • d)) (∑ x, d x * fieldMean (ferroLaw g b J (a + r • d)) x) r := by
  have h := HasDerivAt.comp_sub_const (x := r) (a := r) (f := fun u : ℝ => logLaplace (ferroLaw g b J 0) (a + r • d + u • d)) (by rw [sub_self]; exact hasDerivAt_zero hg (a + r • d) d)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [add_assoc, ← add_smul, add_sub_cancel]

variable {χ : ℝ}

/-- The rows of `G` and the source. -/
private theorem row_le (hG : ∀ x z, 0 ≤ pairMoment (ferroLaw g b J 0) x z) (hχ : ∀ x, ∑ z, pairMoment (ferroLaw g b J 0) x z ≤ χ) {f : X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ z, |f z| ≤ B) (x : X) :
    ∑ z, pairMoment (ferroLaw g b J 0) x z * |f z| ≤ χ * B := by
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z) (hG x z)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hχ x) hB

/-- The mean is Lipschitz in the source, in the maximum norm. -/
theorem abs_mean_sub_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (hG : ∀ x z, 0 ≤ pairMoment (ferroLaw g b J 0) x z) (hχ : ∀ x, ∑ z, pairMoment (ferroLaw g b J 0) x z ≤ χ)
    (a a' : X → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, |a x - a' x| ≤ B) (x : X) : |fieldMean (ferroLaw g b J a) x - fieldMean (ferroLaw g b J a') x| ≤ χ * B := by
  have h1 := Sources.abs_fieldMean_sub_le hgb hJ a' (a - a') x
  rw [add_sub_cancel] at h1
  exact h1.trans (row_le hG hχ hB h x)

/-- A pairing with a mean. -/
theorem abs_pair_le {c m : X → ℝ} {A B : ℝ} (hB : 0 ≤ B) (hc : ∑ x, |c x| ≤ A) (hm : ∀ x, |m x| ≤ B) : |∑ x, c x * m x| ≤ A * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hc hB)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hm x) (abs_nonneg _)

/-- **`W` is Lipschitz.** -/
theorem abs_logLaplace_sub_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (hG : ∀ x z, 0 ≤ pairMoment (ferroLaw g b J 0) x z) (hχ : ∀ x, ∑ z, pairMoment (ferroLaw g b J 0) x z ≤ χ)
    (h0 : ∀ x, fieldMean (ferroLaw g b J 0) x = 0) (hχ0 : 0 ≤ χ) (a a' : X → ℝ) {A B : ℝ} (hB : 0 ≤ B) (hA : ∑ x, |a x - a' x| ≤ A) (h : ∀ x, |a x| ≤ B) (h' : ∀ x, |a' x| ≤ B) :
    |logLaplace (ferroLaw g b J 0) a - logLaplace (ferroLaw g b J 0) a'| ≤ A * (χ * B) := by
  have hd (r : ℝ) := hasDerivAt_logLaplace (b := b) (J := J) hgb.1 a' (a - a') r
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u : ℝ => logLaplace (ferroLaw g b J 0) (a' + u • (a - a'))) (C := A * (χ * B))
    (fun r _ => (hd r).hasDerivWithinAt) fun r hr => by
      refine abs_pair_le (mul_nonneg hχ0 hB) hA fun x => ?_
      have h1 := abs_mean_sub_le hgb hJ hG hχ (a' + r • (a - a')) 0 hB (fun x => ?_) x
      · rwa [h0, sub_zero] at h1
      · have e : (a' + r • (a - a')) x - (0 : X → ℝ) x = (1 - r) * a' x + r * a x := by
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
          ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2.le)]
        nlinarith only [mul_le_mul_of_nonneg_left (h x) hr.1, mul_le_mul_of_nonneg_left (h' x) (sub_nonneg.2 hr.2.le)]
  simpa only [one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs] using key

/-- **The mean from differences of `W`.** -/
theorem abs_taylor_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (hG : ∀ x z, 0 ≤ pairMoment (ferroLaw g b J 0) x z) (hχ : ∀ x, ∑ z, pairMoment (ferroLaw g b J 0) x z ≤ χ)
    (hχ0 : 0 ≤ χ) (a d : X → ℝ) {A B : ℝ} (hB : 0 ≤ B) (hA : ∑ x, |d x| ≤ A) (hd : ∀ x, |d x| ≤ B) {t : ℝ} (ht : 0 < t) :
    |(logLaplace (ferroLaw g b J 0) (a + t • d) - logLaplace (ferroLaw g b J 0) a) / t - ∑ x, d x * fieldMean (ferroLaw g b J a) x| ≤ A * (χ * (t * B)) := by
  set D := ∑ x, d x * fieldMean (ferroLaw g b J a) x with hD
  have h1 (r : ℝ) : HasDerivAt (fun u : ℝ => logLaplace (ferroLaw g b J 0) (a + u • d) - u * D) (∑ x, d x * (fieldMean (ferroLaw g b J (a + r • d)) x - fieldMean (ferroLaw g b J a) x)) r := by
    refine ((hasDerivAt_logLaplace hgb.1 a d r).sub ((hasDerivAt_id r).mul_const D)).congr_deriv ?_
    simp only [mul_sub, Finset.sum_sub_distrib, one_mul, hD]
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := A * (χ * (t * B))) (fun r _ => (h1 r).hasDerivWithinAt) (fun r hr => by
    refine abs_pair_le (by positivity) hA fun x => ?_
    refine abs_mean_sub_le hgb hJ hG hχ _ _ (by positivity) (fun x => ?_) x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg hr.1]
    exact mul_le_mul hr.2.le (hd x) (abs_nonneg _) ht.le) t (Set.right_mem_Icc.2 ht.le)
  simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at key
  have e : (logLaplace (ferroLaw g b J 0) (a + t • d) - logLaplace (ferroLaw g b J 0) a) / t - D =
      (logLaplace (ferroLaw g b J 0) (a + t • d) - t * D - logLaplace (ferroLaw g b J 0) a) / t := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact key

end Phi44Eps.Proofs.FrozenLimit
