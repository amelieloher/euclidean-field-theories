module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.Sources.Finite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The mean of the spins as a function of the field

Paper `paper/phi44eps.tex`, line 6121: `m(h + f) - m(h) ≤ G(0) f` for a finite ferromagnet and `f ≥ 0`. The derivative of `t ↦ m(h + t f)` is `G(h + t f) f`, and `G(h + t f) ≤ G(0)`
by Lemma 5.5(ii).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace ObsCoupling

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

/-- The spins have finite second moments. -/
theorem memLp_spin (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) : MemLp (fun φ : X → ℝ => φ x) 2 (ferroLaw g b J h) := by
  have hE := (hasExpMoments_ferroLaw hg b J h).2
  refine memLp_of_mem_interior_integrableExpSet ?_ 2
  have hset : integrableExpSet (fun φ : X → ℝ => φ x) (ferroLaw g b J h) = Set.univ := Set.eq_univ_of_forall fun t => by
    refine (hE {x} |t|).mono' (by fun_prop : Continuous fun φ : X → ℝ => Real.exp (t * φ x)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Finset.sum_singleton, ← abs_mul]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  rw [hset, interior_univ]
  trivial

/-- At zero field the mean vanishes, so the second moments are the covariances. -/
private theorem pairMoment_eq_fieldCov (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (x y : X) : pairMoment (ferroLaw g b J 0) x y = fieldCov (ferroLaw g b J 0) x y := by
  have hμ : IsProbabilityMeasure (ferroLaw g b J 0) := isProbabilityMeasure_ferroLaw hg _ _ _
  have h0 : ∫ φ : X → ℝ, φ x ∂ferroLaw g b J 0 = 0 := by
    have h1 := integral_map (μ := ferroLaw g b J 0) (φ := fun φ : X → ℝ => -φ) measurable_neg.aemeasurable (f := fun φ : X → ℝ => φ x) (measurable_pi_apply x).aestronglyMeasurable
    rw [Sources.ferroLaw_map_neg hg, neg_zero] at h1
    simp only [Pi.neg_apply, integral_neg] at h1
    linarith
  rw [fieldCov, covariance_eq_sub (memLp_spin hg b J 0 x) (memLp_spin hg b J 0 y), h0, zero_mul, sub_zero]
  rfl

/-- `m(h + f) - m(h) ≤ G(0) f` for `f ≥ 0`. -/
theorem fieldMean_sub_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : X → ℝ) {f : X → ℝ} (hf : 0 ≤ f) (x : X) :
    fieldMean (ferroLaw g b J (h + f)) x - fieldMean (ferroLaw g b J h) x ≤ ∑ y, fieldCov (ferroLaw g b J 0) x y * f y := by
  let u (t : ℝ) : ℝ := fieldMean (ferroLaw g b J (h + t • f)) x
  have hu (t : ℝ) : HasDerivAt u (∑ y, fieldCov (ferroLaw g b J (h + t • f)) x y * f y) t := by
    have h1 := (fieldDerivatives X g b J (h + t • f) f hgb hJ.1).2.1 x
    have h2 := HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using h1)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change u s = fieldMean (ferroLaw g b J (h + t • f + (s - t) • f)) x
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hle (t : ℝ) : ∑ y, fieldCov (ferroLaw g b J (h + t • f)) x y * f y ≤ ∑ y, fieldCov (ferroLaw g b J 0) x y * f y :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (((arbitraryFieldCovariance X g b J (h + t • f) hgb hJ).2.2 x y).2.trans_eq (pairMoment_eq_fieldCov hgb.1 b J x y)) (hf y)
  have h3 := image_sub_le_mul_sub_of_deriv_le (f := u) (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv.trans_le (hle t)) (zero_le_one' ℝ)
  simpa only [u, one_smul, zero_smul, add_zero, sub_zero, mul_one] using h3

end ObsCoupling

end Phi44Eps.Proofs
