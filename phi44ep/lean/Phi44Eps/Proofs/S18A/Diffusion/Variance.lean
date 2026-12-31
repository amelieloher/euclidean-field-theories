module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.Sources.Finite
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The variance of one spin is positive

Paper `paper/phi44eps.tex`, line 7581: the denominator `𝔼[f(h_r)²]` of the static correlation is not zero. The single-spin measure is not concentrated at `0`, so in a finite ferromagnet at zero
field no spin vanishes almost surely.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.BlockDiffusion

/-- The single-spin measure charges the complement of `0`. -/
private theorem singleSpin_compl_zero {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) : singleSpin g b {0}ᶜ ≠ 0 := by
  by_cases hg : g = ⊤
  · subst hg
    have hb : √b ≠ 0 := (Real.sqrt_pos.2 (hgb.2 rfl)).ne'
    have hm : √b ∈ ({0}ᶜ : Set ℝ) := hb
    rw [singleSpin_top, Measure.add_apply, Measure.dirac_apply_of_mem hm]
    simp
  · intro h
    have hac : (volume : Measure ℝ) ≪ singleSpin g b := by
      rw [singleSpin, ite_eq_right hg]
      exact withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    have h1 := hac h
    rw [measure_compl (measurableSet_singleton 0) (by simp)] at h1
    simp at h1

variable {X : Type} [Fintype X]

/-- A spin of a finite ferromagnet does not vanish almost surely. -/
private theorem not_ae_zero {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) : ¬ ∀ᵐ φ ∂ferroLaw g b J h, φ x = 0 := by
  classical
  intro h0
  have hsf : SigmaFinite (singleSpin g b) := by
    by_cases hg : g = ⊤
    · subst hg
      rw [singleSpin_top]
      infer_instance
    · rw [singleSpin, ite_eq_right hg]
      infer_instance
  have hac : ferroRef g b X ≪ ferroLaw g b J h := by
    refine Measure.AbsolutelyContinuous.trans ?_ (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (ferroPartition_lt_top hgb.1 b J h).ne))
    rw [ferroMeasure_eq]
    exact withDensity_absolutelyContinuous' (((continuous_ferroExponent J h).rexp).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun φ => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have h1 : (ferroRef g b X).map (Function.eval x) {0}ᶜ = 0 := by
    rw [Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton 0).compl]
    exact hac h0
  rw [ferroRef, Measure.pi_map_eval, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
  refine h1.elim (fun h2 => ?_) (singleSpin_compl_zero hgb)
  rw [Finset.prod_eq_zero_iff] at h2
  obtain ⟨y, -, hy⟩ := h2
  exact singleSpin_ne_zero g b (Measure.measure_univ_eq_zero.1 hy)

/-- At zero field the variance of every spin is positive. -/
theorem fieldCov_self_pos {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) (J : Matrix X X ℝ) (x : X) : 0 < fieldCov (ferroLaw g b J 0) x x := by
  have hμ : IsProbabilityMeasure (ferroLaw g b J 0) := isProbabilityMeasure_ferroLaw hgb.1 _ _ _
  have hL : MemLp (fun φ : X → ℝ => φ x) 2 (ferroLaw g b J 0) := by
    have hE := (hasExpMoments_ferroLaw hgb.1 b J 0).2
    refine memLp_of_mem_interior_integrableExpSet ?_ 2
    have hset : integrableExpSet (fun φ : X → ℝ => φ x) (ferroLaw g b J 0) = Set.univ := Set.eq_univ_of_forall fun t => by
      refine (hE {x} |t|).mono' (by fun_prop : Continuous fun φ : X → ℝ => Real.exp (t * φ x)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, Finset.sum_singleton, ← abs_mul]
      exact Real.exp_le_exp.mpr (le_abs_self _)
    rw [hset, interior_univ]
    trivial
  have h0 : ∫ φ : X → ℝ, φ x ∂ferroLaw g b J 0 = 0 := by
    have h1 := integral_map (μ := ferroLaw g b J 0) (φ := fun φ : X → ℝ => -φ) measurable_neg.aemeasurable (f := fun φ : X → ℝ => φ x) (measurable_pi_apply x).aestronglyMeasurable
    rw [Sources.ferroLaw_map_neg hgb.1, neg_zero] at h1
    simp only [Pi.neg_apply, integral_neg] at h1
    linarith
  rw [fieldCov, covariance_eq_sub hL hL, h0, zero_mul, sub_zero]
  have hi : Integrable (fun φ : X → ℝ => φ x * φ x) (ferroLaw g b J 0) := hL.integrable_mul hL
  refine (integral_nonneg fun φ => mul_self_nonneg (φ x)).lt_of_ne fun h2 => not_ae_zero hgb J 0 x ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun φ => mul_self_nonneg (φ x)) hi).1 h2.symm] with φ hφ
  exact mul_self_eq_zero.1 hφ

end Phi44Eps.Proofs.BlockDiffusion
