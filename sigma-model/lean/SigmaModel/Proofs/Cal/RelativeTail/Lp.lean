module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Two `L^p` bounds for `euclidLp`

A finite linear combination of functions, and the difference of two bounded functions which
agree outside a set of small measure.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalScalarRelativeTail

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] {μ : Measure Ω} {p : ℝ≥0}

/-- The triangle inequality for a finite linear combination, with its integrability. -/
theorem euclidLp_sum_smul_le [NormedSpace ℝ F] {ι : Type*} (hp : 1 ≤ p) (D : Finset ι)
    (a c : ι → ℝ) (f : ι → Ω → F) (hf : ∀ x ∈ D, MemLp (f x) (p : ℝ≥0∞) μ)
    (hb : ∀ x ∈ D, euclidLp μ p (f x) ≤ c x) :
    MemLp (fun r => ∑ x ∈ D, a x • f x r) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun r => ∑ x ∈ D, a x • f x r) ≤ ∑ x ∈ D, |a x| * c x := by
  have hm : ∀ x ∈ D, MemLp (a x • f x) (p : ℝ≥0∞) μ := fun x hx => (hf x hx).const_smul (a x)
  have he : (fun r => ∑ x ∈ D, a x • f x r) = ∑ x ∈ D, a x • f x := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [he]
  refine ⟨memLp_finsetSum' D hm, ?_⟩
  have h1 : eLpNorm (∑ x ∈ D, a x • f x) (p : ℝ≥0∞) μ ≤
      ∑ x ∈ D, eLpNorm (a x • f x) (p : ℝ≥0∞) μ :=
    eLpNorm_sum_le (by exact_mod_cast hp)
  have htop : ∑ x ∈ D, eLpNorm (a x • f x) (p : ℝ≥0∞) μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun x hx => (hm x hx).eLpNorm_ne_top
  refine (ENNReal.toReal_mono htop h1).trans ?_
  rw [ENNReal.toReal_sum fun x hx => (hm x hx).eLpNorm_ne_top]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)

/-- Two functions of norm at most one which differ with probability at most `δ`. -/
theorem euclidLp_sub_le_of_ne [IsFiniteMeasure μ] (hp : 1 ≤ p) (f g : Ω → F)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : ∀ r, ‖f r‖ ≤ 1) (hg : ∀ r, ‖g r‖ ≤ 1) (S : Set Ω) (hS : MeasurableSet S)
    (hfg : ∀ r ∉ S, f r = g r) (δ : ℝ) (hδ : 0 ≤ δ) (hμ : μ S ≤ ENNReal.ofReal δ) :
    MemLp (fun r => f r - g r) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun r => f r - g r) ≤ 2 * δ ^ (1 / (p : ℝ)) := by
  have h2 : ∀ r, ‖f r - g r‖ ≤ 2 := fun r =>
    (norm_sub_le _ _).trans (by linarith [hf r, hg r])
  refine ⟨MemLp.of_bound (hfm.sub hgm) 2 (.of_forall h2), ?_⟩
  have hp0 : (p : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
  have h1 : eLpNorm (fun r => f r - g r) (p : ℝ≥0∞) μ ≤
      eLpNorm (S.indicator fun _ => (2 : ℝ)) (p : ℝ≥0∞) μ := by
    refine eLpNorm_mono_real (hfm.sub hgm) fun r => ?_
    by_cases hr : r ∈ S
    · rw [Set.indicator_of_mem hr]
      exact h2 r
    · rw [Set.indicator_of_notMem hr, hfg r hr, sub_self, norm_zero]
  rw [eLpNorm_indicator_const hS.nullMeasurableSet hp0 ENNReal.coe_ne_top,
    ENNReal.coe_toReal] at h1
  have h3 : ‖(2 : ℝ)‖ₑ * μ S ^ (1 / (p : ℝ)) ≤
      ENNReal.ofReal (2 * δ ^ (1 / (p : ℝ))) := by
    rw [ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_rpow_of_nonneg hδ (by positivity),
      Real.enorm_of_nonneg zero_le_two]
    gcongr
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans h3)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.rpow_nonneg hδ _)))

end SigmaModel.CalScalarRelativeTail
