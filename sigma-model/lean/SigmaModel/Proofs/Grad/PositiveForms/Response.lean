module

public import SigmaModel.Proofs.Grad.PositiveForms.Moments
public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Stiff.LocalMinimum.Coordinates

/-!
# Response moments for GradVelocityPositiveForms
P2:L3417–3434. Transfer the regular-lift estimate to the supplied weak solution
and control the truncated chart displacement by the raw coordinate.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.GradVelocityPositiveForms

open Compact Stiff Grad

variable {g : Grid} {d : ℕ}
variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

theorem measurable_q (hτ : 0 < D.tests.τ) (hframe : Stiff.IsFrame (D.pred V) E) (x : g.X) :
    Measurable (fun z => D.q V E z x) := by
  have hcoord : Continuous (fun z : EuclidCoords g.X d => euclidSite z x) := by
    unfold euclidSite
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun i => continuous_apply (x, i))
  have hc := (ConditionalLocalMinimum.cutCoord_smooth (d := d) D.trunc hτ).continuous.comp hcoord
  obtain ⟨e, he⟩ := (hframe x).2.1
  simp only [ConditionalData.q, spinAt, he]
  exact (((continuous_const.sub (hc.norm.pow 2)).sqrt.smul continuous_const).add
    (e.continuous.comp hc)).measurable

theorem chart_displacement (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (hframe : Stiff.IsFrame (D.pred V) E) (z : EuclidCoords g.X d) (x : g.X) :
    ‖D.q V E z x - D.pred V x‖ ≤ 2 * ‖euclidSite z x‖ := by
  set y := cutCoord D.trunc D.tests.τ (euclidSite z x) with hy
  obtain ⟨e, he⟩ := (hframe x).2.1
  have ht : ‖y‖ ≤ 1 := (ConditionalLocalMinimum.cutCoord_bound D.trunc hτ _).trans (by linarith)
  have ht' : ‖y‖ ≤ ‖euclidSite z x‖ := by
    rw [hy, cutCoord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (D.trunc.bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.trunc.bounds _).2
  have hnon : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hroot : Real.sqrt (1 - ‖y‖ ^ 2) ≤ 1 := by
    have hh : 1 - ‖y‖ ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    calc Real.sqrt (1 - ‖y‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hh
      _ = 1 := Real.sqrt_one
  have hroot' : 1 - ‖y‖ ≤ Real.sqrt (1 - ‖y‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [mul_nonneg (norm_nonneg y) (sub_nonneg.mpr ht)]
  have hh : D.q V E z x - D.pred V x =
      (Real.sqrt (1 - ‖y‖ ^ 2) - 1) • D.pred V x + e y := by
    unfold ConditionalData.q
    rw [← hy, spinAt, he, sub_smul, one_smul]
    abel
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, (hframe x).1, mul_one, e.norm_map,
    abs_of_nonpos (sub_nonpos.mpr hroot)]
  linarith

theorem chart_moment {μ : Measure (EuclidCoords g.X d)}
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (hframe : Stiff.IsFrame (D.pred V) E)
    {p : ℝ≥0} {M : ℝ} (x : g.X)
    (h : MomentBound μ p (fun z => euclidSite z x) M) :
    MomentBound μ p (fun z => D.q V E z x - D.pred V x) (2 * M) :=
  h.scaled ((measurable_q hτ hframe x).sub measurable_const).aestronglyMeasurable
    zero_le_two (fun z => chart_displacement hτ hτ1 hframe z x)

end SigmaModel.GradVelocityPositiveForms
