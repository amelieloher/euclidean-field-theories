module

public import SigmaModel.Proofs.Spin.Prediction.MomentBounds
public import SigmaModel.Proofs.Spin.Prediction.Telescope
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Full and longitudinal value moments
L3509–L3512. The unit harmonic identity controls the longitudinal error
by the squared chord and the exceptional event.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory
open scoped ENNReal NNReal

theorem projection_value {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G H : E) (hH : ‖H‖ = 1) (hG : ‖G‖ ≤ 1) (u : ℝ) (_hu : 0 ≤ u)
    (hdef : 1 - ‖G‖^2 ≤ u) :
    |inner ℝ G H - 1| ≤ (‖G-H‖^2 + u)/2 := by
  have h := norm_sub_sq_real G H
  rw [hH, one_pow] at h
  have hi : inner ℝ G H ≤ 1 := (real_inner_le_norm _ _).trans (by simpa [hH] using hG)
  rw [abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith

theorem projection_moment {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p)
    (G H : Ω → E) (hG : StronglyMeasurable G) (hH : StronglyMeasurable H)
    (hGu : ∀ x, ‖G x‖ ≤ 1) (hHu : ∀ x, ‖H x‖ = 1)
    (s : Set Ω) (hs : MeasurableSet s) (hgood : ∀ x ∉ s, ‖G x‖ = 1)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hch : SpinLpLe μ (2*p) (G-H) A)
    (htail : μ s ^ (p:ℝ)⁻¹ ≤ ENNReal.ofReal B) :
    SpinLpLe μ p (fun x => inner ℝ (G x) (H x) - 1) ((A^2+B)/2) := by
  let u := s.indicator (fun _ => (1 : ℝ))
  have hu : StronglyMeasurable u := stronglyMeasurable_const.indicator hs
  have hu₀ (x : Ω) : 0 ≤ u x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hdef (x : Ω) : 1-‖G x‖^2 ≤ u x := by
    by_cases hx : x ∈ s
    · simp [u,hx]
    · simp [u,hx,hgood x hx]
  have hp₀ : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have huLp : SpinLpLe μ p u B := by
    refine ⟨hu, ?_⟩
    rw [eLpNorm_indicator_const hs.nullMeasurableSet (by exact_mod_cast hp₀)
      ENNReal.coe_ne_top]
    simpa [u] using htail
  let v := fun x => ‖(G-H) x‖
  have hv : StronglyMeasurable v := hch.1.norm
  have hvLp : SpinLpLe μ (2*p) v A := by
    refine ⟨hv, ?_⟩
    change eLpNorm (fun x => ‖(G-H) x‖) _ _ ≤ _
    rw [eLpNorm_norm _ hch.1.aestronglyMeasurable]
    exact hch.2
  have hv₂ := lp_mono_power μ p 2 (by norm_num) v (fun _ => norm_nonneg _) hv
    (fun x => v x^2) (hv.pow _) 1 A zero_le_one hA
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (v x)), one_mul]) hvLp
  have hsum := lp_sub_triangle hp (by positivity : 0 ≤ 1*A^2) hB hv₂ huLp
  have hscale := lp_scale (show 0 ≤ (1/2 : ℝ) by norm_num) hsum
  have hf : StronglyMeasurable (fun x => inner ℝ (G x) (H x) - 1) :=
    (hG.inner hH).sub stronglyMeasurable_const
  refine ⟨hf, (eLpNorm_mono_real hf.aestronglyMeasurable (g := (1/2 : ℝ) •
    ((fun x => v x^2)+u)) (fun x => ?_)).trans ?_⟩
  · simpa [v,Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using
      projection_value (G x) (H x) (hHu x) (hGu x) (u x) (hu₀ x) (hdef x)
  · simpa [div_eq_mul_inv,mul_comm] using hscale.2

end SigmaModel.SpinPredictionBounds

