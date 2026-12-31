module

public import Phi44Eps.Proofs.S1112.Bounds.VertexWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Integrating the close-points estimate in a second independent point

Paper lines 4372–4377, 4471. The weaker singular weight of `P₁` at a point
of evaluation extends to the origin by Fatou's lemma. It can therefore be
integrated against the second independent leg.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Bounds

@[expose] public noncomputable def inversePower (β : ℝ) (x : Space) : ℝ≥0∞ := ‖x‖ₑ ^ (-β)

public theorem inversePower_measurable (β : ℝ) : Measurable (inversePower β) := by unfold inversePower; fun_prop

public theorem inversePower_two (x : Space) : inversePower 2 x = inverseSquare x := by
  rw [inversePower, inverseSquare, ENNReal.rpow_neg, ENNReal.rpow_two]

public theorem inversePower_le {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 2) (x : Space) : inversePower β x ≤ 1 + inverseSquare x := by
  rcases le_total ‖x‖ₑ 1 with h | h
  · rw [← inversePower_two]
    exact (ENNReal.rpow_le_rpow_of_exponent_ge h (by linarith : -(2 : ℝ) ≤ -β)).trans le_add_self
  · refine le_self_add.trans' ?_
    rw [inversePower, ← show ‖x‖ₑ ^ (0 : ℝ) = 1 from ENNReal.rpow_zero]
    exact ENNReal.rpow_le_rpow_of_exponent_le h (neg_nonpos.mpr hβ)

public theorem ae_ne_zero_of_inversePower {β : ℝ} (hβ : 0 < β) (μ : Measure Space)
    (h : ∫⁻ x, inversePower β x ∂μ ≠ ∞) : ∀ᵐ x ∂μ, x ≠ 0 := by
  filter_upwards [ae_lt_top (inversePower_measurable β) h] with x hx
  intro hzero
  subst x
  rw [inversePower, enorm_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hβ)] at hx
  exact lt_irrefl ∞ hx

/-- Extend the second estimate of (e.ampl.conv) to the origin. -/
public theorem inversePower_at_origin {β : ℝ} (μ : Measure Space) {M : ℝ≥0∞}
    (h : ∀ y : Space, y ≠ 0 → ∫⁻ x, inversePower β (x - y) ∂μ ≤ M) :
    ∫⁻ x, inversePower β x ∂μ ≤ M := by
  let l : Filter Space := 𝓝[≠] (0 : Space)
  have hlim (x : Space) : liminf (fun y => inversePower β (x - y)) l = inversePower β x := by
    have hc : Continuous (fun y : Space => inversePower β (x - y)) := by
      unfold inversePower
      exact ENNReal.continuous_rpow_const.comp (continuous_enorm.comp (by fun_prop))
    have ht := (hc.continuousAt (x := (0 : Space))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set Space)ᶜ))
    have ht' : Tendsto (fun y => inversePower β (x - y)) l (𝓝 (inversePower β x)) := by simpa only [sub_zero] using ht
    exact ht'.liminf_eq
  have hn := lintegral_liminf_le (μ := μ) (u := l) (f := fun y x => inversePower β (x - y))
    (fun y => (inversePower_measurable β).comp (by fun_prop))
  simp_rw [hlim] at hn
  refine hn.trans (liminf_le_of_frequently_le' ?_)
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y (by simpa using hy)

public theorem inversePower_bound_of_square {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 2) (μ : Measure Space) :
    ∫⁻ x, inversePower β x ∂μ ≤ ∫⁻ x, (spatialMoment x + inverseSquare x) ∂μ := by
  refine lintegral_mono fun x => (inversePower_le hβ hβ' x).trans (add_le_add ?_ le_rfl)
  rw [← ENNReal.ofReal_one, spatialMoment]
  exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg ‖x‖])

public theorem pair_inverse_bound (P X : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure X]
    {β : ℝ} {A : ℝ≥0∞} (hX : ∀ᵐ x ∂X, x ≠ 0)
    (hP : ∀ y : Space, y ≠ 0 → ∫⁻ x, inverseSquare (x - y) ∂P ≤ A * (1 + inversePower β y)) :
    ∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod X ≤ A * (X univ + ∫⁻ y, inversePower β y ∂X) := by
  have hp : Measurable (fun p : Space × Space => inverseSquare (p.1 - p.2)) := inverseSquare_measurable.comp (by fun_prop)
  rw [lintegral_prod_symm _ hp.aemeasurable]
  refine (lintegral_mono_ae (hX.mono fun y hy => hP y hy)).trans_eq ?_
  have hm : Measurable (fun y : Space => 1 + inversePower β y) := measurable_const.add (inversePower_measurable β)
  rw [lintegral_const_mul A hm, lintegral_add_left measurable_const, lintegral_one]

public theorem pair_inverse_swap (P X : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure X] :
    ∫⁻ p, inverseSquare (p.1 - p.2) ∂X.prod P = ∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod X := by
  rw [← lintegral_prod_swap (μ := P) (ν := X)]
  refine lintegral_congr fun p => ?_
  change (‖p.1 - p.2‖ₑ ^ 2)⁻¹ = (‖p.2 - p.1‖ₑ ^ 2)⁻¹
  rw [enorm_sub_rev p.1 p.2]

public theorem close_bound_power {β C : ℝ} (hC : 0 ≤ C) (y : Space) (hy : y ≠ 0) :
    ENNReal.ofReal (C * (1 + ‖y‖ ^ (-β))) = ENNReal.ofReal C * (1 + inversePower β y) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one,
    inversePower, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy)]

end Phi44Eps.Proofs.Bounds
