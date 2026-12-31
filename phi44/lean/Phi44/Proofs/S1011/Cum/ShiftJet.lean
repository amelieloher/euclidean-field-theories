module

public import Phi44.Proofs.S1011.Cum.IntegralJet
public import Phi44.Defs.S7.ReferenceLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith

/-!
# Derivatives of translated Gaussian averages

Differentiating the translated energy in Lemma 11.7, paper line 3728.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff

namespace Phi44.Proofs.Cum

theorem integrable_exp_norm_gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (a : ℝ) :
    Integrable (fun x => Real.exp (a * ‖x‖)) μ := by
  obtain ⟨c, hc, h⟩ := IsGaussian.exists_integrable_exp_sq μ
  refine (h.const_mul (Real.exp (a ^ 2 / (4 * c)))).mono' (by fun_prop)
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh : (a * ‖x‖ - c * ‖x‖ ^ 2) * (4 * c) ≤ a ^ 2 := by
    nlinarith only [sq_nonneg (2 * c * ‖x‖ - a)]
  linarith only [(le_div_iff₀ (show 0 < 4 * c by positivity)).mpr hh]

theorem integrable_exp_norm_refLaw (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t a : ℝ) :
    Integrable (fun x => Real.exp (a * ‖x‖)) (refLaw b m N ν t) := by
  let L : EuclideanSpace ℝ (TorusSite N) ≃L[ℝ] TorusField N :=
    PiLp.continuousLinearEquiv 2 ℝ _
  let γ := multivariateGaussian 0 (refCov b m N ν t)
  change Integrable (fun x => Real.exp (a * ‖x‖)) (γ.map L)
  let _ : IsGaussian (γ.map L) := isGaussian_map_equiv L
  exact integrable_exp_norm_gaussian _ _

/-- All derivatives through the stated order commute with a translated
expectation when the derivatives have at most exponential growth. -/
theorem iteratedFDeriv_integral_translate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    (H : E → ℝ) (L : F →L[ℝ] E) (n : ℕ) (hH : ContDiff ℝ n H)
    (hg : ∀ j ≤ n, ∃ C a : ℝ, ∀ x, ‖iteratedFDeriv ℝ j H x‖ ≤ C * Real.exp (a * ‖x‖))
    (y : F) :
    iteratedFDeriv ℝ n (fun z => ∫ x, H (x + L z) ∂μ) y =
      ∫ x, (iteratedFDeriv ℝ n H (x + L y)).compContinuousLinearMap (fun _ => L) ∂μ := by
  have hj (j : ℕ) (hj : j ≤ n) (x : E) (z : F) :
      iteratedFDeriv ℝ j (fun w => H (x + L w)) z =
        (iteratedFDeriv ℝ j H (x + L z)).compContinuousLinearMap fun _ => L := by
    have hh : ContDiff ℝ n (H ∘ (x + ·)) := hH.comp (contDiff_const.add (contDiff_id : ContDiff ℝ n (id : E → E)))
    rw [show (fun w => H (x + L w)) = (H ∘ (x + ·)) ∘ L by rfl,
      L.iteratedFDeriv_comp_right hh _ (by exact_mod_cast hj)]
    simp only [Function.comp_def, iteratedFDeriv_comp_add_left]
  rw [iteratedFDeriv_integral_eq μ (fun z x => H (x + L z)) n]
  · simp_rw [hj n le_rfl]
  · intro x
    exact hH.comp (contDiff_const.add L.contDiff)
  · intro j hjn z
    simp_rw [hj j hjn]
    exact ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin j => L)).continuous.comp
      ((hH.continuous_iteratedFDeriv (by exact_mod_cast hjn)).comp
        (continuous_id.add continuous_const))).aestronglyMeasurable
  · intro j hjn z
    obtain ⟨C, a, ha⟩ := hg j hjn
    let B := |C| * ‖L‖ ^ j * Real.exp (|a| * (‖L‖ * (‖z‖ + 1)))
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, (fun x => B * Real.exp (|a| * ‖x‖)),
      (hexp |a|).const_mul B, .of_forall fun x w hw => ?_⟩
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have hh := Metric.mem_ball.mp hw
      rw [dist_eq_norm] at hh
      calc
        ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ _ := by linarith only [hh]
    have hshift : ‖x + L w‖ ≤ ‖x‖ + ‖L‖ * (‖z‖ + 1) :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw' (norm_nonneg _))))
    rw [hj j hjn]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j H (x + L w)‖ * ‖L‖ ^ j := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ j H (x + L w)).norm_compContinuousLinearMap_le (fun _ => L)
      _ ≤ (|C| * Real.exp (a * ‖x + L w‖)) * ‖L‖ ^ j :=
        mul_le_mul_of_nonneg_right ((ha _).trans (mul_le_mul_of_nonneg_right
          (le_abs_self C) (Real.exp_nonneg _))) (by positivity)
      _ ≤ (|C| * Real.exp (|a| * (‖x‖ + ‖L‖ * (‖z‖ + 1)))) * ‖L‖ ^ j := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hshift (abs_nonneg _)))
      _ = _ := by rw [mul_add, Real.exp_add]; dsimp only [B]; ring

end Phi44.Proofs.Cum
