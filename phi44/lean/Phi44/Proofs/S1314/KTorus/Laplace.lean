module

public import Phi44.Statements.S1314.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Laplace integrability in Lemma 13.3 from the nonnegative kernel and its total mass bound. -/

public section

open MeasureTheory

namespace Phi44.Proofs

theorem torusLaplaceIntegrand_integrable {L : ℕ} [NeZero L]
    {Ω : Type} [MeasurableSpace Ω] (φ : ℝ → Ω → TorusField L) (P : Measure Ω)
    {R : ℝ} (hR : 0 < R) (j : TorusSite L)
    (hpos : ∀ t, 0 < t → ∀ x, 0 ≤ torusDynKernel φ P t x)
    (hmass : ∀ t, 0 < t → ∑ x, torusDynKernel φ P t x ≤ 1) :
    IntegrableOn (torusLaplaceIntegrand φ P R j) (Set.Ioi 0) := by
  have hK (x : TorusSite L) :
      AEMeasurable (fun t => torusDynKernel φ P t x) (volume.restrict (Set.Ioi 0)) := by
    refine (measurable_deriv (fun t => torusDynCorrelation φ P t x)).neg.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [torusDynKernel, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    rfl
  have he : IntegrableOn (fun t : ℝ => Real.exp (-t / R ^ 2)) (Set.Ioi 0) := by
    have hc : -(R ^ 2)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr (pow_pos hR 2))
    simpa only [div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using integrableOn_exp_mul_Ioi hc 0
  have hM : AEMeasurable (torusLaplaceIntegrand φ P R j) (volume.restrict (Set.Ioi 0)) := by
    unfold torusLaplaceIntegrand
    refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_)).measurable.aemeasurable.mul ?_
    · exact continuous_neg.div_const _
    · convert
        (Finset.aemeasurable_sum (μ := volume.restrict (Set.Ioi 0))
          (f := fun x : TorusSite L => fun t =>
            Complex.exp (-(Complex.I * (wavePhase j x : ℂ))) * (torusDynKernel φ P t x : ℂ))
          Finset.univ fun x _ =>
            aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable (hK x))) using 1
      funext t
      rw [Finset.sum_apply]
  refine he.mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [torusLaplaceIntegrand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  calc
    ‖∑ x : TorusSite L, Complex.exp (-(Complex.I * (wavePhase j x : ℂ))) *
        (torusDynKernel φ P t x : ℂ)‖ ≤
        ∑ x : TorusSite L, ‖Complex.exp (-(Complex.I * (wavePhase j x : ℂ))) *
          (torusDynKernel φ P t x : ℂ)‖ := norm_sum_le _ _
    _ = ∑ x, torusDynKernel φ P t x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hpos t ht x)]
      simp
    _ ≤ 1 := hmass t ht

end Phi44.Proofs
