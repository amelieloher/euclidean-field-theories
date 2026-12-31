module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianAverage
public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Calculus
import Phi44Eps.Proofs.Foundations.Reversible.Flow.DriftQuotient
import Phi44Eps.Proofs.Foundations.Reversible.Flow.CompactGreen
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact-test evolution for bounded drift

The generator identity is integrated along the semigroup. Compact tests use the unnormalized Gibbs density,
which permits localization of the potential even when the modified density has infinite total mass.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

open Energy

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, hess Ψ x u⟫_ℝ)

/-- The compact-test pairing is continuous in time. -/
theorem semigroupBrownian_paired_continuous {ν : Measure (EuclideanSpace ℝ ι)}
    {f a : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (ha : Integrable a ν) :
    Continuous (fun t : ℝ => ∫ x, a x * gradientBrownianAverage Ψ hΨ K hess t.toNNReal f
      (gradientBrownian_integrable_bounded hf.measurable ⟨C, hC⟩) x ∂ν) := by
  refine continuous_iff_continuousAt.2 fun t =>
    tendsto_integral_filter_of_dominated_convergence (fun x => ‖a x‖ * C) ?_ ?_
      (ha.norm.mul_const _) (ae_of_all _ fun x => ?_)
  · exact Eventually.of_forall fun s => ha.aestronglyMeasurable.mul
      (gradientBrownianAverage_measurable Ψ hΨ K hess hf.measurable s.toNNReal
        (gradientBrownian_integrable_bounded hf.measurable ⟨C, hC⟩)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (gradientBrownianAverage_norm_le Ψ hΨ K hess hf.measurable hC s.toNNReal x) (norm_nonneg _)
  · exact Tendsto.const_mul _ (((gradientBrownianAverage_continuous_time Ψ hΨ K hess hf hC x).comp
      continuous_real_toNNReal).tendsto t)

theorem semigroupBrownian_bounded_compact_evolution {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    {B : ℝ} (hB : ∀ x, ‖∇ Ψ x‖ ≤ B) (t : ℝ≥0) :
    (∫ x, Real.exp (-Ψ x) * g x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x) -
      (∫ x, Real.exp (-Ψ x) * g x * f x) =
        ∫ s in 0..(t : ℝ), ∫ x, Real.exp (-Ψ x) * generator Ψ g x *
          gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable x := by
  let a (x : EuclideanSpace ℝ ι) := Real.exp (-Ψ x) * g x
  let b (x : EuclideanSpace ℝ ι) := Real.exp (-Ψ x) * generator Ψ g x
  let P (s : ℝ) := gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable
  let F (s : ℝ) := ∫ x, a x * P s x
  let F' (s : ℝ) := ∫ x, b x * P s x
  obtain ⟨C, hC⟩ := hf.bounded
  have ha : ContDiff ℝ 1 a := (hΨ.of_le (by norm_num)).neg.exp.mul (hg.of_le (by norm_num))
  have hac : HasCompactSupport a := hgc.mul_left
  have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hac
  have hb : Continuous b := (Real.continuous_exp.comp hΨ.continuous.neg).mul
    (continuous_generator (hΨ.of_le (by norm_num)) hg)
  have hbi : Integrable b := hb.integrable_of_hasCompactSupport (compact_generator Ψ hgc).mul_left
  have hFc : Continuous F :=
    semigroupBrownian_paired_continuous Ψ hΨ K hess hf.contDiff.continuous hC hai
  have hF'c : Continuous F' :=
    semigroupBrownian_paired_continuous Ψ hΨ K hess hf.contDiff.continuous hC hbi
  have hder (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt F (F' s) (Ioi s) s := by
    have hu := gradientBrownianAverage_c1b Ψ hΨ K hess hf s.toNNReal
    have hd := semigroupBrownian_weak_initial_derivative Ψ hΨ K hess hu ha hac hB
    -- Translate the short-time identity at zero to time `s`.
    have he : (-(∫ x, ⟪∇ a x, ∇ (P s) x⟫_ℝ) +
        ∫ x, a x * -⟪∇ (P s) x, ∇ Ψ x⟫_ℝ) = F' s :=
      (semigroupCompactGreen_weighted_initial (hΨ.of_le (by norm_num)) hu.contDiff hg hgc).trans
        (integral_congr_ae (ae_of_all _ fun x => mul_right_comm _ _ _))
    rw [he] at hd
    have hd' : HasDerivWithinAt (fun r : ℝ => ∫ x, a x *
        gradientBrownianAverage Ψ hΨ K hess (r - s).toNNReal (P s) hu.gradientBrownian_integrable x) (F' s) (Ioi s) s := by
      have hh := ((hasDerivAt_id s).sub_const s).hasDerivWithinAt (s := Ioi s)
      have hm : MapsTo (fun r : ℝ => r - s) (Ioi s) (Ioi 0) :=
        fun r hr => sub_pos.mpr hr
      have hd₀ : HasDerivWithinAt (fun r : ℝ => ∫ x, a x *
          gradientBrownianAverage Ψ hΨ K hess r.toNNReal (P s) hu.gradientBrownian_integrable x) (F' s) (Ioi 0) (s - s) := by
        simpa only [sub_self] using hd
      simpa only [id_eq, Function.comp_def, mul_one] using hd₀.comp s (h := fun r : ℝ => r - s) hh hm
    have hEq (r : ℝ) (hr : s ≤ r) :
        gradientBrownianAverage Ψ hΨ K hess (r - s).toNNReal (P s) hu.gradientBrownian_integrable = P r := by
      have h := gradientBrownianAverage_add Ψ hΨ K hess hf.contDiff.continuous.measurable hC
        (r - s).toNNReal s.toNNReal
      exact h.symm.trans (congrArg (fun t : ℝ≥0 =>
        gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable) (by
          rw [← Real.toNNReal_add (sub_nonneg.mpr hr) hs, sub_add_cancel]))
    refine hd'.congr (fun r hr => ?_) ?_
    · simp only [F, hEq r (le_of_lt (show s < r from hr))]
    · simp only [F, hEq s le_rfl]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2 hFc.continuousOn
    (fun s hs => hder s hs.1.le) (hF'c.intervalIntegrable 0 (t : ℝ))
  have hF₀ : F 0 = ∫ x, a x * f x := by
    simp only [F, P, Real.toNNReal_zero,
      gradientBrownianAverage_zero Ψ hΨ K hess hf.contDiff.continuous.measurable hf.gradientBrownian_integrable]
  rw [hF₀] at hFTC
  have he : F (t : ℝ) = ∫ x, a x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x := by
    change (∫ x, a x * gradientBrownianAverage Ψ hΨ K hess (t : ℝ).toNNReal f hf.gradientBrownian_integrable x) = _
    exact congrArg (fun s : ℝ≥0 => ∫ x, a x *
      gradientBrownianAverage Ψ hΨ K hess s f hf.gradientBrownian_integrable x) Real.toNNReal_coe
  change (∫ x, a x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x) -
    (∫ x, a x * f x) = ∫ s in 0..(t : ℝ), F' s
  rw [← he]
  exact hFTC.symm

end Phi44Eps.Proofs.Reversible.Flow
