module

public import Phi44.Statements.S1314.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Laplace transform of the derivative of a spin correlation

Integration by parts in (e.AR) for Theorem E, paper lines 5036–5039.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs.MobLim

private theorem weighted_limit {s M : ℝ} (hs : 0 < s) {C : ℝ → ℝ}
    (hC : ∀ t ≥ 0, ‖C t - C 0‖ ≤ M * t) :
    Tendsto (fun t => Real.exp (-s * t) * C t) atTop (𝓝 0) := by
  have he : Tendsto (fun t => Real.exp (-s * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hs)).mpr tendsto_id)
  have ht : Tendsto (fun t => t * Real.exp (-s * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have hb : Tendsto (fun t => ‖C 0‖ * Real.exp (-s * t) + M * (t * Real.exp (-s * t))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (he.const_mul ‖C 0‖).add (ht.const_mul M)
  apply squeeze_zero_norm' _ hb
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  have h := (norm_le_norm_sub_add (C t) (C 0)).trans
    (add_le_add_left (hC t ht0) _)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-s * t) * (M * t + ‖C 0‖) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

/-- Laplace integration by parts for a correlation on the closed half-line
whose derivative is bounded there. -/
public theorem laplace_neg_derivative {s M : ℝ} (hs : 0 < s)
    {C K : ℝ → ℝ} (hC : ∀ t ≥ 0, HasDerivWithinAt C (-K t) (Ici 0) t)
    (hK : ∀ t ≥ 0, ‖K t‖ ≤ M)
    (hi : IntegrableOn (fun t => Real.exp (-s * t) * C t) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-s * t) * K t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * K t) =
        C 0 - s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * C t := by
  let W (t : ℝ) := Real.exp (-s * t)
  have hKd : ∀ t > 0, K t = -deriv C t := by
    intro t ht
    rw [((hC t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, neg_neg]
  have hwK : IntegrableOn (fun t => W t * K t) (Ioi 0) := by
    have hh : IntegrableOn (fun t => M * W t) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul M
    have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
    have he : (fun t => W t * K t) =ᵐ[volume.restrict (Ioi 0)]
        fun t => W t * -deriv C t := by
      filter_upwards [hmem] with t ht
      rw [hKd t ht]
    have hm : Continuous W := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hd : Measurable (deriv C) := measurable_deriv C
    apply hh.mono' ((hm.aestronglyMeasurable.mul hd.neg.aestronglyMeasurable).congr he.symm)
    filter_upwards [hmem] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hK t (show 0 < t from ht).le) (Real.exp_pos _).le
  refine ⟨hwK, ?_⟩
  let f (t : ℝ) := W t * C t
  let f' (t : ℝ) := -(W t * K t) - s * (W t * C t)
  have hf' : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t := by
    intro t ht
    have htW : HasDerivAt W (W t * -s) t :=
      (((hasDerivAt_id t).const_mul (-s)).exp).congr_deriv (by simp [W])
    convert htW.hasDerivWithinAt.mul (hC t ht) using 1
    dsimp only [f']
    ring
  have hc : ∀ t ≥ 0, ‖C t - C 0‖ ≤ M * t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hC r hr.1).mono (fun _ hx => hx.1))
      (fun r hr => by rw [norm_neg]; exact hK r hr.1) t ht'
    simpa only [sub_zero] using hh
  have hlimf : Tendsto f atTop (𝓝 0) := weighted_limit hs hc
  have hfi : IntegrableOn f' (Ioi 0) := hwK.neg.sub (hi.const_mul s)
  have hlimInt := intervalIntegral_tendsto_integral_Ioi 0 hfi (tendsto_id (α := ℝ))
  have hlimR := hlimf.sub (tendsto_const_nhds (x := C 0))
  have he : (fun t => ∫ r in (0 : ℝ)..t, f' r) =ᶠ[atTop] fun t => f t - C 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (fun r hr => ((hf' r hr.1).mono (fun _ hx => hx.1)).continuousWithinAt)
      (fun r hr => (hf' r hr.1.le).mono (fun _ hx => hr.1.le.trans hx.le))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht |>.mpr
        (hfi.mono_set (fun _ hx => hx.1)))
    simpa [f, W] using hh
  have hId := tendsto_nhds_unique hlimInt (hlimR.congr' he.symm)
  change (∫ t in Ioi (0 : ℝ), ((-(fun r => W r * K r)) -
    (fun r => s * (Real.exp (-s * r) * C r))) t) = 0 - C 0 at hId
  change (∫ t in Ioi (0 : ℝ), W t * K t) = C 0 - s * ∫ t in Ioi (0 : ℝ), W t * C t
  rw [integral_sub' hwK.neg (hi.const_mul s), integral_neg', integral_const_mul] at hId
  linarith only [hId]

end Phi44.Proofs.MobLim
