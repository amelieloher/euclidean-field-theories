module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The resolvent equation from the weak derivative of the semigroup at the time zero

Let `S(t)` be a strongly continuous semigroup of symmetric contractions, and let `(S(s) w - w)/s → w - g` weakly as `s → 0+`. Then `w = ∫₀^∞ e^{-t} S(t) g dt`: the function `e^{-t} ⟨ζ, S(t) w⟩` has the right
derivative `-e^{-t} ⟨ζ, S(t) g⟩`. This gives the equation e.upper.resolvent of paper `paper/phi44eps.tex`, line 8121.
-/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace Phi44Eps.Proofs.PositiveHS

public theorem eq_resolvent_of_weak_derivative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℝ → H → H}
    (hadd : ∀ (f : H) (s t : ℝ), 0 ≤ s → 0 ≤ t → S (s + t) f = S s (S t f)) (hsymm : ∀ (f h : H) (t : ℝ), 0 ≤ t → ⟪h, S t f⟫_ℝ = ⟪S t h, f⟫_ℝ)
    (hnorm : ∀ (f : H) (t : ℝ), 0 ≤ t → ‖S t f‖ ≤ ‖f‖) (hcont : ∀ f : H, ContinuousOn (fun t => S t f) (Ici 0)) (h0 : ∀ f, S 0 f = f) {w g : H}
    (hw : ∀ ζ : H, Tendsto (fun s : ℝ => s⁻¹ * ⟪ζ, S s w - w⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪ζ, w - g⟫_ℝ)) :
    w = ∫ t in Ioi (0 : ℝ), (1 * Real.exp (-1 * t)) • S t g := by
  refine ext_inner_left ℝ fun ζ => ?_
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-1 * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 one_pos
  have hec : Continuous fun t : ℝ => Real.exp (-1 * t) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => (1 * Real.exp (-1 * t)) • S t g) (Ioi 0) := by
    refine (hexp.mul_const ‖g‖).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    · exact (((continuous_const.mul hec).continuousOn.smul (hcont g)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · rw [one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hnorm g t (le_of_lt ht)) (Real.exp_pos _).le
  let F : ℝ → ℝ := fun t => ⟪ζ, S t w⟫_ℝ
  let E : ℝ → ℝ := fun t => Real.exp (-1 * t) * ⟪ζ, S t g⟫_ℝ
  have hE : IntegrableOn E (Ioi 0) := by
    refine (hi.const_inner ζ).congr (ae_of_all _ fun t => ?_)
    simp only [E, one_mul, real_inner_smul_right]
  have hEc : ContinuousOn E (Ici 0) := hec.continuousOn.mul (continuousOn_const.inner (𝕜 := ℝ) (hcont g))
  have hFc : ContinuousOn F (Ici 0) := continuousOn_const.inner (𝕜 := ℝ) (hcont w)
  -- the right derivative of `F`
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt F (F t - ⟪ζ, S t g⟫_ℝ) (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    have h1 := hw (S t ζ)
    rw [inner_sub_right, ← hsymm w ζ t ht, ← hsymm g ζ t ht] at h1
    have h2 : Tendsto (fun y : ℝ => y - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy => sub_pos.2 hy⟩
      have h3 : Tendsto (fun y : ℝ => y - t) (𝓝 t) (𝓝 (t - t)) := (continuous_id.sub continuous_const).tendsto t
      rw [sub_self] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine (h1.comp h2).congr' (eventually_mem_nhdsWithin.mono fun y hy => ?_)
    have hy0 : 0 ≤ y - t := (sub_pos.2 hy).le
    have h4 : S y w = S t (S (y - t) w) := by rw [← hadd w t (y - t) ht hy0, add_sub_cancel]
    simp only [Function.comp_apply, slope_def_module, smul_eq_mul, F]
    rw [inner_sub_right, ← hsymm (S (y - t) w) ζ t ht, ← hsymm w ζ t ht, ← h4]
  have hd2 (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun t => -(Real.exp (-1 * t) * F t)) (E t) (Ioi t) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-1 * t)) (Real.exp (-1 * t) * (-1 * 1)) t := ((hasDerivAt_id t).const_mul (-1)).exp
    refine (h1.hasDerivWithinAt.mul (hd t ht)).neg.congr_deriv ?_
    simp only [E]
    ring
  have hint (T : ℝ) (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, E t = F 0 - Real.exp (-1 * T) * F T := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := 0) (b := T) (f := fun t => -(Real.exp (-1 * t) * F t)) (f' := E)
      ((hec.continuousOn.mul hFc).neg.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))
      (fun t ht => hd2 t (by rw [min_eq_left hT] at ht; exact ht.1.le))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hE.mono_set Ioc_subset_Ioi_self))
    rw [h1, mul_zero, Real.exp_zero, one_mul]
    ring
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 hE tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => F 0 - Real.exp (-1 * T) * F T) atTop (𝓝 (F 0 - 0)) := by
    refine tendsto_const_nhds.sub (squeeze_zero_norm' (a := fun T => Real.exp (-1 * T) * (‖ζ‖ * ‖w‖)) ((eventually_ge_atTop 0).mono fun T hT => ?_) ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hnorm w T hT) (norm_nonneg _))) (Real.exp_pos _).le
    · have h1 : Tendsto (fun T : ℝ => -1 * T) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (‖ζ‖ * ‖w‖)
  have h1 := tendsto_nhds_unique (hlim1.congr' ((eventually_ge_atTop 0).mono fun T hT => hint T hT)) hlim2
  have h2 : F 0 = ⟪ζ, w⟫_ℝ := by simp only [F, h0]
  rw [← h2, ← sub_zero (F 0), ← h1, ← integral_inner hi ζ]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [E, one_mul, real_inner_smul_right]

end Phi44Eps.Proofs.PositiveHS
