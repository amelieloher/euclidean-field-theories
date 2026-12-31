module

public import SigmaModel.Proofs.Grad.PrefixPath.Path
public import SigmaModel.Statements.Grad.InitialGradientTools
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The change of a test function along a Lipschitz path of fields (P2:L3633–3636)

`sq_norm_sub_path_le` for paths which are only Lipschitz in the parameter. The move rules of
`RuleProperties` give Lipschitz paths (`pathSpeed`), not smooth ones. Used for
`DelInitialRecovery` (l.del.initial).
-/

public section

namespace SigmaModel.DelInitialRecovery

open Compact Grad MeasureTheory Set
open scoped ENNReal ContDiff

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The mean value inequality for a Lipschitz function into `ℂ`, with a continuous bound for
the derivative at the points of differentiability. -/
theorem norm_sub_le_integral_of_lipschitz {F : ℝ → ℂ} {K : NNReal}
    (hF : LipschitzOnWith K F (Icc 0 1)) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hg0 : ∀ s, 0 ≤ g s)
    (hd : ∀ᵐ s, s ∈ Ioo (0 : ℝ) 1 → ∀ w : ℂ, HasDerivAt (fun r => (w * F r).re)
      (deriv (fun r => (w * F r).re) s) s → deriv (fun r => (w * F r).re) s ≤ ‖w‖ * g s) :
    ‖F 1 - F 0‖ ≤ ∫ s in (0 : ℝ)..1, g s := by
  have hg' : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  rcases eq_or_ne (F 1 - F 0) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact intervalIntegral.integral_nonneg zero_le_one fun s _ => hg0 s
  set w : ℂ := (‖F 1 - F 0‖ : ℂ) / (F 1 - F 0) with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 h0)]
  set G : ℝ → ℝ := fun r => (w * F r).re with hG
  have hGL : LipschitzOnWith (‖Complex.reCLM‖₊ * (‖w‖₊ * K)) G (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine Complex.reCLM.lipschitzWith.comp_lipschitzOnWith ?_
    exact (lipschitzWith_smul w).comp_lipschitzOnWith hF
  have hAC := hGL.absolutelyContinuousOnInterval
  have hsub : G 1 - G 0 = ‖F 1 - F 0‖ := by
    change (w * F 1).re - (w * F 0).re = _
    rw [← Complex.sub_re, ← mul_sub, hw, div_mul_cancel₀ _ h0, Complex.ofReal_re]
  rw [← hsub, ← hAC.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one hAC.intervalIntegrable_deriv
    hg'.intervalIntegrable ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  have hdiff := hGL.ae_differentiableWithinAt_of_mem_real
  filter_upwards [hd, hdiff] with s hs hs' hmem
  have hnhds : uIcc (0 : ℝ) 1 ∈ nhds s := by
    rw [uIcc_of_le zero_le_one]
    exact Icc_mem_nhds hmem.1 hmem.2
  have h1 : DifferentiableAt ℝ G s :=
    (hs' (mem_of_mem_nhds hnhds)).differentiableAt hnhds
  simpa only [hw1, one_mul] using hs hmem w h1.hasDerivAt

/-- The change of `f` along a Lipschitz path of fields which moves only the spins in `S`,
each with speed at most `C`. -/
theorem sq_norm_sub_lipschitzPath_le (f : Config X n → ℂ)
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ))
    (γ : ℝ → Config X n)
    (S : Finset X) (hS : ∀ x ∉ S, ∀ s ∈ Icc (0 : ℝ) 1, γ s x = γ 0 x)
    (C : ℝ) (hC : 0 ≤ C)
    (hspeed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖(γ s x : Amb n) - (γ s' x : Amb n)‖ ≤ C * |s - s'|) (a : ℝ) :
    ENNReal.ofReal (‖f (γ 0) - f (γ 1)‖ ^ 2) ≤
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) *
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (a * s ^ 2)) *
          ENNReal.ofReal (S.card * C ^ 2 * ∑ x ∈ S, complexSiteSq f (γ s) x) := by
  set u : ℝ → X → Amb n := fun s => Bg.ambientConfig (γ s) with hu
  have hO : IsOpen (ambientChart (Set.univ : Set (Config X n))) := gradAmbient_open
  have huO : ∀ s, u s ∈ ambientChart (Set.univ : Set (Config X n)) := fun s =>
    gradAmbient_mem (γ s)
  have hfd : ∀ s, DifferentiableAt ℝ (normalizedExtension f) (u s) := fun s =>
    (hf.contDiffAt (hO.mem_nhds (huO s))).differentiableAt (by simp)
  have hux (x : X) : LipschitzOnWith ⟨C, hC⟩ (fun r => (γ r x : Amb n)) (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => by
      rw [dist_eq_norm, Real.dist_eq]
      exact hspeed r hr r' hr' x
  have huL : LipschitzOnWith ⟨C, hC⟩ u (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun r hr r' hr' =>
      (dist_pi_le_iff (mul_nonneg hC dist_nonneg)).2 fun x => (hux x).dist_le_mul r hr r' hr'
  set F : ℝ → ℂ := fun s => normalizedExtension f (u s) with hF
  have hFf (s : ℝ) : F s = f (γ s) := CompactLocalCentres.normalizedExtension_coe f (γ s)
  obtain ⟨K, hFL⟩ : ∃ K, LipschitzOnWith K F (Icc 0 1) := by
    have hloc : LocallyLipschitzOn (u '' Icc (0 : ℝ) 1) (normalizedExtension f) := by
      rintro _ ⟨s, -, rfl⟩
      obtain ⟨K, t, ht, hK⟩ := ((hf.contDiffAt (hO.mem_nhds (huO s))).of_le
        (by exact_mod_cast le_top)).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact
      (isCompact_Icc.image_of_continuousOn huL.continuousOn)
    exact ⟨_, hK.comp huL (mapsTo_image _ _)⟩
  have hγc : ContinuousOn γ (Icc 0 1) :=
    continuousOn_pi.2 fun x => Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (hux x).continuousOn
  set Φ : ℝ → ℝ := fun s => S.card * C ^ 2 * ∑ x ∈ S, complexSiteSq f (γ s) x with hΦ
  have hΦ0 (s : ℝ) : 0 ≤ Φ s := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => GradPrefixPathCost.complexSiteSq_nonneg f _ x)
  have hΦc : ContinuousOn Φ (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun x _ =>
      (gradSiteSq_continuous f hf x).comp_continuousOn hγc)
  set g : ℝ → ℝ := fun s => Real.sqrt (Φ s) with hg
  have hgc : ContinuousOn g (Icc 0 1) := hΦc.sqrt
  have hmain : ‖F 1 - F 0‖ ≤ ∫ s in (0 : ℝ)..1, g s := by
    refine norm_sub_le_integral_of_lipschitz hFL hgc (fun _ => Real.sqrt_nonneg _) ?_
    filter_upwards [huL.ae_differentiableWithinAt_of_mem_real] with s hs hmem w hG
    have hnhds : Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hmem.1 hmem.2
    have hsI := Ioo_subset_Icc_self hmem
    have hud : DifferentiableAt ℝ u s := (hs hsI).differentiableAt hnhds
    have hx (x : X) : HasDerivAt (fun r => (γ r x : Amb n)) (deriv u s x) s :=
      hasDerivAt_pi.mp hud.hasDerivAt x
    set F' : ℂ := fderiv ℝ (normalizedExtension f) (u s) (deriv u s) with hF'
    have hder : HasDerivAt F F' s := (hfd s).hasFDerivAt.comp_hasDerivAt s hud.hasDerivAt
    have hbound : ‖F'‖ ^ 2 ≤ Φ s := by
      refine GradPrefixPathCost.sq_norm_fderiv_le f (γ s) (hfd s) (deriv u s) S C
        (fun x => ?_) (fun x hxS => ?_) (fun x _ => ?_)
      · have h1 := (hx x).norm_sq
        have h2 : (fun r => ‖(γ r x : Amb n)‖ ^ 2) = fun _ => 1 := by
          funext r
          rw [norm_eq_of_mem_sphere, one_pow]
        rw [h2] at h1
        have h3 := h1.unique (hasDerivAt_const s (1 : ℝ))
        linarith
      · have h1 : (fun r => (γ r x : Amb n)) =ᶠ[nhds s] fun _ => (γ 0 x : Amb n) := by
          filter_upwards [hnhds] with r hr
          rw [hS x hxS r hr]
        exact (hx x).unique ((hasDerivAt_const s _).congr_of_eventuallyEq h1)
      · exact (hx x).le_of_lipschitzOn hnhds (hux x)
    have hwF : HasDerivAt (fun r => (w * F r).re) ((w * F').re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hder.const_mul w)
    rw [hG.unique hwF]
    calc (w * F').re ≤ ‖w * F'‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖F'‖ := norm_mul _ _
      _ ≤ ‖w‖ * g s := mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le hbound) (norm_nonneg _)
  have hA : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  have hQi : ContinuousOn (fun s => Real.exp (a * s ^ 2) * Φ s) (Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) hΦc
  have hsq : ‖f (γ 0) - f (γ 1)‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) *
        ∫ s in (0 : ℝ)..1, Real.exp (a * s ^ 2) * Φ s := by
    have h1 : ‖f (γ 0) - f (γ 1)‖ ≤ ∫ s in (0 : ℝ)..1, g s := by
      rw [norm_sub_rev, ← hFf, ← hFf]
      exact hmain
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((GradPrefixPathCost.sq_integral_le_weighted g hgc a).trans_eq ?_)
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hg, Real.sq_sqrt (hΦ0 s)]
  refine (ENNReal.ofReal_le_ofReal hsq).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hA, intervalIntegral.integral_of_le zero_le_one
    (f := fun s => Real.exp (a * s ^ 2) * Φ s),
    ofReal_integral_eq_lintegral_ofReal
      (hQi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (hΦ0 s))]
  congr 1
  exact lintegral_congr fun s => ENNReal.ofReal_mul (Real.exp_pos _).le

end SigmaModel.DelInitialRecovery
