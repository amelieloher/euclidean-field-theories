module

public import SigmaModel.Proofs.Grad.PrefixPath.Tangent
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The change of a test function along one move path (P2:L3633–3636)

The paper integrates the derivative along the path and uses Minkowski's inequality.
Here the same gain comes from the Cauchy–Schwarz inequality with the weight `exp (a s²)`.
-/

public section

namespace SigmaModel.GradPrefixPathCost

open Compact Grad MeasureTheory
open scoped ENNReal

/-- Cauchy–Schwarz on the unit interval with the Gaussian weight. -/
theorem sq_integral_le_weighted (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) (a : ℝ) :
    (∫ s in (0 : ℝ)..1, g s) ^ 2 ≤
      (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) *
        ∫ s in (0 : ℝ)..1, Real.exp (a * s ^ 2) * g s ^ 2 := by
  have hg' : ContinuousOn g (Set.uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
  set A := ∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2) with hA
  set I := ∫ s in (0 : ℝ)..1, g s with hI
  set Q := ∫ s in (0 : ℝ)..1, Real.exp (a * s ^ 2) * g s ^ 2 with hQ
  have hw : Continuous fun s : ℝ => Real.exp (-a * s ^ 2) := by fun_prop
  have hApos : 0 < A :=
    intervalIntegral.intervalIntegral_pos_of_pos (hw.intervalIntegrable _ _)
      (fun _ => Real.exp_pos _) zero_lt_one
  have h1 : IntervalIntegrable (fun s => Real.exp (a * s ^ 2) * g s ^ 2) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) (hg'.pow 2)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s => 2 * (I / A) * g s) volume 0 1 :=
    (hg'.intervalIntegrable).const_mul _
  have h3 : IntervalIntegrable (fun s => (I / A) ^ 2 * Real.exp (-a * s ^ 2)) volume 0 1 :=
    (hw.intervalIntegrable _ _).const_mul _
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..1, (Real.exp (a * s ^ 2) * g s ^ 2 - 2 * (I / A) * g s +
      (I / A) ^ 2 * Real.exp (-a * s ^ 2)) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s _ => ?_
    have he : Real.exp (-a * s ^ 2) = (Real.exp (a * s ^ 2))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    have hp := Real.exp_pos (a * s ^ 2)
    have h : Real.exp (a * s ^ 2) * g s ^ 2 - 2 * (I / A) * g s +
        (I / A) ^ 2 * Real.exp (-a * s ^ 2) =
        (Real.exp (a * s ^ 2) * g s - I / A) ^ 2 * (Real.exp (a * s ^ 2))⁻¹ := by
      rw [he]
      field_simp
      ring
    rw [h]
    positivity
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← hQ, ← hI, ← hA] at h0
  have h4 : Q - 2 * (I / A) * I + (I / A) ^ 2 * A = Q - I ^ 2 / A := by
    field_simp
    ring
  rw [h4, sub_nonneg, div_le_iff₀ hApos] at h0
  rwa [mul_comm]

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The change of `f` along a smooth path of fields which moves only the spins in `S`,
each with speed at most `C`. -/
theorem sq_norm_sub_path_le (f : Config X n → ℂ) (D : Set (Config X n)) (hD : IsOpen D)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart D))
    (γ : ℝ → Config X n)
    (hγ : ∀ x, ContDiff ℝ (↑(⊤ : ℕ∞)) fun s => (γ s x : Amb n))
    (hγD : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ D)
    (S : Finset X) (hS : ∀ x ∉ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s x = γ 0 x)
    (C : ℝ) (hC : 0 ≤ C)
    (hspeed : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(γ s x : Amb n) - (γ s' x : Amb n)‖ ≤ C * |s - s'|) (a : ℝ) :
    ENNReal.ofReal (‖f (γ 0) - f (γ 1)‖ ^ 2) ≤
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) *
        ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (a * s ^ 2)) *
          ENNReal.ofReal (S.card * C ^ 2 * ∑ x ∈ S, complexSiteSq f (γ s) x) := by
  set u : ℝ → X → Amb n := fun s => Bg.ambientConfig (γ s) with hu
  have hus : ContDiff ℝ (↑(⊤ : ℕ∞)) u := contDiff_pi.mpr hγ
  have hud : Differentiable ℝ u := hus.differentiable (by simp)
  have hO : IsOpen (ambientChart D) := CompactLocalCentres.isOpen_ambientChart D hD
  have huO : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s ∈ ambientChart D := fun s hs =>
    CompactLocalCentres.ambientChart_coe D (γ s) (hγD s hs)
  have hfd : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (normalizedExtension f) (u s) :=
    fun s hs => (hf.contDiffAt (hO.mem_nhds (huO s hs))).differentiableAt (by simp)
  set F' : ℝ → ℂ := fun s => fderiv ℝ (normalizedExtension f) (u s) (deriv u s) with hF'
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => normalizedExtension f (u s)) (F' s) s := fun s hs =>
    (hfd s hs).hasFDerivAt.comp_hasDerivAt s (hud s).hasDerivAt
  have hcont : ContinuousOn F' (Set.Icc 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen hO (by simp)).comp hus.continuous.continuousOn
      huO).clm_apply (hus.continuous_deriv (by simp)).continuousOn
  have hcont' : ContinuousOn F' (Set.uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
  have hftc : ∫ s in (0 : ℝ)..1, F' s = f (γ 1) - f (γ 0) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hder s (by rwa [Set.uIcc_of_le zero_le_one] at hs))
      hcont'.intervalIntegrable]
    exact congrArg₂ (· - ·) (CompactLocalCentres.normalizedExtension_coe f (γ 1))
      (CompactLocalCentres.normalizedExtension_coe f (γ 0))
  have hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ‖F' s‖ ^ 2 ≤ S.card * C ^ 2 * ∑ x ∈ S, complexSiteSq f (γ s) x := by
    intro s hs
    have hs' := Set.Ioo_subset_Icc_self hs
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs.1 hs.2
    have hx (x : X) : HasDerivAt (fun r => (γ r x : Amb n)) (deriv u s x) s :=
      hasDerivAt_pi.mp (hud s).hasDerivAt x
    refine sq_norm_fderiv_le f (γ s) (hfd s hs') (deriv u s) S C (fun x => ?_)
      (fun x hxS => ?_) (fun x _ => ?_)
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
    · have hL : LipschitzOnWith ⟨C, hC⟩ (fun r => (γ r x : Amb n)) (Set.Icc 0 1) :=
        LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => by
          rw [dist_eq_norm, Real.dist_eq]
          exact hspeed r hr r' hr' x
      exact (hx x).le_of_lipschitzOn hnhds hL
  have hA : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  have hQi : ContinuousOn (fun s => Real.exp (a * s ^ 2) * ‖F' s‖ ^ 2) (Set.Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) (hcont.norm.pow 2)
  have hsq : ‖f (γ 0) - f (γ 1)‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) *
        ∫ s in (0 : ℝ)..1, Real.exp (a * s ^ 2) * ‖F' s‖ ^ 2 := by
    refine le_trans ?_ (sq_integral_le_weighted (fun s => ‖F' s‖) hcont.norm a)
    rw [norm_sub_rev, ← hftc]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (intervalIntegral.norm_integral_le_integral_norm zero_le_one) 2
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [ENNReal.ofReal_mul hA, intervalIntegral.integral_of_le zero_le_one
    (f := fun s => Real.exp (a * s ^ 2) * ‖F' s‖ ^ 2),
    ofReal_integral_eq_lintegral_ofReal
      (hQi.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => by positivity)]
  refine mul_le_mul_right ?_ _
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hbound s hs)) _

end SigmaModel.GradPrefixPathCost
