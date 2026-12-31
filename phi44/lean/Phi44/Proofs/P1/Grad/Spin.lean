module

public import Phi44.Defs.P1b.Gradient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact smooth cutoffs approximate a spin and its constant gradient, as used in line 5017. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

namespace Phi44.Proofs.Grad

private theorem lp_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Field} (v : Lp E 2 μ) :
    ‖v‖ ^ 2 = ∫ φ, ‖v φ‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem lp_tendsto_dominated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Field}
    (f : ℕ → Field → E) (u : Field → E) (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (b : Field → ℝ) (hb : Integrable b μ)
    (hbound : ∀ n φ, ‖f n φ - u φ‖ ^ 2 ≤ b φ)
    (hlim : ∀ φ, Tendsto (fun n => f n φ) atTop (𝓝 (u φ))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hu.toLp u)) := by
  have H := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n φ => ‖f n φ - u φ‖ ^ 2) (f := fun _ => 0) b
    (fun n => ((hf n).aestronglyMeasurable.sub hu.aestronglyMeasurable).norm.pow 2) hb
    (fun n => Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbound n φ)
    (Eventually.of_forall fun φ => by
      have ht : Tendsto (fun n => f n φ - u φ) atTop (𝓝 (u φ - u φ)) :=
        (hlim φ).sub tendsto_const_nhds
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using ht.norm.pow 2)
  rw [integral_zero] at H
  have hnorm (n : ℕ) :
      dist ((hf n).toLp (f n)) (hu.toLp u) ^ 2 = ∫ φ, ‖f n φ - u φ‖ ^ 2 ∂μ := by
    rw [dist_eq_norm, lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hu.toLp u), (hf n).coeFn_toLp, hu.coeFn_toLp]
      with φ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hsq := (Real.continuous_sqrt.continuousAt.tendsto.comp H)
  rw [Real.sqrt_zero] at hsq
  exact hsq.congr fun n => by rw [Function.comp_apply, ← hnorm, Real.sqrt_sq dist_nonneg]

private def bump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def profile (t : ℝ) : ℝ := t * bump t

private theorem profile_smooth : ContDiff ℝ ∞ profile := contDiff_id.mul bump.contDiff

private theorem profile_support : HasCompactSupport profile := bump.hasCompactSupport.mul_left

private theorem profile_deriv_zero : deriv profile 0 = 1 := by
  have hb : (bump : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 :=
    bump.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self zero_lt_one)
  have he : profile =ᶠ[𝓝 (0 : ℝ)] id := hb.mono fun t ht => by
    change t * bump t = t
    rw [ht, mul_one]
  exact ((hasDerivAt_id 0).congr_of_eventuallyEq he).deriv

private def radius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem small_arg (t : ℝ) : Tendsto (fun n => (radius n)⁻¹ * t) atTop (𝓝 0) := by
  have hr : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [zero_mul, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hr).mul_const t

private def clipped (n : ℕ) (t : ℝ) : ℝ := radius n * profile ((radius n)⁻¹ * t)

private theorem clipped_eq (n : ℕ) (t : ℝ) : clipped n t = t * bump ((radius n)⁻¹ * t) := by
  unfold clipped profile
  field_simp [(radius_pos n).ne']

private theorem clipped_smooth (n : ℕ) : ContDiff ℝ ∞ (clipped n) :=
  contDiff_const.mul (profile_smooth.comp (contDiff_const.mul contDiff_id))

private theorem clipped_support (n : ℕ) : HasCompactSupport (clipped n) :=
  (profile_support.comp_homeomorph (Homeomorph.mulLeft₀ _ (inv_ne_zero (radius_pos n).ne'))).mul_left

private theorem clipped_derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (clipped n) (deriv profile ((radius n)⁻¹ * t)) t := by
  have h := (profile_smooth.differentiable (by simp) _).hasDerivAt.scomp t
    ((hasDerivAt_id t).const_mul ((radius n)⁻¹))
  have hh := h.const_mul (radius n)
  change HasDerivAt (clipped n)
    (radius n * (((radius n)⁻¹ * 1) • deriv profile ((radius n)⁻¹ * t))) t at hh
  rwa [smul_eq_mul, mul_one, ← mul_assoc, mul_inv_cancel₀ (radius_pos n).ne', one_mul] at hh

private theorem clipped_partial (n : ℕ) (x y : Site) (φ : Field) :
    spinPartial (fun η => clipped n (η x)) y φ =
      (lp.single 2 x (deriv profile ((radius n)⁻¹ * φ x)) : Ell2) y := by
  by_cases h : y = x
  · subst y
    rw [lp.single_apply_self]
    unfold spinPartial
    simp only [Function.update_self]
    have hD := (clipped_derivative n (φ x)).scomp_of_eq 0
      ((hasDerivAt_id 0).const_add (φ x)) (by simp only [id_eq, add_zero])
    rw [one_smul] at hD
    exact hD.deriv
  · rw [lp.single_apply_ne _ _ _ h]
    unfold spinPartial
    simp only [Function.update_of_ne (Ne.symm h), deriv_const]

private theorem clipped_cylinder (n : ℕ) (x : Site) :
    IsSmoothCylinder (fun φ => clipped n (φ x)) := by
  let e := ContinuousLinearEquiv.funUnique (R := ℝ) (M := ℝ) (ι := Fin 1)
  exact ⟨1, fun _ => x, clipped n ∘ e, (clipped_smooth n).comp e.contDiff,
    (clipped_support n).comp_homeomorph e.toHomeomorph, rfl⟩

private theorem clipped_bound (n : ℕ) (t : ℝ) : ‖clipped n t‖ ≤ ‖t‖ := by
  rw [clipped_eq, norm_mul, Real.norm_eq_abs (bump _), abs_of_nonneg bump.nonneg]
  exact mul_le_of_le_one_right (norm_nonneg _) bump.le_one

private theorem clipped_tendsto (t : ℝ) : Tendsto (fun n => clipped n t) atTop (𝓝 t) := by
  have H := (bump.continuous.continuousAt.tendsto.comp (small_arg t)).const_mul t
  have h0 : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  rw [h0, mul_one] at H
  exact H.congr fun n => (clipped_eq n t).symm

private theorem clipped_L2 {μ : Measure Field} (x : Site)
    (hs : MemLp (fun φ : Field => φ x) 2 μ) (n : ℕ) :
    MemLp (fun φ : Field => clipped n (φ x)) 2 μ :=
  hs.of_le (((clipped_smooth n).continuous.comp (continuous_apply x)).aestronglyMeasurable)
    (Eventually.of_forall fun φ => clipped_bound n (φ x))

private theorem clipped_L2_tendsto {μ : Measure Field} (x : Site)
    (hs : MemLp (fun φ : Field => φ x) 2 μ) :
    Tendsto (fun n => (clipped_L2 x hs n).toLp (fun φ : Field => clipped n (φ x))) atTop
      (𝓝 (hs.toLp (fun φ : Field => φ x))) := by
  apply lp_tendsto_dominated _ _ _ _ (fun φ => 4 * (φ x) ^ 2) (hs.integrable_sq.const_mul 4)
    _ (fun φ => clipped_tendsto (φ x))
  intro n φ
  have h := (norm_sub_le (clipped n (φ x)) (φ x)).trans (add_le_add_left (clipped_bound n (φ x)) _)
  calc
    ‖clipped n (φ x) - φ x‖ ^ 2 ≤ (‖φ x‖ + ‖φ x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [Real.norm_eq_abs]; nlinarith only [sq_abs (φ x)]

private def spinUnit (x : Site) : ℝ →L[ℝ] Ell2 :=
  lp.singleContinuousLinearMap ℝ (fun _ : Site => ℝ) 2 x

private def scalarCutoff (x : Site) (n : ℕ) (φ : Field) : ℝ :=
  deriv profile ((radius n)⁻¹ * φ x)

private theorem profile_deriv_continuous : Continuous (deriv profile) :=
  profile_smooth.continuous_deriv (by simp)

private theorem scalarCutoff_L2 {μ : Measure Field} [IsProbabilityMeasure μ]
    (x : Site) (n : ℕ) : MemLp (scalarCutoff x n) 2 μ := by
  obtain ⟨C, hC⟩ := profile_deriv_continuous.bounded_above_of_compact_support profile_support.deriv
  have hv : Continuous (scalarCutoff x n) :=
    profile_deriv_continuous.comp (continuous_const.mul (continuous_apply x))
  exact MemLp.of_bound hv.aestronglyMeasurable C (Eventually.of_forall fun φ => hC _)

private theorem scalarCutoff_tendsto {μ : Measure Field} [IsProbabilityMeasure μ] (x : Site) :
    Tendsto (fun n => (scalarCutoff_L2 (μ := μ) x n).toLp (scalarCutoff x n)) atTop
      (𝓝 (Lp.const 2 μ (1 : ℝ))) := by
  obtain ⟨C, hC⟩ := profile_deriv_continuous.bounded_above_of_compact_support profile_support.deriv
  have hb (n : ℕ) (φ : Field) : ‖scalarCutoff x n φ - 1‖ ^ 2 ≤ (C + ‖(1 : ℝ)‖) ^ 2 := by
    have H : ‖scalarCutoff x n φ‖ ≤ C := hC ((radius n)⁻¹ * φ x)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left H _)) 2
  have hlim (φ : Field) : Tendsto (fun n => scalarCutoff x n φ) atTop (𝓝 1) := by
    have H := profile_deriv_continuous.continuousAt.tendsto.comp (small_arg (φ x))
    rwa [profile_deriv_zero] at H
  exact lp_tendsto_dominated (scalarCutoff x) (fun _ => (1 : ℝ)) (scalarCutoff_L2 x)
    (memLp_const 1) (fun _ => (C + ‖(1 : ℝ)‖) ^ 2) (integrable_const _) hb hlim

/-- A square integrable spin lies in the gradient graph with a constant unit gradient. -/
public theorem spin_constant_gradient (μ : Measure Field) [IsProbabilityMeasure μ]
    (F : L2 μ) (x : Site) (hF : (F : Field → ℝ) =ᵐ[μ] fun φ => φ x) :
    (F, Lp.const 2 μ (lp.single (E := fun _ : Site => ℝ) 2 x 1)) ∈ gradGraph μ := by
  have hs : MemLp (fun φ : Field => φ x) 2 μ := (Lp.memLp F).ae_eq hF
  have hft := clipped_L2_tendsto x hs
  have heF : hs.toLp (fun φ => φ x) = F := Lp.ext (hs.coeFn_toLp.trans hF.symm)
  rw [heF] at hft
  let A := (spinUnit x).compLpL 2 μ
  have hA : A (Lp.const 2 μ 1) = Lp.const 2 μ (lp.single (E := fun _ : Site => ℝ) 2 x 1) := by
    apply Lp.ext
    filter_upwards [(spinUnit x).coeFn_compLpL (Lp.const 2 μ 1), Lp.coeFn_const 2 μ (1 : ℝ),
      Lp.coeFn_const 2 μ (lp.single (E := fun _ : Site => ℝ) 2 x 1)] with φ h1 h2 h3
    change ((spinUnit x).compLpL 2 μ (Lp.const 2 μ 1)) φ = _
    rw [h1, h2, h3]
    rfl
  have hvt := A.continuous.continuousAt.tendsto.comp (scalarCutoff_tendsto (μ := μ) x)
  rw [hA] at hvt
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hft.prodMk_nhds hvt)
  refine Eventually.of_forall fun n => Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  refine ⟨fun φ => clipped n (φ x), clipped_cylinder n x, (clipped_L2 x hs n).coeFn_toLp, ?_⟩
  let d := (scalarCutoff_L2 (μ := μ) x n).toLp (scalarCutoff x n)
  filter_upwards [(spinUnit x).coeFn_compLpL d, (scalarCutoff_L2 (μ := μ) x n).coeFn_toLp]
    with φ h1 h2
  intro y
  change (((spinUnit x).compLpL 2 μ d) φ : Site → ℝ) y = _
  rw [h1, h2]
  exact (clipped_partial n x y φ).symm

end Phi44.Proofs.Grad
