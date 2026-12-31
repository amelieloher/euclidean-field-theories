module

public import SigmaModel.Statements.Bg.Kernels.Basic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Cauchy bounds along complex lines

Used for the coordinate divisions at L869 and L6725 and for shrinking the strip
in the square-root estimate at L1000 and L6816.
-/

public section

namespace SigmaModel.Bg.KernelDivision

open Metric Set

theorem isOpen_momentumStrip (a : ℝ) : IsOpen (momentumStrip a) := by
  rw [show momentumStrip a = ⋂ j, {p : Fin 2 → ℂ | |(p j).im| < a} by
    ext p; simp [momentumStrip]]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt ((Complex.continuous_im.comp (continuous_apply j)).abs) continuous_const

theorem norm_fderiv_apply_le_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : DifferentiableOn ℂ f U)
    {x v : E} {r B : ℝ} (hr : 0 < r) (hx : closedBall x r ⊆ U)
    (hB : ∀ y ∈ U, ‖f y‖ ≤ B) :
    ‖fderiv ℂ f x v‖ ≤ B / r * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let l : ℂ → E := fun z => x + z • v
  have hl : MapsTo l (closedBall 0 (r / ‖v‖)) U := by
    intro z hz
    apply hx
    rw [mem_closedBall, show dist (l z) x = ‖z‖ * ‖v‖ by
      simp [l, dist_eq_norm, norm_smul]]
    exact (le_div_iff₀ hvn).mp (mem_closedBall_zero_iff.mp hz)
  have hd : DifferentiableOn ℂ (f ∘ l) (closedBall 0 (r / ‖v‖)) :=
    hf.comp (by dsimp [l]; fun_prop) hl
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (div_pos hr hvn) (hd.diffContOnCl_ball subset_rfl)
    (fun z hz => hB _ (hl (sphere_subset_closedBall hz)))
  have hxU : x ∈ U := hx (mem_closedBall_self hr.le)
  have hlin : HasDerivAt l v 0 := by
    simpa [l] using (hasDerivAt_id (0 : ℂ)).smul_const v |>.const_add x
  have hd₀ : HasDerivAt (f ∘ l) (fderiv ℂ f x v) 0 := by
    have hfd := (hf.differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
    have hl₀ : l 0 = x := by simp [l]
    rw [← hl₀] at hfd
    simpa only [Function.comp_def, hl₀] using hfd.comp_hasDerivAt 0 hlin
  rw [hd₀.deriv, div_div_eq_mul_div, mul_comm B, mul_div_assoc, mul_comm] at hder
  exact hder


open Filter MeasureTheory
open scoped Topology Interval

/-- An interval integral of a jointly continuous, complex differentiable family. -/
theorem differentiableAt_intervalIntegral {F : (Fin 2 → ℂ) → ℝ → ℂ}
    {x : Fin 2 → ℂ} {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b)
    (hc : ContinuousOn (fun z : (Fin 2 → ℂ) × ℝ => F z.1 z.2) (ball x R ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 b, DifferentiableOn ℂ (fun y => F y t) (ball x R)) :
    DifferentiableAt ℂ (fun y => ∫ t in (0 : ℝ)..b, F y t) x := by
  let U := ball x (R / 2)
  let G := fun y t => fderiv ℂ (fun z => F z t) y
  have hU : U ⊆ ball x R := ball_subset_ball (by linarith)
  have hu : U ∈ 𝓝 x := ball_mem_nhds _ (by linarith)
  have hcont (y : Fin 2 → ℂ) (hy : y ∈ ball x R) : Continuous (F y) :=
    hc.comp_continuous
      (show Continuous (fun t : ℝ => (y, t)) from continuous_const.prodMk continuous_id)
      (fun t => ⟨hy, mem_univ t⟩)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x (R * 3 / 4)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := b))).exists_bound_of_continuousOn
      (hc.mono fun _ hz => ⟨closedBall_subset_ball (by linarith) hz.1, mem_univ _⟩)
  -- Retract onto a closed ball in the domain to use measurability of the parameterized derivative.
  let clamp : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun y => x + (R / 2 / max (R / 2) ‖y - x‖) • (y - x)
  have hmax (y : Fin 2 → ℂ) : 0 < max (R / 2) ‖y - x‖ :=
    (by linarith : 0 < R / 2).trans_le (le_max_left _ _)
  have hclamp : Continuous clamp := by
    have hratio : Continuous (fun y : Fin 2 → ℂ => R / 2 / max (R / 2) ‖y - x‖) :=
      continuous_const.div (continuous_const.max (by fun_prop)) (fun y => (hmax y).ne')
    exact continuous_const.add (hratio.smul (by fun_prop))
  have hclamp_mem (y : Fin 2 → ℂ) : clamp y ∈ ball x R := by
    rw [mem_ball, dist_eq_norm]
    simp only [clamp, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (hmax y), abs_of_nonneg (by linarith : (0 : ℝ) ≤ R / 2)]
    have hm₀ := mul_le_mul_of_nonneg_left (le_max_right (R / 2) ‖y - x‖)
      (div_nonneg (by linarith : 0 ≤ R / 2) (hmax y).le)
    rw [div_mul_cancel₀ _ (hmax y).ne'] at hm₀
    exact hm₀.trans_lt (by linarith)
  have hfix : clamp =ᶠ[𝓝 x] id := by
    filter_upwards [hu] with y hy
    have hy' : ‖y - x‖ < R / 2 := by simpa [U, dist_eq_norm] using hy
    simp [clamp, max_eq_left hy'.le, (by linarith : R / 2 ≠ 0)]
  have hm : Measurable (G x) := by
    let L : ℝ → (Fin 2 → ℂ) → ℂ := fun t y => F (clamp y) t
    have hL : Continuous L.uncurry :=
      hc.comp_continuous ((hclamp.comp continuous_snd).prodMk continuous_fst)
        (fun z => ⟨hclamp_mem z.2, mem_univ _⟩)
    have hmeas := (measurable_fderiv_with_param ℂ hL).comp
      (measurable_id.prodMk (measurable_const (a := x)))
    convert hmeas using 1
    ext t : 1
    have heq : L t =ᶠ[𝓝 x] (fun y => F y t) :=
      hfix.mono fun y hy => congrArg (fun z => F z t) hy
    exact heq.fderiv_eq.symm
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (F' := G) (bound := fun _ => B / (R / 8)) (μ := volume) hu ?_ ?_
    hm.aestronglyMeasurable ?_ intervalIntegrable_const ?_).differentiableAt
  · filter_upwards [hu] with y hy using (hcont y (hU hy)).aestronglyMeasurable
  · exact (hcont x (mem_ball_self hR)).intervalIntegrable _ _
  · filter_upwards with t ht y hy
    rw [uIoc_of_le hb] at ht
    have htd := Ioc_subset_Icc_self ht
    have hsub : closedBall y (R / 8) ⊆ ball x (R * 3 / 4) := by
      intro z hz
      have hy' : dist y x < R / 2 := hy
      exact (dist_triangle z y x).trans_lt (by linarith [mem_closedBall.mp hz])
    refine (G y t).opNorm_le_bound (div_nonneg ?_ (by linarith)) fun v => ?_
    · exact (norm_nonneg _).trans (hB (x, t) ⟨mem_closedBall_self (by linarith), htd⟩)
    · exact norm_fderiv_apply_le_of_ball isOpen_ball
        ((hd t htd).mono (ball_subset_ball (by linarith))) (by linarith) hsub
        (fun z hz => hB (z, t) ⟨ball_subset_closedBall hz, htd⟩)
  · filter_upwards with t ht y hy
    rw [uIoc_of_le hb] at ht
    exact ((hd t (Ioc_subset_Icc_self ht)).differentiableAt
      (isOpen_ball.mem_nhds (hU hy))).hasFDerivAt

end SigmaModel.Bg.KernelDivision
