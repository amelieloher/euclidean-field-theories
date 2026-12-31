module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Proofs.Compact.Profiles.Growth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Radial penalty gradients and segment monotonicity (P2:L1282–1296). -/

public section

open SigmaModel.Compact SigmaModel.CompactProfiles
open MeasureTheory Set

namespace SigmaModel.Replace.Compare

noncomputable section

/-- The scalar derivative of the penalty with respect to squared chord length. -/
@[expose] def radialCoeff (d : Tests) (c : ℝ) (a : Amb 3) : ℝ :=
  c + d.ζ * (growth (fun t => 1 - d.penProfile.f t) (‖a‖^2/2/d.δ) - 1)

theorem gradient_Xi (d : Tests) (c : ℝ) (a : Amb 3) :
    gradient (Xi d c) a = radialCoeff d c a • a := by
  let F := fun s : ℝ => ∫ t in (0:ℝ)..s, growth (fun t => 1-d.penProfile.f t) (t/d.δ)-1
  have hcont : Continuous (fun t : ℝ => growth (fun t => 1-d.penProfile.f t) (t/d.δ)-1) :=
    ((growth_smooth d.penProfile).continuous.comp (by fun_prop)).sub continuous_const
  have hF : HasDerivAt F
      (growth (fun t => 1-d.penProfile.f t) (‖a‖^2/2/d.δ)-1) (‖a‖^2/2) :=
    primitive_hasDerivAt isOpen_univ ordConnected_univ hcont.continuousOn
      (mem_univ _) (mem_univ _)
  have hN : HasFDerivAt (fun b : Amb 3 => ‖b‖^2/2) (innerSL ℝ a) a := by
    convert ((hasFDerivAt_id a).norm_sq.mul_const (1/2:ℝ)) using 1
    · funext b
      simp only [id_eq]
      ring
    · ext b
      simp [innerSL_apply_apply]
  have h1 := (hF.comp_hasFDerivAt a hN).const_mul d.ζ
  have h2 := hN.const_mul c
  have h := h2.add h1
  have hXi : Xi d c = fun b => c * (‖b‖^2/2) + d.ζ * F (‖b‖^2/2) := by
    funext b
    unfold Xi Tests.B penalty F
    ring
  rw [hXi]
  apply ext_inner_left ℝ
  intro b
  rw [real_inner_comm (gradient _ _) b, inner_gradient_left]
  change fderiv ℝ ((fun y => c * (‖y‖^2/2)) +
    fun y => d.ζ * (F ∘ fun b => ‖b‖^2/2) y) a b = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, radialCoeff,
    real_inner_smul_right, innerSL_apply_apply, real_inner_comm b a]
  ring

theorem gradient_Xi_smooth (d : Tests) (c : ℝ) :
    ContDiff ℝ 1 (gradient (Xi d c)) := by
  rw [show gradient (Xi d c) = fun a => radialCoeff d c a • a from
    funext (gradient_Xi d c)]
  unfold radialCoeff
  have h : ContDiff ℝ 1 (growth (fun t => 1-d.penProfile.f t)) :=
    (growth_smooth _).of_le (by simp)
  have hn : ContDiff ℝ 1 (fun a : Amb 3 => ‖a‖^2) := contDiff_norm_sq ℝ
  fun_prop

theorem gradient_Xi_zero (d : Tests) (c : ℝ) : gradient (Xi d c) 0 = 0 := by
  rw [gradient_Xi, smul_zero]

theorem segment_gradient_eq (d : Tests) (c : ℝ) (v w : Amb 3) :
    (∫ t in (0:ℝ)..1, fderiv ℝ (gradient (Xi d c)) ((1-t) • v+t • w) (w-v)) =
      gradient (Xi d c) w - gradient (Xi d c) v := by
  let F := fun t : ℝ => gradient (Xi d c) ((1-t) • v+t • w)
  have hF : ContDiff ℝ 1 F := (gradient_Xi_smooth d c).comp (by fun_prop)
  have he (t : ℝ) : deriv F t =
      fderiv ℝ (gradient (Xi d c)) ((1-t) • v+t • w) (w-v) := by
    have hv : HasDerivAt (fun s : ℝ => (1-s) • v+s • w) (w-v) t := by
      convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).smul_const v).add
        ((hasDerivAt_id t).smul_const w) using 1
      · funext s
        simp [Pi.add_apply, sub_eq_add_neg]
      · simp [sub_eq_add_neg]
        abel
    have hg := (gradient_Xi_smooth d c).differentiable (by norm_num)
    exact (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt t hv).deriv
  simp_rw [← he]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (hF.differentiable (by norm_num)).differentiableAt)
    ((hF.continuous_deriv (by norm_num)).intervalIntegrable _ _)]
  simp [F]

end
end SigmaModel.Replace.Compare
