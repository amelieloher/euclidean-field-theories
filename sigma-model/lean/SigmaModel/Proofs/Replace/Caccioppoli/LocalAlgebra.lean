module

public import SigmaModel.Proofs.Replace.Caccioppoli.Euler
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The segment and cutoff product estimates (P2:L1332–1344). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

noncomputable section

open Compact Replace

theorem gradient_increment_eq_integral (d : Tests) (c : ℝ)
    (hXi : ContDiff ℝ 2 (Xi d c)) (v w : Amb 3) :
    gradient (Xi d c) w - gradient (Xi d c) v =
      ∫ t in (0:ℝ)..1, fderiv ℝ (gradient (Xi d c)) ((1-t) • v+t • w) (w-v) := by
  let g := gradient (Xi d c)
  have hg : ContDiff ℝ 1 g := by
    unfold g gradient
    exact (InnerProductSpace.toDual ℝ (Amb 3)).symm.toContinuousLinearEquiv.contDiff.comp
      (hXi.fderiv_right (by norm_num))
  let line (t : ℝ) := (1-t) • v + t • w
  have hline (t : ℝ) : HasDerivAt line (w-v) t := by
    have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).smul_const v).add
      ((hasDerivAt_id t).smul_const w)
    convert h using 1
    · rfl
    · simp [sub_eq_add_neg, add_comm]
  have hh (t : ℝ) : HasDerivAt (g ∘ line) (fderiv ℝ g (line t) (w-v)) t :=
    ((hg.differentiable (by norm_num)) (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hc : Continuous (fun t => fderiv ℝ g (line t) (w-v)) := by
    have hcont := hg.continuous_fderiv (by norm_num)
    exact ((hcont.comp (show Continuous line from by unfold line; fun_prop)).clm_apply
      continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hc.intervalIntegrable 0 1)]
  simp [g, line]

theorem local_test_bound {a B A r s : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (v w T : Amb 3)
    (hcoer : a * A * ‖w-v‖^2 ≤ inner ℝ (w-v) T)
    (hnorm : ‖T‖ ≤ B*A*‖w-v‖) :
    a/4 * (r^2+s^2)*A*‖w-v‖^2 ≤
      inner ℝ (s^2 • w - r^2 • v) T +
        (B^2/a) * (s-r)^2 * A * (‖v‖^2+‖w‖^2) := by
  let D := ‖w-v‖
  let S := ‖v‖+‖w‖
  let X := (r+s)*D
  let Y := B * |s-r| * S
  have hprod : (2:ℝ) • (s^2 • w - r^2 • v) =
      (r^2+s^2) • (w-v) + (s^2-r^2) • (w+v) := by
    ext j
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have herr : -A*X*Y ≤ (s^2-r^2)*inner ℝ (w+v) T := by
    have hinner : |inner ℝ (w+v) T| ≤ S*(B*A*D) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hS : ‖w+v‖ ≤ S := by simpa [S, add_comm] using norm_add_le w v
      exact mul_le_mul hS hnorm (norm_nonneg _) (by positivity)
    have habs : |(s^2-r^2)*inner ℝ (w+v) T| ≤ A*X*Y := by
      rw [abs_mul, show s^2-r^2 = (s-r)*(r+s) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hr hs)]
      calc
        _ ≤ |s-r| * (r+s)*(S*(B*A*D)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = _ := by unfold X Y; ring
    simpa only [neg_mul] using (neg_le_neg habs).trans (neg_abs_le _)
  have hyoung : X*Y ≤ a/4*X^2 + Y^2/a := by
    rw [← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ ha
    calc
      0 ≤ (a*X-2*Y)^2/4 := by positivity
      _ = a*(a/4*X^2 + Y^2/a - X*Y) := by field_simp; ring
  have hX : X^2 ≤ 2*(r^2+s^2)*D^2 := by
    unfold X
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg D)
    nlinarith [sq_nonneg (r-s)]
  have hY : Y^2 ≤ 2*B^2*(s-r)^2*(‖v‖^2+‖w‖^2) := by
    unfold Y S
    rw [mul_pow, mul_pow, sq_abs]
    rw [show 2*B^2*(s-r)^2*(‖v‖^2+‖w‖^2) =
      (B^2*(s-r)^2)*(2*(‖v‖^2+‖w‖^2)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (‖v‖-‖w‖)]
  have hprincipal := mul_le_mul_of_nonneg_left hcoer (show 0 ≤ r^2+s^2 by positivity)
  have hpair := congrArg (fun q : Amb 3 => inner ℝ q T) hprod
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hpair
  have he := mul_le_mul_of_nonneg_left hyoung hA
  have hx := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ A*(a/4))
  have hy := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ A/a)
  have hE : A*X*Y ≤ a/2*(r^2+s^2)*A*D^2 +
      2*(B^2/a)*(s-r)^2*A*(‖v‖^2+‖w‖^2) := by
    calc
      _ = A*(X*Y) := by ring
      _ ≤ A*(a/4*X^2+Y^2/a) := he
      _ = A*(a/4)*X^2+(A/a)*Y^2 := by ring
      _ ≤ _ := (add_le_add hx hy).trans_eq (by ring)
  have hP : a*(r^2+s^2)*A*D^2 ≤ (r^2+s^2)*inner ℝ (w-v) T := by
    exact (show _ = (r^2+s^2)*(a*A*‖w-v‖^2) by unfold D; ring).le.trans hprincipal
  change a/4*(r^2+s^2)*A*D^2 ≤ _
  nlinarith only [hP, hpair, herr, hE]

end
end SigmaModel.ReplaceCaccioppoli
