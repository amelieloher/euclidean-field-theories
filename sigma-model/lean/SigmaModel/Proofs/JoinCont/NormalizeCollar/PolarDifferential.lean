module

public import SigmaModel.Statements.JoinCont.MeanAssembly
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Log-polar differentials for `JoinContNormalizeCollar` (C1, P2:L4207–4219) -/

public section

open Set MeasureTheory

namespace SigmaModel.JoinContNormalizeCollar

noncomputable section

private abbrev e (i : Fin 2) : E2 := EuclideanSpace.single i 1

theorem polar_coordinates (u θ : ℝ) :
    joinPolar u θ = Real.exp u •
      (Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1) := by
  unfold joinPolar
  congr 1
  ext i
  fin_cases i <;> simp

private theorem hasDerivAt_polar_radius (u θ : ℝ) :
    HasDerivAt (fun u => joinPolar u θ) (joinPolar u θ) u := by
  simp only [polar_coordinates]
  exact (Real.hasDerivAt_exp u).smul_const _

private theorem hasDerivAt_polar_angle (u θ : ℝ) :
    HasDerivAt (joinPolar u) (joinPolar u (θ + Real.pi / 2)) θ := by
  have hd := (((Real.hasDerivAt_cos θ).smul_const (e 0)).add
    ((Real.hasDerivAt_sin θ).smul_const (e 1))).const_smul (Real.exp u)
  rw [polar_coordinates u (θ + Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  convert hd using 1
  funext y
  exact polar_coordinates u y

theorem continuous_polar : Continuous fun p : ℝ × ℝ => joinPolar p.1 p.2 := by
  simp only [polar_coordinates]
  fun_prop

theorem radial_eq {w : JoinContField} {u θ : ℝ} (h : DifferentiableAt ℝ w (joinPolar u θ)) :
    joinRadialDeriv w u θ = fderiv ℝ w (joinPolar u θ) (joinPolar u θ) :=
  (h.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_polar_radius u θ)).deriv

theorem angular_eq {w : JoinContField} {u θ : ℝ} (h : DifferentiableAt ℝ w (joinPolar u θ)) :
    joinAngularDeriv w u θ = fderiv ℝ w (joinPolar u θ) (joinPolar u (θ + Real.pi / 2)) :=
  (h.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polar_angle u θ)).deriv

/-- Conformal change of the half Dirichlet density at one log-polar point. -/
theorem polar_density {w : JoinContField} {u θ : ℝ}
    (h : DifferentiableAt ℝ w (joinPolar u θ)) :
    ‖joinRadialDeriv w u θ‖ ^ 2 + ‖joinAngularDeriv w u θ‖ ^ 2 =
      2 * (Real.exp u) ^ 2 * insertionEnergyDensity w (joinPolar u θ) := by
  let A := fderiv ℝ w (joinPolar u θ)
  let a := A (e 0)
  let b := A (e 1)
  rw [radial_eq h, angular_eq h]
  change ‖A (joinPolar u θ)‖ ^ 2 + ‖A (joinPolar u (θ + Real.pi / 2))‖ ^ 2 = _
  conv_lhs => rw [polar_coordinates u θ, polar_coordinates u (θ + Real.pi / 2)]
  simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, map_smul, map_add, norm_smul,
    Real.norm_eq_abs, sq_abs, mul_pow, insertionEnergyDensity, Fin.sum_univ_two]
  change (Real.exp u) ^ 2 * ‖Real.cos θ • a + Real.sin θ • b‖ ^ 2 +
    (Real.exp u) ^ 2 * ‖-Real.sin θ • a + Real.cos θ • b‖ ^ 2 =
    2 * (Real.exp u) ^ 2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2)
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination ((Real.exp u) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) *
    Real.sin_sq_add_cos_sq θ

/-- Continuity of the polar integrand with the log radius clamped to the regular region. -/
theorem continuous_polar_integrand {R b : ℝ} {w : JoinContField}
    (hb : Real.exp b < R + 2) (hw : ContDiffOn ℝ 2 w (joinContRegion R)) :
    Continuous (fun p : ℝ × ℝ =>
      ‖joinRadialDeriv w (min p.1 b) p.2‖ ^ 2 + ‖joinAngularDeriv w (min p.1 b) p.2‖ ^ 2) := by
  let P := fun p : ℝ × ℝ => joinPolar (min p.1 b) p.2
  let Q := fun p : ℝ × ℝ => joinPolar (min p.1 b) (p.2 + Real.pi / 2)
  have hP (p) : P p ∈ joinContRegion R := by
    simp only [P, joinContRegion, Metric.mem_ball, dist_zero_right, JoinContMean.polar_norm]
    exact (Real.exp_le_exp.mpr (min_le_right _ _)).trans_lt hb
  have cP : Continuous P :=
    continuous_polar.comp ((continuous_fst.min continuous_const).prodMk continuous_snd)
  have cQ : Continuous Q := continuous_polar.comp
    ((continuous_fst.min continuous_const).prodMk (continuous_snd.add continuous_const))
  have hv := hw.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hd := hv.comp_continuous cP hP
  refine (((hd.clm_apply cP).norm.pow 2).add ((hd.clm_apply cQ).norm.pow 2)).congr ?_
  intro p
  have hdiff := (hw.contDiffAt (Metric.isOpen_ball.mem_nhds (hP p))).differentiableAt
    (by norm_num)
  rw [radial_eq hdiff, angular_eq hdiff]
  rfl

end

end SigmaModel.JoinContNormalizeCollar
