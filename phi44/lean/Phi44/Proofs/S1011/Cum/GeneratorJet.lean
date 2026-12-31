module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Four derivatives of the Wick generating function

The exponent has an affine gradient and a constant Hessian. The resulting
fourth derivative contains the six single contractions and three double
contractions used at paper lines 3712 and 3728.
-/

public section

open scoped ContDiff

namespace Phi44.Proofs.Cum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def exponent (l : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) : ℝ :=
  l x - 1 / 2 * B x x

private noncomputable def linearJet (l : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (v x : E) : ℝ :=
  l v - B v x

variable (l : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ x y, B x y = B y x)

private theorem expJet_smooth : ContDiff ℝ ∞ (fun x => Real.exp (exponent l B x)) := by
  apply ContDiff.exp
  exact l.contDiff.sub (contDiff_const.mul (B.contDiff.clm_apply contDiff_id))

include hB in
private theorem exp_derivative_value (x u : E) :
    fderiv ℝ (fun x => Real.exp (exponent l B x)) x u =
      Real.exp (exponent l B x) * linearJet l B u x := by
  have h := (l.hasFDerivAt (x := x)).sub
    ((B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ))
  have he : HasFDerivAt (fun x => Real.exp (exponent l B x)) _ x := h.exp
  rw [he.fderiv]
  simp only [linearJet, exponent, Pi.sub_apply, _root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
  rw [hB x u]
  ring

private theorem lin_hasFDeriv (v x : E) :
    HasFDerivAt (linearJet l B v) (-B v) x := by
  have h := (hasFDerivAt_const (x := x) (c := l v)).sub (B v).hasFDerivAt
  rw [zero_sub] at h
  exact h

include hB in
private theorem exp_derivative (x : E) :
    HasFDerivAt (fun x => Real.exp (exponent l B x))
      (Real.exp (exponent l B x) • (l - B x)) x := by
  have hd := ((expJet_smooth l B).differentiable (by simp) x).hasFDerivAt
  have he : fderiv ℝ (fun x => Real.exp (exponent l B x)) x =
      Real.exp (exponent l B x) • (l - B x) := by
    ext u
    rw [exp_derivative_value l B hB]
    simp only [_root_.smul_apply, _root_.sub_apply, linearJet, smul_eq_mul]
    rw [hB u x]
  rw [he] at hd
  exact hd

include hB in
private theorem jet_one (x : E) (v : Fin 1 → E) :
    iteratedFDeriv ℝ 1 (fun z => Real.exp (exponent l B z)) x v =
      Real.exp (exponent l B x) * linearJet l B (v 0) x := by
  rw [iteratedFDeriv_one_apply, exp_derivative_value l B hB]

include hB in
private theorem jet_two (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun z => Real.exp (exponent l B z)) x v =
      Real.exp (exponent l B x) *
        (linearJet l B (v 0) x * linearJet l B (v 1) x - B (v 0) (v 1)) := by
  have hd := ((expJet_smooth l B).differentiable_iteratedFDeriv (m := 1) (show ((1 : ℕ) : ℕ∞ω) < ∞ by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1))) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp_rw [jet_one l B hB]
  have h := (exp_derivative l B hB x).mul (lin_hasFDeriv l B (v 1) x)
  have he := h.fderiv
  change fderiv ℝ (fun y => Real.exp (exponent l B y) * linearJet l B (v 1) y) x = _ at he
  change (fderiv ℝ (fun y => Real.exp (exponent l B y) * linearJet l B (v 1) y) x) (v 0) = _
  rw [he]
  simp only [linearJet, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, _root_.neg_apply, smul_eq_mul]
  rw [hB x (v 0), hB (v 1) (v 0)]
  ring

include hB in
private theorem jet_three (x : E) (v : Fin 3 → E) :
    iteratedFDeriv ℝ 3 (fun z => Real.exp (exponent l B z)) x v =
      Real.exp (exponent l B x) *
        (linearJet l B (v 0) x * linearJet l B (v 1) x * linearJet l B (v 2) x -
          B (v 0) (v 1) * linearJet l B (v 2) x - B (v 0) (v 2) * linearJet l B (v 1) x -
          B (v 1) (v 2) * linearJet l B (v 0) x) := by
  have hd := ((expJet_smooth l B).differentiable_iteratedFDeriv (m := 2) (show ((2 : ℕ) : ℕ∞ω) < ∞ by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp_rw [jet_two l B hB]
  have hp := ((lin_hasFDeriv l B (v 1) x).mul (lin_hasFDeriv l B (v 2) x)).sub_const (B (v 1) (v 2))
  have h := (exp_derivative l B hB x).mul hp
  have he := h.fderiv
  change fderiv ℝ (fun y => Real.exp (exponent l B y) *
    (linearJet l B (v 1) y * linearJet l B (v 2) y - B (v 1) (v 2))) x = _ at he
  change (fderiv ℝ (fun y => Real.exp (exponent l B y) *
    (linearJet l B (v 1) y * linearJet l B (v 2) y - B (v 1) (v 2))) x) (v 0) = _
  rw [he]
  simp only [linearJet, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, _root_.neg_apply, smul_eq_mul, Pi.mul_apply]
  rw [hB x (v 0), hB (v 1) (v 0), hB (v 2) (v 0)]
  ring

include hB in
/-- At the origin, the fourth derivative of the Gaussian-normalized
exponential is the quartic Wick polynomial in the four directions. -/
theorem wick_generator_fourth_derivative (v : Fin 4 → E) :
    iteratedFDeriv ℝ 4 (fun z => Real.exp (l z - 1 / 2 * B z z)) 0 v =
      l (v 0) * l (v 1) * l (v 2) * l (v 3) -
      B (v 0) (v 1) * (l (v 2) * l (v 3)) -
      B (v 0) (v 2) * (l (v 1) * l (v 3)) -
      B (v 0) (v 3) * (l (v 1) * l (v 2)) -
      B (v 1) (v 2) * (l (v 0) * l (v 3)) -
      B (v 1) (v 3) * (l (v 0) * l (v 2)) -
      B (v 2) (v 3) * (l (v 0) * l (v 1)) +
      (B (v 0) (v 1) * B (v 2) (v 3) +
       B (v 0) (v 2) * B (v 1) (v 3) + B (v 0) (v 3) * B (v 1) (v 2)) := by
  change iteratedFDeriv ℝ 4 (fun z => Real.exp (exponent l B z)) 0 v = _
  have hd := ((expJet_smooth l B).differentiable_iteratedFDeriv (m := 3) (show ((3 : ℕ) : ℕ∞ω) < ∞ by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 3))) 0
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp_rw [jet_three l B hB]
  have ha := lin_hasFDeriv l B (v 1) 0
  have hb := lin_hasFDeriv l B (v 2) 0
  have hc := lin_hasFDeriv l B (v 3) 0
  have hpa := ((ha.mul hb).mul hc).sub (hc.const_mul (B (v 1) (v 2)))
  have hp := (hpa.sub (hb.const_mul (B (v 1) (v 3)))).sub (ha.const_mul (B (v 2) (v 3)))
  have h := (exp_derivative l B hB 0).mul hp
  let F (z : E) := Real.exp (exponent l B z) *
    (linearJet l B (v 1) z * linearJet l B (v 2) z * linearJet l B (v 3) z -
      B (v 1) (v 2) * linearJet l B (v 3) z - B (v 1) (v 3) * linearJet l B (v 2) z -
      B (v 2) (v 3) * linearJet l B (v 1) z)
  have he := h.fderiv
  change fderiv ℝ F 0 = _ at he
  change fderiv ℝ F 0 (v 0) = _
  rw [he]
  simp only [linearJet, exponent, map_zero, sub_zero, mul_zero,
    Real.exp_zero, one_mul, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, _root_.neg_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
  rw [hB (v 1) (v 0), hB (v 2) (v 0), hB (v 3) (v 0)]
  ring

end Phi44.Proofs.Cum
