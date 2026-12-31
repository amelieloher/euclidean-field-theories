module

public import SigmaModel.Proofs.Screen.SeparatedDual.Pairing
public import SigmaModel.Proofs.FormCalc.Score.Scaling

/-! Homogeneity of conditional inverse norms for the coefficients in L5906. -/

public section

open MeasureTheory

namespace SigmaModel.ScreenPairWedge

open FormCalc ScreenSeparatedDual

variable {n t w p : ℕ}

theorem boxArr_smul (d : ℂ) (Z : Finset (Site t w))
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (η : Config (Site t w) n) (q : Config Z n) :
    arr (boxArr Z (fun q I => d * V q I) η q) = d • arr (boxArr Z V η q) := by
  apply PiLp.ext
  intro I
  simp [arr, boxArr, mul_left_comm]

/-- Multiplying a continuous tangent field by a constant multiplies its inverse norm
by the squared magnitude of that constant. -/
theorem inverse_smul (β h : ℝ) (X : Finset (Site t w)) (d : ℝ)
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I)
    (hf : ∀ Z ξ q, arr (boxArr Z V ξ q) ∈ fibre ℂ q (p + 1))
    (η : Config (Site t w) n) :
    screenBoxInverse β h X (fun q I => (d : ℂ) * V q I) η =
      d ^ 2 * screenBoxInverse β h X V η := by
  let W (q : Config (Site t w) n) (I : Idx (Site t w) n (p + 1)) := (d : ℂ) * V q I
  have hc := boxClass (β := β) X η V hV (hf X η)
  have hw := boxClass (β := β) X η W (fun I => continuous_const.mul (hV I)) (fun q => by
    rw [boxArr_smul]
    exact Submodule.smul_mem _ _ (hf X η q))
  have he : boxCls β X W η = (d : ℂ) • boxCls β X V η := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hc, hw, Lp.coeFn_smul (d : ℂ) (boxCls β X V η).val] with q hq hq' hs
    change (boxCls β X W η).val q = ((d : ℂ) • (boxCls β X V η).val) q
    rw [hq', hs]
    change arr (boxArr X W η q) = (d : ℂ) • (boxCls β X V η).val q
    rw [hq, boxArr_smul]
  unfold screenBoxInverse screenInverseSq
  change ‖minPair _ (boxCls β X W η)‖ ^ 2 = _
  rw [he, minPair_smul, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

end SigmaModel.ScreenPairWedge
