module

public import YMFlow.M1.Proofs.Backstep.BridgeB
public import YMFlow.M1.Proofs.Backstep.GTerm
public import YMFlow.M1.Proofs.Backstep.Psd
import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.PJ1
import YMFlow.Lib.Poly.Poly01

/-!
# Backstep, helper: the Gaussian bridge (Steps 4 and 5 of the note)

`E[P_X(J^Λ B + Z^Λ)]` on the torus (with `K̃`, `X` the links of `Ŷ` outside the tree) against
`E[P(JB + Z)]` on `ℤ⁴` (with `K`): Statement 4.19 for the two fields restricted to `Ŷ`, the terms with a
tree link vanish, and the terms with a link outside `Ŷ` are bounded by `e^{-νR}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory ProbabilityTheory YMFlow

variable {N : ℕ}

/-- The links of `Ŷ`. -/
def Hset (b R : ℕ) : Set (Link ℤ) := {e | Lib.Misc.HatLink b R e}

/-- The terms of `P` with a link outside `Ŷ` have `‖·‖°_0 ≤ e^{-νR}`. -/
theorem wnorm_PnX_hat_le {b R : ℕ} (hb : 0 < b) {ν : ℝ} (hν : 0 ≤ ν) {d : ℕ} (P : Poly N d)
    (hP : P.wnorm ν ≤ 1) :
    (PnX P (Hset b R)).wnorm 0 ≤ ENNReal.ofReal (Real.exp (-(ν * R))) := by
  refine (wnorm_polyRestr_tail P _ _ hν (R := R) fun l es hes => ?_).trans ?_
  · have : ∃ i, ¬ Lib.Misc.HatLink b R (es i) := by
      by_contra hc
      push Not at hc
      exact hes hc
    obtain ⟨i, hi⟩ := this
    exact_mod_cast (Lib.Misc.radius_of_not_hat hb hi).trans (Lib.Laplace.tupleRadius_ge es i)
  · calc ENNReal.ofReal (Real.exp (-(ν * R))) * P.wnorm ν
        ≤ ENNReal.ofReal (Real.exp (-(ν * R))) * 1 := by gcongr
      _ = _ := mul_one _

/-- The torus expectation of `P_X` is the Gaussian polynomial expectation of the restricted field. -/
theorem integral_PX_eq {b R : ℕ} {L : ℕ+} {Γ : Link (Torus L) → Link (Torus L) → ℝ}
    (hS : (covMatT (N := N) Γ).PosSemidef) {d : ℕ} (P : Poly N d) (μ : Field (Torus L) (Lie N))
    (hreal : GaussCompare.Realized (PX P (Lib.Misc.Xset b R)) (meanX (Lib.Misc.HatLink b R) μ)
      (covX (N := N) (Lib.Misc.HatLink b R) Γ)) :
    ∫ x, (PX P (Lib.Misc.Xset b R)).eval (periodic L (μ + fieldOfCoord x))
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
      gaussPolyExpGen (PX P (Lib.Misc.Xset b R)) (meanX (Lib.Misc.HatLink b R) μ) (covX (N := N) (Lib.Misc.HatLink b R) Γ) := by
  rw [← integral_eval_eq (Lib.Misc.HatLink b R) hS _ μ hreal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine Lib.Poly.eval_congr_on _ (Lib.Misc.Xset b R) (fun l es h => PX_coef_out P _ h) fun e he => ?_
  simp only [periodic, if_pos he.1]

end YMFlow.M1.Backstep
