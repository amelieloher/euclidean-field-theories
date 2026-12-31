module

public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Inputs to the one-step coefficient equations

L2375–L2385 and L2410. The trajectory supplies the scalar neighborhood
at any smaller input rate, and the first correction is independent of
the sextic tensor.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

/-- Evaluating the tensor polynomial at zero keeps its leading coefficients. -/
theorem eval_zero_coefficients {d : ℕ} {X : Type} (T : DriftSeries d X) :
    T.eval 0 = ⟨T.K 0, T.F 0, T.G⟩ := by
  have hK : (T.eval 0).K = T.K 0 := by
    funext x y
    simp [DriftSeries.eval, Fin.sum_univ_three]
  have hF : (T.eval 0).F = T.F 0 := by
    funext I w
    simp [DriftSeries.eval, Fin.sum_univ_two]
  cases he : T.eval 0 with
  | mk K F G =>
    simp only [he] at hK hF
    have hG : G = T.G := congrArg DriftTensors.G he.symm
    rw [hK, hF, hG]

/-- Locality and the class of the leading form give the scalar neighborhood
at a rate below the rate of the trajectory. -/
theorem leading_isDriftScalar {d : ℕ} {F : FormClass} {h r ε : ℝ} {κ : Lattice → ℝ}
    {T : DriftSeries d Lattice} (hr : r ≤ h) (hκ : IsForm F κ) (hK : T.K 0 = convKer κ)
    (hT : IsDriftJetLocal h T) : IsDriftScalar F r ε κ := by
  obtain ⟨k, hk, hs, hz, hsym⟩ := hT.1 0
  have he : k = κ := by
    funext x
    simpa only [convKer, sub_zero] using congrFun (congrFun (hk.symm.trans hK) 0) x
  subst k
  have hsr : Summable (fun x => |κ x| * Real.exp (r * FreeStep.latticeSize x)) :=
    hs.of_nonneg_of_le (fun _ => by positivity) fun x => mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)))) (abs_nonneg _)
  exact ⟨hsr, hz, hsym, κ, hκ, hsr, by simp [driftStripNorm, driftStripSymbol]⟩

/-- The first Gaussian correction reads the Hessian and quartic only. -/
theorem firstCorrection_forget_sextic {d : ℕ} {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X) (m : ℕ) :
    (driftFiniteCorrections Q T m).1 =
      (driftFiniteCorrections Q (⟨T.K, T.F, 0⟩ : DriftTensors d X) m).1 := rfl

end SigmaModel.DriftMapOneStepBounds
