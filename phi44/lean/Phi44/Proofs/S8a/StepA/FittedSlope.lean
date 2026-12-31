module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepA.Shape
import Phi44.Proofs.S8a.StepA.Envelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Controlling the fitted slope on the trial interval

The total of the reference precision is independent of the stiffness.
A bound on the derivative of the averaged Hessian therefore controls
the total of the fitted Hessian deviation throughout the trial interval
(paper lines 2062–2064).
-/

open Matrix

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r A B D : ℝ} {H : TorusField N → ℝ}

/-- The total at any trial stiffness follows from its value at the
initial stiffness and the entrywise derivative estimate. -/
public theorem stepA_coordB_total_move (hr : 0 < r)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hT : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refCov b m N u t)⁻¹ = matrixTotal (refCov b m N ν t)⁻¹)
    (h₀ : |matrixTotal (coordB b m N t H ν)| ≤ A)
    (hD : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y, ∃ d,
      HasDerivAt (fun v => refAvgHessian b m N v t H x y) d u ∧ |d| ≤ B * env (2 * r) 1 ![x, y])
    (hB : 0 ≤ B)
    (hrow : ∀ (F : Matrix (TorusSite N) (TorusSite N) ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ x y, |F x y| ≤ ε * env (2 * r) 1 ![x, y]) →
      ∀ x, ∑ y, Real.exp (r * torusDist x y) * |F x y| ≤ D * ε)
    (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :
    |matrixTotal (coordB b m N t H u)| ≤ A + D * (2 * B) := by
  let I := Set.Icc (1 / 2 : ℝ) 2
  let F := refAvgHessian b m N u t H - refAvgHessian b m N ν t H
  have hF (x y : TorusSite N) : |F x y| ≤ (2 * B) * env (2 * r) 1 ![x, y] := by
    choose d hd using fun v : I => hD v v.property x y
    let d' (v : ℝ) := if hv : v ∈ I then d ⟨v, hv⟩ else 0
    have hh (v : ℝ) (hv : v ∈ I) :
        HasDerivWithinAt (fun v => refAvgHessian b m N v t H x y) (d' v) I v := by
      simpa only [d', dite_eq_left hv] using (hd ⟨v, hv⟩).1.hasDerivWithinAt
    have hb (v : ℝ) (hv : v ∈ I) : ‖d' v‖ ≤ B * env (2 * r) 1 ![x, y] := by
      simpa only [d', dite_eq_left hv, Real.norm_eq_abs] using (hd ⟨v, hv⟩).2
    have hmove := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hh hb hν hu
    have hrange : |u - ν| ≤ 2 := abs_le.mpr ⟨by linarith only [hu.1, hν.2], by linarith only [hu.2, hν.1]⟩
    have henv : 0 ≤ env (2 * r) 1 ![x, y] := by unfold env; exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity
    simp only [Real.norm_eq_abs] at hmove
    exact hmove.trans ((mul_le_mul_of_nonneg_left hrange (mul_nonneg hB henv)).trans_eq (by ring))
  have hf := (stepA_rowFunctionals hr F (hrow F (2 * B) (by positivity) hF 0)).1
  have hsum : matrixTotal (coordB b m N t H u) = matrixTotal (coordB b m N t H ν) + matrixTotal F := by
    unfold F matrixTotal at *
    simp only [coordB, Matrix.sub_apply, Finset.sum_sub_distrib] at *
    linarith only [hT u hu]
  rw [hsum]
  exact (abs_add_le ..).trans (add_le_add h₀ hf)

end Phi44.Proofs
