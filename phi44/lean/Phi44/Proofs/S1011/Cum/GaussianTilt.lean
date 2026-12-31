module

public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
# Cameron–Martin translation of the reference law

The finite-dimensional change of variables at paper lines 3724–3727.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.Cum

private theorem complete_square {X : Type*} [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (hC : C.PosDef) (f x : X → ℝ) :
    f ⬝ᵥ x - (1 / 2 : ℝ) * (f ⬝ᵥ (C *ᵥ f)) -
        (1 / 2 : ℝ) * (x ⬝ᵥ (C⁻¹ *ᵥ x)) =
      -(1 / 2 : ℝ) * ((x - C *ᵥ f) ⬝ᵥ (C⁻¹ *ᵥ (x - C *ᵥ f))) := by
  have hsym : (C⁻¹)ᵀ = C⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.inv.isHermitian.eq
  have hinv : C⁻¹ *ᵥ (C *ᵥ f) = f := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit),
      Matrix.one_mulVec]
  have hcross : (C *ᵥ f) ⬝ᵥ (C⁻¹ *ᵥ x) = f ⬝ᵥ x := by
    calc
      _ = (C *ᵥ f) ⬝ᵥ ((C⁻¹)ᵀ *ᵥ x) := by rw [hsym]
      _ = x ⬝ᵥ (C⁻¹ *ᵥ (C *ᵥ f)) := Matrix.dotProduct_transpose_mulVec _ _ _
      _ = _ := by rw [hinv, dotProduct_comm]
  rw [Matrix.mulVec_sub, hinv, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross,
    dotProduct_comm (C *ᵥ f) f, dotProduct_comm x f]
  ring

/-- Translating the test function is equivalent to multiplying it by the
normalised exponential linear tilt of the reference field. -/
theorem integral_refLaw_exp_linear (hquad : GibbsLaw.quadratic.Stmt)
    (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (hC : (refCov b m N ν t).PosDef) (f : TorusField N) (H : TorusField N → ℝ) :
    (∫ x, Real.exp (f ⬝ᵥ x - (1 / 2 : ℝ) * (f ⬝ᵥ (refCov b m N ν t *ᵥ f))) * H x
      ∂refLaw b m N ν t) =
    ∫ x, H (x + refCov b m N ν t *ᵥ f) ∂refLaw b m N ν t := by
  classical
  let C := refCov b m N ν t
  let W : TorusField N → ℝ := fun x => (1 / 2 : ℝ) * (x ⬝ᵥ (C⁻¹ *ᵥ x))
  have hdet := (Matrix.isUnit_iff_isUnit_det (refCov b m N ν t)).mp hC.isUnit
  have hlaw : gibbsLaw W = refLaw b m N ν t := by
    have h := (hquad (TorusSite N) C⁻¹ 0 hC.inv).2
    rw [Matrix.nonsing_inv_nonsing_inv _ hdet] at h
    simpa [W, C, refLaw] using h
  rw [← hlaw, gibbsLaw, integral_tilted, integral_tilted]
  rw [← integral_add_right_eq_self _ (C *ᵥ f)]
  congr 1
  funext x
  have hs : x + C *ᵥ f - C *ᵥ f = x := add_sub_cancel_right x (C *ᵥ f)
  have he := complete_square C hC f (x + C *ᵥ f)
  rw [hs] at he
  change (Real.exp (-W (x + C *ᵥ f)) / _) *
      (Real.exp (f ⬝ᵥ (x + C *ᵥ f) - (1 / 2 : ℝ) * (f ⬝ᵥ (C *ᵥ f))) * H (x + C *ᵥ f)) =
    (Real.exp (-W x) / _) * H (x + C *ᵥ f)
  have hm : Real.exp (-W (x + C *ᵥ f)) *
      Real.exp (f ⬝ᵥ (x + C *ᵥ f) - (1 / 2 : ℝ) * (f ⬝ᵥ (C *ᵥ f))) = Real.exp (-W x) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [W]
    linarith only [he]
  calc
    _ = (Real.exp (-W (x + C *ᵥ f)) *
          Real.exp (f ⬝ᵥ (x + C *ᵥ f) - (1 / 2 : ℝ) * (f ⬝ᵥ (C *ᵥ f)))) /
          (∫ z, Real.exp (-W z)) * H (x + C *ᵥ f) := by ring
    _ = _ := by rw [hm]

end Phi44.Proofs.Cum
