module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.Remainders
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.CumulantLinear
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.S7b.Ord5.CumulantLinear
import Mathlib.Tactic.Ring

/-!
# Error from the fifth-order odd remainder in the cubic pair

The Gaussian terms with a factor of the odd Taylor remainder are
estimated by Corollary 7.12, as in paper line 1485.
-/

open Filter MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At fixed law, replacing both odd factors by their cubic jets
produces a bounded remainder in the fourth-order observation tensor. -/
public theorem cubicPairError (hlin : JointCumulant.multilinear.Stmt)
    {V : TorusField (b * n) → ℝ} {p : TorusField n} {ys : Fin 4 → TorusSite n}
    (hprob : IsProbabilityMeasure (conditionalLaw b V p))
    (hm : ∀ a : ℝ, Integrable (fun z : TorusField (b * n) => Real.exp (a * ‖z‖))
      (conditionalLaw b V p))
    {r R C : ℝ} {w : TorusField (b * n)} {wbar : TorusField n}
    (hW : ScalarBound r R C w wbar V p ys) (O : TorusField (b * n) → ℝ)
    (hO : HasExpGrowth O) {a d : ℝ}
    (hOloc : IsLocalFactor (r / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => O z))
    (hCloc : IsLocalFactor (r / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveTaylorTerm O 3 z))
    (hRloc : IsLocalFactor (r / 16) 5 d (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveRemainder O {3} z)) :
    let T := ordFiveTaylorTerm O 3
    |observedCumulant V p ys ![O, O] - observedCumulant V p ys ![T, T]| ≤
      (2 * C * (d * a)) * envGrowth R wbar ys p := by
  let T := ordFiveTaylorTerm O 3
  let G := ordFiveRemainder O {3}
  have hT := ordFive_taylor_growth O 3
  have hG : HasExpGrowth G := by
    have hr : G = fun z => -1 * T z + O z := by
      funext z
      simp only [G, T, ordFiveRemainder, sum_singleton]
      ring
    rw [hr]
    exact ordFive_growth_affine hT hO (-1)
  have he (z : TorusField (b * n)) : O z = T z + G z := by
    simp only [G, ordFiveRemainder, sum_singleton, T]
    ring
  change |observedCumulant V p ys ![O, O] - observedCumulant V p ys ![T, T]| ≤ _
  rw [pairPolynomialRemainders hlin hprob hm O O T T G G he he hT hT hG hG hO]
  have h₁ := bound_pair hW (σ := 1 / 2) (η := 1 / 2)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by norm_num)
    (by simpa only [← Real.sqrt_eq_rpow] using hRloc)
    (by simpa only [← Real.sqrt_eq_rpow] using hOloc)
  have h₂ := bound_pair hW (σ := 1 / 2) (η := 1 / 2)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by norm_num)
    (by simpa only [← Real.sqrt_eq_rpow] using hCloc)
    (by simpa only [← Real.sqrt_eq_rpow] using hRloc)
  simp only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h₁ h₂
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Phi44.Proofs.Ord24
