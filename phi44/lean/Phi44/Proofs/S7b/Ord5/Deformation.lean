module

public import Phi44.Proofs.S7b.Ord5.Mixtures
public import Phi44.Proofs.S7b.Ord5.Remainders
import Phi44.Proofs.S7b.Ord5.QuadraticLaw
import Phi44.Proofs.S7b.Ord5.Jets
import Phi44.Proofs.S7b.Adm.Calculus
import Mathlib.Tactic.Ring

/-!
# The interpolation between a shifted mixture and its quadratic part

Paper lines 1439–1441 and 1453. The base piece retains its constant,
because local factor bounds involve only positive derivative orders.
-/

open Matrix Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

/-- The interpolation used for the nonlinear expansion. -/
@[expose] public noncomputable def ordFiveDeformation {N : ℕ} [NeZero N]
    (H : TorusField N → ℝ) (φ : TorusField N) (τ u s : ℝ) (z : TorusField N) : ℝ :=
  (1 - τ) * ordFiveQuadratic H φ u z + τ * shiftedEnergy H φ s u z

/-- The order-two Taylor term of the even increment is the quadratic
form of the curvature excess. -/
public theorem ordFive_even_quadratic (hH : ContDiff ℝ ∞ H) (φ z : TorusField N) :
    ordFiveTaylorTerm (evenIncrement H φ) 2 z =
      1 / 2 * (z ⬝ᵥ ((hessian H φ - hessian H 0) *ᵥ z)) := by
  rw [ordFiveTaylorTerm, ordFive_even_jet hH φ (by decide : 1 ≤ 2)]
  rw [Matrix.sub_mulVec, dotProduct_sub, Phi44.Proofs.adm_hessian_form, Phi44.Proofs.adm_hessian_form]
  norm_num [_root_.sub_apply]

/-- The affine dependence on each parameter uses the Taylor pieces in the table. -/
public theorem ordFive_deformation_formula (hH : ContDiff ℝ ∞ H) (φ : TorusField N)
    (τ u s : ℝ) (z : TorusField N) :
    let O := oddIncrement H φ
    let E := evenIncrement H φ
    let Q := ordFiveTaylorTerm H 2
    let D := ordFiveTaylorTerm E 2
    ordFiveDeformation H φ τ u s z = Q z + u * D z +
      τ * (ordFiveRemainder H {2} z + u * ordFiveRemainder E {2} z + s * O z) := by
  dsimp only [ordFiveDeformation, ordFiveRemainder, shiftedEnergy, ordFiveQuadratic]
  rw [sum_singleton, sum_singleton, ordFive_taylor_quadratic, ordFive_even_quadratic hH,
    Matrix.sub_mulVec, dotProduct_sub]
  ring

/-- The deformation is an admissible mixture, stationary at zero. -/
public theorem ordFive_deformation_mixture {K : AdmConstants} {b m : ℕ} [NeZero b]
    {ε ε₀ : ℝ} (hε : ε ≤ ε₀) (hH : IsStepAdmissible K b m N ε H)
    (φ : TorusField N) {τ u s : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hV : IsMixture K b m N ε₀ (shiftedEnergy H φ s u))
    (hVD : DifferentiableAt ℝ (shiftedEnergy H φ s u) 0)
    (hstat : fderiv ℝ (shiftedEnergy H φ s u) 0 = 0) :
    IsMixture K b m N ε₀ (ordFiveDeformation H φ τ u s) ∧
      fderiv ℝ (ordFiveDeformation H φ τ u s) 0 = 0 := by
  refine ⟨ordFive_mixture_convex (ordFive_mixture_quadratic hε hH φ hu) hV hτ, ?_⟩
  have hD := hVD.hasFDerivAt
  rw [hstat] at hD
  have h := ((ordFive_stationary_quadratic H φ u).const_mul (1 - τ)).fun_add (hD.const_mul τ)
  change fderiv ℝ (fun z => (1 - τ) * ordFiveQuadratic H φ u z + τ * shiftedEnergy H φ s u z) 0 = 0
  simpa only [smul_zero, add_zero] using h.fderiv

/-- The quadratic piece of the even increment has the size of the
entrywise curvature bound in clause (ii). -/
public theorem ordFive_local_quadratic (hH : ContDiff ℝ ∞ H) {φ w : TorusField N}
    {r ϱ B : ℝ} (hr : 0 < r) (hrϱ : r ≤ ϱ) (hB : 0 ≤ B)
    (hw : ∀ x, 0 ≤ w x)
    (hD : ∀ x y, |(hessian H φ - hessian H 0) x y| ≤ B * env ϱ w ![x, y])
    (hE : ContDiff ℝ ∞ (evenIncrement H φ)) :
    IsLocalFactor (r / 16) 5 (B * ordFiveLocalCost r) w
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveTaylorTerm (evenIncrement H φ) 2 z) := by
  apply ordFive_term_factor hE (by decide) hr hB hw
  intro xs
  have hxs : xs = ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
  have he : derivEntry 2 (evenIncrement H φ) 0 xs = (hessian H φ - hessian H 0) (xs 0) (xs 1) := by
    unfold derivEntry
    rw [ordFive_even_jet hH φ (by decide : 1 ≤ 2)]
    simp only [show (-1 : ℝ) ^ 2 = 1 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      one_smul, _root_.sub_apply, Matrix.sub_apply, hessian, of_apply]
    simp only [← hxs, derivEntry]
  rw [he]
  refine (hD _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [← hxs]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw x)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hrϱ) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)

end Phi44.Proofs
