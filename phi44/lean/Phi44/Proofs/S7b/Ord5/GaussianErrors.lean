module

public import Phi44.Proofs.S7b.Ord5.ScalarBounds
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S7b.Ord5.Remainders
import Phi44.Proofs.S7b.Ord5.CumulantLinear
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.S7b.Ord5.DegreeApplications

/-!
# Gaussian errors after polynomial cancellation

The two cancellations at paper line 1513 leave the weighted Taylor
remainders of the base energy and of the odd increment.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]
variable {V : TorusField (b * n) → ℝ} {z' : TorusField n} {ys : Fin 5 → TorusSite n}
variable {q C : ℝ} {w : TorusField (b * n)} {wbar : TorusField n}
variable {m : TorusField (b * n)} {S : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ}

/-- The two cubic pieces cancel in the Gaussian odd pair. -/
public theorem ordFive_gaussian_odd_pair (hgauss : GaussianCumulants.Stmt) (hLS : LeonovShiryaev.Stmt)
    (hlin : JointCumulant.multilinear.Stmt)
    (hLaw : conditionalLaw b V z' = (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
    (hS : S.PosSemidef) (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hm : ∀ a : ℝ, Integrable (fun z : TorusField (b * n) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    (hW : OrdFiveScalarBound q C w wbar V z' ys) (O : TorusField (b * n) → ℝ)
    (hO : HasExpGrowth O) {a d : ℝ}
    (hOloc : IsLocalFactor (q / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => O z))
    (hCloc : IsLocalFactor (q / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveTaylorTerm O 3 z))
    (hRloc : IsLocalFactor (q / 16) 5 d (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveRemainder O {3} z)) :
    |ordFiveCumulant V z' ys ![O, O]| ≤ (2 * C * (d * a)) * envGrowth q wbar ys z' := by
  let T := ordFiveTaylorTerm O 3
  let R := ordFiveRemainder O {3}
  have hT := ordFive_taylor_growth O 3
  have hR : HasExpGrowth R := by
    have hr : R = fun z => -1 * T z + O z := by
      funext z
      simp only [R, T, ordFiveRemainder, sum_singleton]
      ring
    rw [hr]
    exact ordFive_growth_affine hT hO (-1)
  have he (z : TorusField (b * n)) : O z = T z + R z := by
    simp only [R, ordFiveRemainder, sum_singleton, T]
    ring
  have hz : ordFiveCumulant V z' ys ![T, T] = 0 := by
    have hm' := fun a => hLaw ▸ hm a
    unfold ordFiveCumulant
    rw [hLaw]
    have heq : (fun i : Fin 2 => ordFiveTaylorTerm (![O, O] i) (![3, 3] i)) = ![T, T] := by
      funext i
      fin_cases i <;> rfl
    have h := ordFive_gaussian_taylor_zero hgauss hLS hlin m S hS hm' ![3, 3]
      (by decide : (∑ i, (![3, 3] : Fin 2 → ℕ) i) + 5 < 2 * (2 + 4)) ![O, O] ys
    rwa [heq] at h
  rw [ordFive_pair_polynomial_remainders hlin hprob hm O O T T R R he he hT hT hR hR hO hz]
  have h1 := ordFive_bound_pair hW (σ := 1 / 2) (η := 1 / 2)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by norm_num)
    (by simpa only [← Real.sqrt_eq_rpow] using hRloc)
    (by simpa only [← Real.sqrt_eq_rpow] using hOloc)
  have h2 := ordFive_bound_pair hW (σ := 1 / 2) (η := 1 / 2)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by norm_num)
    (by simpa only [← Real.sqrt_eq_rpow] using hCloc)
    (by simpa only [← Real.sqrt_eq_rpow] using hRloc)
  simp only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h1 h2
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The quartic base part cancels against the quadratic increment. -/
public theorem ordFive_gaussian_base_pair (hgauss : GaussianCumulants.Stmt) (hLS : LeonovShiryaev.Stmt)
    (hlin : JointCumulant.multilinear.Stmt)
    (hLaw : conditionalLaw b V z' = (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
    (hS : S.PosSemidef) (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hm : ∀ a : ℝ, Integrable (fun z : TorusField (b * n) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    (hW : OrdFiveScalarBound q C w wbar V z' ys)
    (E H : TorusField (b * n) → ℝ)
    (hB : HasExpGrowth (ordFiveRemainder H {2})) {a d : ℝ}
    (hDloc : IsLocalFactor (q / 16) 5 a w
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveTaylorTerm E 2 z))
    (hRloc : IsLocalFactor (q / 16) 5 d 1
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveRemainder H {2, 4} z)) :
    |ordFiveCumulant V z' ys ![ordFiveTaylorTerm E 2, ordFiveRemainder H {2}]| ≤
      C * (a * d) * envGrowth q wbar ys z' := by
  let D := ordFiveTaylorTerm E 2
  let T := ordFiveTaylorTerm H 4
  let B := ordFiveRemainder H {2}
  let R := ordFiveRemainder H {2, 4}
  have he (z : TorusField (b * n)) : B z = T z + R z := by
    simp [B, R, T, ordFiveRemainder, sum_insert]
    ring
  have hR : HasExpGrowth R := by
    have h := ordFive_growth_affine (ordFive_taylor_growth H 4) hB (-1)
    have hfun : R = fun z => -1 * T z + B z := by
      funext z
      rw [he z]
      ring
    exact hfun.symm ▸ h
  have hz : ordFiveCumulant V z' ys ![D, T] = 0 := by
    have hm' := fun a => hLaw ▸ hm a
    unfold ordFiveCumulant
    rw [hLaw]
    have heq : (fun i : Fin 2 => ordFiveTaylorTerm (![E, H] i) (![2, 4] i)) = ![D, T] := by
      funext i
      fin_cases i <;> rfl
    have h := ordFive_gaussian_taylor_zero hgauss hLS hlin m S hS hm' ![2, 4]
      (by decide : (∑ i, (![2, 4] : Fin 2 → ℕ) i) + 5 < 2 * (2 + 4)) ![E, H] ys
    rwa [heq] at h
  change |ordFiveCumulant V z' ys ![D, B]| ≤ _
  rw [funext he, ordFive_pair_expand_right hlin hprob hm D T R
    (ordFive_taylor_growth E 2) (ordFive_taylor_growth H 4) hR, hz, zero_add]
  have hR₀ : IsLocalFactor (q / 16) 5 d (fun x => w x ^ (0 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => R z) := by
    simpa only [R, Real.rpow_zero, show (fun _ : TorusSite (b * n) => (1 : ℝ)) = (1 : TorusField (b * n)) from rfl]
      using hRloc
  simpa only [D, add_zero, Real.rpow_one] using
    ordFive_bound_pair hW (σ := 1) (η := 0) (Or.inr (Or.inr rfl)) (Or.inl rfl) (by norm_num)
      (by simpa only [Real.rpow_one] using hDloc) hR₀

end Phi44.Proofs
