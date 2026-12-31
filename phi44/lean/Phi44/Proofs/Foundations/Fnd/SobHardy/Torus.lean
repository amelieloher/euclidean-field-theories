module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Proofs.Foundations.Fnd.SobHardy.Energy
import Phi44.Proofs.Foundations.Fnd.SobHardy.TorusHardy
import Phi44.Proofs.Foundations.Fnd.SobHardy.TorusSobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite-torus inequality of paper lines 691–696. -/

open Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem torus_line_energy {N : ℕ} [NeZero N] (f : TorusField N) (e : TorusSite N) :
    (∑ x, -(f x * (f (x + e) + f (x - e) - 2 * f x))) =
      ∑ x, (f (x + e) - f x)^2 := by
  have hc : (∑ x, f x * f (x - e)) = ∑ x, f (x + e) * f x := by
    symm
    have hh := Equiv.sum_comp (Equiv.addRight e) (fun x => f x * f (x - e))
    change (∑ x, f (x + e) * f (x + e - e)) = _ at hh
    simpa only [add_sub_cancel_right] using hh
  have hs : (∑ x, f (x + e)^2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight e) (fun x => f x ^ 2)
  calc
    _ = ∑ x, (2 * f x ^ 2 - f (x + e) * f x - f x * f (x - e)) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      conv_rhs => enter [2, x]; rw [show (f (x + e) - f x)^2 =
          f (x + e)^2 + f x^2 - 2 * (f (x + e) * f x) by ring]
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hc, hs]
      ring

/-- The massive Laplacian form equals the sum of forward bond and mass energies. -/
public theorem torus_massive_form {N : ℕ} [NeZero N] (b : ℕ) (f : TorusField N) :
    f ⬝ᵥ ((-laplacian N + ((b : ℝ)^2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f)
      = sbForm b f := by
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, laplacian_mulVec_apply,
    mul_add, mul_neg, sum_add_distrib]
  unfold sbForm gradEnergy
  congr 1
  · simp only [mul_sum, ← sum_neg_distrib]
    rw [sum_comm (t := (univ : Finset (Fin 4))), sum_comm (t := (univ : Finset (Fin 4)))]
    exact sum_congr rfl fun k _ => torus_line_energy f (unitSite k)
  · calc
      _ = ∑ x, ((b : ℝ)^2)⁻¹ * f x ^ 2 := sum_congr rfl fun _ _ => by ring
      _ = _ := (mul_sum _ _ _).symm

public theorem torusSobolevHardy : TorusSobolevHardy.Stmt := by
  refine ⟨240073, ?_⟩
  intro b N _ hb hbN f x₀
  rw [torus_massive_form]
  have hS := sobHardy_sobolev hb hbN f
  have hH := sobHardy_hardy hb hbN x₀ f
  have hM := sbForm_nonneg b f
  have hS' : Real.sqrt (∑ x, f x ^ 4) ≤ 73 * sbForm b f := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) hM, ?_⟩
    exact hS.trans (by nlinarith only [sq_nonneg (sbForm b f)])
  linarith only [hS', hH]

end Phi44.Proofs
