module

public import SigmaModel.Statements.Entropy.Stable
import SigmaModel.Proofs.Entropy.Stable.InactiveFields
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Real roots on magnetic lines

P2:L5268. Stability excludes the upper half-plane, and the real
coefficients exclude the lower half-plane by conjugation.

-/

public section

open MvPolynomial
open scoped ComplexConjugate

namespace SigmaModel

universe u

private theorem realRoot : EntropyRealRootRestriction.Stmt.{u} := by
  intro d V _ p hp h0 v hv s hs
  have hd : Differentiable ℂ fun z : V × Fin (d + 1) → ℂ => aeval z p := by
    intro z
    simp only [aeval_def, eval₂_eq']
    fun_prop
  have h00 : aeval (0 : V × Fin (d + 1) → ℂ) p ≠ 0 := by
    have : aeval (0 : V × Fin (d + 1) → ℂ) p = ((eval 0 p : ℝ) : ℂ) := by
      simp [MvPolynomial.aeval_def]
    rw [this]
    exact_mod_cast h0
  have up : ∀ s : ℂ, 0 < s.im → aeval (fun j => s * (v j : ℂ)) p ≠ 0 := by
    intro s hs
    refine EntropyInactiveFields.proof d V _ hd hp h00 _ fun i => ?_
    rcases hv i with h | h
    · left
      intro a
      simp [h a]
    · right
      simp only [Complex.im_mul_ofReal, mul_pow, ← Finset.mul_sum]
      exact ⟨mul_pos hs h.1, mul_lt_mul_of_pos_left h.2 (by positivity)⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · apply up (conj s) (by simpa using h)
    have : aeval (fun j => conj s * (v j : ℂ)) p =
        conj (aeval (fun j => s * (v j : ℂ)) p) := by
      have e := MvPolynomial.map_aeval (R := ℝ) (fun j => s * (v j : ℂ)) (starRingEnd ℂ) p
      rw [e]
      simp only [map_mul, Complex.conj_ofReal, aeval_def, coe_eval₂Hom]
      congr 1
      ext x
      simp
    rw [this, hs, map_zero]
  · exact up s h hs

theorem EntropyRealRootRestriction.proof : EntropyRealRootRestriction.Stmt := realRoot

end SigmaModel
