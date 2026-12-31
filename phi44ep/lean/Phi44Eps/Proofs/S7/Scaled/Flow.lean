module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Length.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Scaled.Products
import Phi44Eps.Proofs.S7.Scaled.Weights

/-!
# Lemma 7.3: The flow in units of the length

The profile equation is line 1831. For the other weights, the product rule
combines the insertion equation with the derivative of the prefactor in
line 1843. Its mass term completes the generator of the jumps (line 1845).
-/

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

open Scaled

/-- Lemma 7.3, the flow in units of `R` (lines 1826–1837). -/
public theorem scaledFlow : Phi44Eps.ScaledFlow.Stmt := by
  intro ε g lam R hp hR hχ
  obtain ⟨hs, _, _, _, hC, _, _⟩ := runningEquations ε g lam R hp hR hχ
  refine ⟨hs, profile_deriv hp hR hχ, fun n hn x => ?_⟩
  have hA := hasDerivAt_prefactor hR hs.chi_pos hC n
  have hV := flowEquationLength ε g lam R hp hR hχ n (by omega) x
  rw [show (fun r => shapeWeight ε g lam r x) =
    prefactor ε g lam n * (fun r => signedCumulant (cutLaw ε g lam r 0) x) from funext fun _ => weight_fin x]
  refine (hA.mul hV).congr_deriv ?_
  have h := prefactor_insertion hp hR hχ hs.chi_pos hn x
  rw [show R⁻¹ * ((exponent ε n - (2 * n : ℕ) * (alphaExp ε * runningMass ε g lam R - massLoop ε g lam R)) *
      prefactor ε g lam n R) * signedCumulant (cutLaw ε g lam R 0) x =
    R⁻¹ * ((exponent ε n - (2 * n : ℕ) * (alphaExp ε * runningMass ε g lam R - massLoop ε g lam R)) *
      shapeWeight ε g lam R x) by rw [weight_fin]; ring]
  unfold jumpGenerator
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  change _ = _
  rw [exponent]
  linear_combination R⁻¹ * h

end Phi44Eps.Proofs
