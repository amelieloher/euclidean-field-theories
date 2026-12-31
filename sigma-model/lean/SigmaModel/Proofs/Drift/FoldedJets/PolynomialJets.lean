module

public import SigmaModel.Proofs.Drift.FiniteConditional.Polynomial
public import SigmaModel.Proofs.Tools.Jet.Composition

/-!
# Polynomial Gaussian majorants for derivatives at the expansion point,
L2231–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LiftFlatScore

noncomputable section

theorem scalar_polynomial_jet_bound {ι : Type} [Fintype ι] {r : ℕ}
    (f : ℝ → (ι → ℝ) → ℝ) (hf : ∀ z, ContDiffAt ℝ r (f · z) 0)
    (p : Fin (r+1) → MvPolynomial ι ℝ)
    (hp : ∀ j z, iteratedDeriv j.val (f · z) 0 = (p j).eval z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ k : ℕ, ∀ z, JetAt r (f · z) 0 (B*(1+‖z‖)^k) := by
  classical
  choose B hB k hk using fun j => DriftFiniteConditionalAux.PolyPath.polynomial_bound (p j)
  let C := ∑ j, B j
  let m := Finset.univ.sup k
  refine ⟨C, Finset.sum_nonneg fun j _ => hB j, m, fun z => ⟨hf z, ?_⟩⟩
  intro j hj
  let a : Fin (r+1) := ⟨j, by omega⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  change |iteratedDeriv a.val (f · z) 0| ≤ _
  rw [hp]
  exact (hk a z).trans (mul_le_mul
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ a))
    (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Finset.le_sup (Finset.mem_univ a)))
    (by positivity) (Finset.sum_nonneg fun i _ => hB i))

end

end SigmaModel.DriftFoldedJets
