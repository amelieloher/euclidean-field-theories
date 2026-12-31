module

public import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra

/-! Evaluation of the elementary scalar products of the formal vector algebra
in LowExpansionParts (L1926, L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {X X' : Type} {n : ℕ} {φ : Leg X X' → Amb n}

theorem hasEval_variable (s : Sym2 (Leg X X')) :
    Gram.HasEval (↑(MvPolynomial.X s : MvPolynomial _ ℝ) : Gram X X') φ ∧
      Gram.eval (↑(MvPolynomial.X s : MvPolynomial _ ℝ) : Gram X X') φ = letterEval φ s := by
  let F : Gram X X' := ↑(MvPolynomial.X s : MvPolynomial _ ℝ)
  let m₀ : Sym2 (Leg X X') →₀ ℕ := Finsupp.single s 1
  have hz (m : Sym2 (Leg X X') →₀ ℕ) (hm : m ≠ m₀) :
      F.evalSummand φ m = 0 := by
    change m ≠ Finsupp.single s 1 at hm
    simp [F, Gram.evalSummand, MvPowerSeries.coeff_X, hm]
  change F.HasEval φ ∧ F.eval φ = _
  refine ⟨summable_of_ne_finset_zero (s := {m₀}) (fun m hm => by
    rw [hz m (by simpa using hm), abs_zero]), ?_⟩
  change (∑' m, F.evalSummand φ m) = _
  rw [tsum_eq_single m₀ hz]
  simp [F, m₀, Gram.evalSummand, MvPowerSeries.coeff_X, Finsupp.prod_single_index]

/-- Evaluating the formal inner product of elementary legs gives the actual inner product.
The pole and the output legs obey the unit and tangent relations built into the algebra. -/
theorem hasEval_letter (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0) (a b : Leg X X') :
    (letter a b).HasEval φ ∧ (letter a b).eval φ = inner ℝ (φ a) (φ b) := by
  cases a with
  | pole =>
    cases b with
    | pole =>
      rw [he]
      simpa [letter, letterPoly] using (hasEval_C (φ := φ) 1)
    | out y => simpa [letter, letterPoly, ht] using (hasEval_C (φ := φ) 0)
    | noise x =>
      simpa [letter, letterPoly, letterEval] using
        (hasEval_variable (φ := φ) s(Leg.pole, Leg.noise x))
  | out y =>
    cases b with
    | pole =>
      rw [real_inner_comm, ht]
      simpa [letter, letterPoly] using (hasEval_C (φ := φ) 0)
    | out z =>
      simpa [letter, letterPoly, letterEval] using
        (hasEval_variable (φ := φ) s(Leg.out y, Leg.out z))
    | noise x =>
      simpa [letter, letterPoly, letterEval] using
        (hasEval_variable (φ := φ) s(Leg.out y, Leg.noise x))
  | noise x =>
    cases b with
    | pole =>
      simpa [letter, letterPoly, letterEval] using
        (hasEval_variable (φ := φ) s(Leg.noise x, Leg.pole))
    | out y =>
      simpa [letter, letterPoly, letterEval] using
        (hasEval_variable (φ := φ) s(Leg.noise x, Leg.out y))
    | noise z =>
      simpa [letter, letterPoly, letterEval] using
        (hasEval_variable (φ := φ) s(Leg.noise x, Leg.noise z))

end SigmaModel.LowExpansionAux
