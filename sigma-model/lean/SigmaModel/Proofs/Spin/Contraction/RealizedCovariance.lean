module

public import SigmaModel.Proofs.Spin.Contraction.Potential
public import SigmaModel.Proofs.Spin.Contraction.CovarianceBounds
import Mathlib.Analysis.Matrix.Order

/-!
# Covariance of a realized auxiliary chart

L3297–L3302 and L3445. Exactness makes the finite covariance positive
definite, and the planar covariance estimate supplies uniform diagonals.
-/

public section

namespace SigmaModel.SpinContraction

open scoped Matrix Kronecker

/-- Positive definiteness is preserved by adding independent spin components. -/
theorem spinCovCoords_posDef {X : Type} [Fintype X] [DecidableEq X] {C : Matrix X X ℝ}
    (hC : C.PosDef) (n : ℕ) : (spinCovCoords n C).PosDef := by
  have he : spinCovCoords n C = C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    change (if i.2 = j.2 then C i.1 j.1 else 0) =
      C i.1 j.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2
    rw [Matrix.one_apply]
    split_ifs <;> simp
  rw [he]
  exact hC.kronecker Matrix.PosDef.one

/-- Bounds on the actual covariance in a realized ordinary-grid chart. -/
theorem realized_covariance_bounds (hCov : Covariance.Stmt) (n : ℕ) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) (L : ℕ) [NeZero L] :
    ∃ B : ℝ, 0 < B ∧ ∀ (b c C : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      0 < c → SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      (spinCovCoords n D.ops.cov).PosDef ∧
      ∀ x : (spinAux L (spinRadius 1 b)).Grp 0 × Fin n,
        spinCovCoords n D.ops.cov x x ≤ B := by
  obtain ⟨B, hB, H⟩ := folded_covariance_diagonal hCov A F L
  refine ⟨B, hB, ?_⟩
  intro b c C σpoly C_L A₀ d D O hc hD
  obtain ⟨_, _, _, _, K, i, κ, C₀, ε, ε', hg, _, hreal⟩ := hD
  obtain ⟨hO, hfold, _⟩ := hreal
  rw [hg] at hO
  let X := spinAux L (spinRadius 1 b)
  have hE := folded_exact (r := spinRadius 1 b) hc hO
  have hP : Matrix.PosDef (D.ops.cov : Matrix (X.Grp 0) (X.Grp 0) ℝ) := by
    rw [hfold]
    exact covariance_posDef hE
  refine ⟨spinCovCoords_posDef hP n, fun x => ?_⟩
  have h := H (ordinaryGrid φ L) hO.grid rfl κ C₀ hO.form hO.cov (X.per 0) x.1
  rw [spinCovCoords, ite_eq_left rfl, hfold]
  change foldKernel (X.per 0).lift (X.per 0).proj O.cov x.1 x.1 ≤ B
  rw [hO.step.1]
  exact (le_abs_self _).trans h

end SigmaModel.SpinContraction
