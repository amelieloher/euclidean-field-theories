module

public import SigmaModel.Statements.Stable.Lines

/-!
# Compactness at a possible collision

Node u.s1415.limitpoly, L6428–L6446. Fixed degree and coefficient convergence
keep the translated limits in the real polynomial ring.
-/

@[expose] public section

open Filter MvPolynomial Set Topology

namespace SigmaModel

/-- u.s1415.limitpoly, L6428–L6438. If stability is not relatively open at a stable
parameter, normalize the translated deformations and extract a stable double-root limit.
Inputs are `RotorAxisStable.Stmt`, `RotorStableAxis.Stmt`, `RotorDeformationLeading.Stmt`
and `Bg.HurwitzTube.Stmt`. No integrals occur. -/
def RotorCollision.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (N : V → ℕ), (∀ i, 0 < N i) →
    ∀ (δ t : ℝ), 0 < δ → t ∈ Icc (0 : ℝ) 1 → (g.deformation (d := d) N δ t).Stable →
    (¬ ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, (g.deformation (d := d) N δ s).Stable) →
    ∃ (F : RotorPoly V d) (x : ℕ → V × Fin (d + 1) → ℝ) (c : ℕ → ℝ),
      F ≠ 0 ∧ F.Stable ∧ eval 0 F = 0 ∧ eval 0 (rotorAxisDeriv d F) = 0 ∧
      ∀ a, Tendsto
        (fun k => (c k • (g.deformation N δ t : RotorPoly V d).translate (x k)).coeff a)
        atTop (𝓝 (F.coeff a))

/-- u.s1415.limitpoly, L6438. Undo the deformation on the nonzero limit extracted
by `RotorCollision.Stmt`. Translations commute with the constant-coefficient
operator, and the finite-sum exponential is invertible and continuous with a fixed
upper degree bound. No integrals occur. -/
def RotorUndoDeformation.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ)
    (F : RotorPoly V d) (x : ℕ → V × Fin (d + 1) → ℝ) (c : ℕ → ℝ), F ≠ 0 →
    (∀ a, Tendsto
      (fun k => (c k • (g.deformation N δ t : RotorPoly V d).translate (x k)).coeff a)
      atTop (𝓝 (F.coeff a))) →
    ∃ P : RotorPoly V d, P ≠ 0 ∧ F = rotorExpNeg (g.deformationOp d δ t) P ∧
      ∀ a, Tendsto
        (fun k => (c k • (rotorProduct N : RotorPoly V d).translate (x k)).coeff a)
        atTop (𝓝 (P.coeff a))

/-- u.s1415.limitpoly, L6438–L6446. The nonzero coefficient limits of normalized
translates of `rotorProduct` have precisely the site-factor form used in
`RotorLimitProductEquation.Stmt`. No integrals occur. -/
def RotorTranslateLimit.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (N : V → ℕ), (∀ i, 0 < N i) →
    ∀ (x : ℕ → V × Fin (d + 1) → ℝ) (c : ℕ → ℝ) (P : RotorPoly V d), P ≠ 0 →
    (∀ a, Tendsto
      (fun k => (c k • (rotorProduct N : RotorPoly V d).translate (x k)).coeff a)
      atTop (𝓝 (P.coeff a))) →
    RotorLimitProduct N P

end SigmaModel
