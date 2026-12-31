module

public import SigmaModel.Statements.Bg.Lattice.Basic
public import SigmaModel.Statements.Bg.Kernels.TorusFourier
public import SigmaModel.Statements.Bg.Kernels.LatticeLogSum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# b.torus-green

The finite inverse, traces and edge projection serve `u.s67.micro-moments`
at L2513, `e.drift.colour` at L2537–L2569 and `u.s67.circle` at L2571–L2576.
Use `TorusFourier.Stmt` for the counting normalization. The Green inverse alone
has a related proof in the formalization of the four-dimensional model, `archive/v1/Phi44/Lattice/Laplacian.lean`,
`Phi44.existsUnique_isProperGreen`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace SigmaModel.Bg

/-- Finite mean-zero inverse and the edge projection. Periods at least three give the
bond convention of L200. The square symmetry assertions use equal periods. -/
def TorusGreen.Stmt : Prop :=
  ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
    let T := Site t w
    let v : ℝ := (t : ℝ) * (w : ℝ)
    let G : Matrix T T ℝ := fun x y => torusGreen (y - x)
    let D := siteGradient t w
    let A := Dᵀ * D
    let Q : Matrix T T ℝ := 1 - Matrix.of fun _ _ => v⁻¹
    let P := D * G * Dᵀ
    (∀ k : T, k ≠ 0 → 0 < latticeOmega (torusMomentum k)) ∧
    (∑ x : T, torusGreen x) = 0 ∧
    Gᵀ = G ∧ G.PosSemidef ∧ A * G = Q ∧ G * A = Q ∧
    (∀ x : T, (A *ᵥ (torusGreen : T → ℝ)) x = (if x = 0 then 1 else 0) - v⁻¹) ∧
    G.trace = v * torusGreen (0 : T) ∧
    (G * G).trace = v * ∑ x : T, torusGreen x ^ 2 ∧
    Pᵀ = P ∧ P.PosSemidef ∧ P * P = P ∧ P.rank = t * w - 1 ∧
    (∑ e, ∑ f, P e f ^ 2) = v - 1 ∧
    (t = w →
      (∀ e, P e e = (1 - v⁻¹) / 2) ∧
      ∀ u : Fin 2 × Bool, torusGreen (reduceSite t w (signedStep u)) =
        torusGreen (0 : T) - (1 - v⁻¹) / 4)

/-- Identities needed before extracting the shape-dependent logarithm, L2553–L2558.
Here `F` is the square of the Green row averaged over the torus. -/
def TorusGreenSquares.Stmt : Prop :=
  ∀ (s : ℕ) [NeZero s], 3 ≤ s →
    let T := Site s s
    let v : ℝ := (s : ℝ) ^ 2
    let g : T → ℝ := torusGreen
    let F := v⁻¹ * ∑ x, g x ^ 2
    let r := (1 - v⁻¹) / 2
    let P := greenEnergy (reduceSite s s) g
    let D := siteGradient s s
    P 0 = r ^ 2 ∧
    (∑ x, g x * P x) = g 0 ^ 2 - F ∧
    (∀ x : T, ((Dᵀ * D) *ᵥ (fun y => g y ^ 2)) x =
      2 * g x * ((if x = 0 then 1 else 0) - v⁻¹) - P x) ∧
    (∑ x : T, (((Dᵀ * D) *ᵥ (fun y => g y ^ 2)) x) ^ 2) =
      4 * (1 - v⁻¹) * g 0 ^ 2 - 4 * g 0 * r ^ 2 + ∑ x, P x ^ 2

/-- The Fourier projection from side twice as large gives the smaller Green row by
summing the four lifts. The representatives can be chosen arbitrarily. -/
def TorusGreenDoubling.Stmt : Prop :=
  ∀ (s : ℕ) [NeZero s] [NeZero (2 * s)], 3 ≤ s → ∀ x : Lattice,
    torusGreen (reduceSite s s x) =
      ∑ u : Fin 2 → Fin 2, torusGreen (reduceSite (2 * s) (2 * s)
        (x + fun i => (s : ℤ) * ((u i : ℕ) : ℤ)))

/-- The square constant is universal. `LatticeLogSum.Stmt` gives the diagonal logarithm,
and `RectangularLatticeLogSum.Stmt` gives the rectangular bound used in L3164–L3166.
The square Green row average is bounded by Parseval and the inverse fourth-power
sum in L2580–L2584. The rectangular constant depends only on the aspect bound. -/
def TorusGreenDiagonal.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ (s : ℕ) [NeZero s], 3 ≤ s →
      |torusGreen (0 : Site s s) - Real.log s / (2 * Real.pi)| ≤ C ∧
      ((s : ℝ) ^ 2)⁻¹ * (∑ x : Site s s, torusGreen x ^ 2) ≤ C) ∧
    ∀ R : ℝ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
      ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
        (t : ℝ) ≤ R * w → (w : ℝ) ≤ R * t →
        torusGreen (0 : Site t w) ≤ K * Real.log (2 * (min t w : ℕ))

end SigmaModel.Bg
