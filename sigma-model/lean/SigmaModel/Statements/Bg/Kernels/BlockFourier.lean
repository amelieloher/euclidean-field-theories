module

public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# b.torus-fourier, alias formulas

Users are `e.obs.alias` and `p.obs.scalar/symbol` (L804–L836), `p.obs.scalar/pred`
(L849–L861), `l.obs.isometry/lift` (L952–L972), and `l.count.incline` (L6642–L6713).
The block tiling supplies digits for `W` (L804, L6652–L6654). The alias indexing supplies
digits for `Wᵀ` (L804, L6672–L6676). In the axis case both are ordinary residue digits.
The counting normalization is the digit count, equal to `m²` or `ℓ²` in the paper.
No regularity or normalization of the weights is needed for these identities.

The uniform-weight axis case is in the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Fourier/Block.lean`,
`Phi44.Proofs.blockAverageAdjointPlaneWave`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- A finite fundamental digit set, with unique representation as digit plus lattice translate. -/
def IsDigitSet (W : Matrix (Fin 2) (Fin 2) ℤ) (D : Finset Lattice) : Prop :=
  Function.Bijective (fun t : D × Lattice => W *ᵥ t.2 + (t.1 : Lattice))

/-- Nonzero determinant gives finite fundamental digits, and all digit sets have the
same cardinality. L6652–L6654 gives the geometric block as one such choice, while
L6674 uses any set of transpose-lattice digits. The cardinality follows from Mathlib's
`AddSubgroup.index_eq_natAbs_det`; choosing representatives is an existence claim. -/
def GridDigits.Stmt : Prop :=
  ∀ W : Matrix (Fin 2) (Fin 2) ℤ, W.det ≠ 0 →
    (∃ D : Finset Lattice, IsDigitSet W D) ∧
    ∀ D : Finset Lattice, IsDigitSet W D → D.card = W.det.natAbs

/-- Fine momentum over the coarse momentum `p` in the alias indexed by `l`. -/
noncomputable def aliasMomentum (W : Matrix (Fin 2) (Fin 2) ℤ)
    (p : Fin 2 → ℂ) (l : Lattice) : Fin 2 → ℂ :=
  ((Wᵀ.map (fun z : ℤ => (z : ℂ)))⁻¹) *ᵥ
    (fun μ => p μ + (2 * Real.pi : ℝ) * (l μ : ℂ))

/-- Block symbol with the positive wave convention. Analytic adjoints use the negative momentum. -/
noncomputable def blockAmplitude (D : Finset Lattice) (w : D → ℝ)
    (p : Fin 2 → ℂ) : ℂ :=
  ∑ x : D, (w x : ℂ) * latticeWave p x

/-- Block Fourier orthogonality, complex tilted Parseval and the counting adjoint alias formula.
The complex tilt in Parseval is needed for L831–L832. The adjoint identity is evaluated
at a site written as its unique block digit and block position. -/
def BlockFourier.Stmt : Prop :=
  ∀ (W : Matrix (Fin 2) (Fin 2) ℤ) (D A : Finset Lattice),
    W.det ≠ 0 → IsDigitSet W D → IsDigitSet Wᵀ A →
    0 < D.card ∧ D.card = A.card ∧
    ∀ (p : Fin 2 → ℂ),
      let k := aliasMomentum W p
      (∀ (x y : D), (∑ l : A, latticeWave (k l) (x.val - y.val)) =
        if x = y then (D.card : ℂ) else 0) ∧
      ((∀ μ, (p μ).im = 0) → ∀ u : A → ℂ,
        (∑ x : D, ‖∑ l : A, u l * latticeWave (k l) x.val‖ ^ 2) =
          (D.card : ℝ) * ∑ l : A, ‖u l‖ ^ 2) ∧
      (∀ (u : D → ℂ), (∑ l : A, ‖∑ x : D, u x * latticeWave (k l) x.val‖ ^ 2) =
        (D.card : ℝ) * ∑ x : D, ‖u x * latticeWave (k 0) x.val‖ ^ 2) ∧
      ∀ (w : D → ℝ),
        (∀ (l : A) (Y : Lattice),
          (∑ x : D, (w x : ℂ) * latticeWave (k l) (W *ᵥ Y + x.val)) =
            blockAmplitude D w (k l) * latticeWave p Y) ∧
        ∀ (Y : Lattice) (x : D),
          (w x : ℂ) * latticeWave p Y =
            (D.card : ℂ)⁻¹ * ∑ l : A,
              blockAmplitude D w (-k l) * latticeWave (k l) (W *ᵥ Y + x.val)

/-- An alias sum of a periodic function does not depend on the digit set and is periodic in `p`. -/
def AliasReindex.Stmt : Prop :=
  ∀ (W : Matrix (Fin 2) (Fin 2) ℤ) (A A' : Finset Lattice), W.det ≠ 0 →
    IsDigitSet Wᵀ A → IsDigitSet Wᵀ A' → ∀ F : (Fin 2 → ℂ) → ℂ, MomentumPeriodic F →
      ∀ (p : Fin 2 → ℂ) (m : Lattice),
        (∑ l : A, F (aliasMomentum W (fun μ => p μ + (2 * Real.pi : ℝ) * (m μ : ℂ)) l)) =
          ∑ l : A', F (aliasMomentum W p l)

end SigmaModel.Bg
