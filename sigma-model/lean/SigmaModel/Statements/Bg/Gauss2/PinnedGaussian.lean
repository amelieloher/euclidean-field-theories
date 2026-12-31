module

public import SigmaModel.Statements.Bg.Gauss.GaussianAlgebra
public import SigmaModel.Statements.Bg.Gauss2.Basic
public import SigmaModel.Statements.Bg.Kernels.TorusFourier

/-!
# b.pinned-gaussian

`e.loc.pin/upper` uses the pinned covariance, its variance and trace (L3159–3168).
`e.loc.pin/lower` uses the cofactor and Gaussian normalization (L3170–3179).
`e.loc.bulk/lower` integrates the translation coordinate separately (L3187–3198).
The kernel and Fourier hypotheses are supplied by L795–798, L804–820 and L3134–3136.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix

namespace SigmaModel.Bg

noncomputable section

/-- The principal minor on free sites, for any specified pin. -/
def pinnedMatrix {ι : Type*} (K : Matrix ι ι ℝ) (o : ι) :
    Matrix {x : ι // x ≠ o} {x : ι // x ≠ o} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- Positivity after deletion, the cofactor, and the full covariance as differences
of the inverse on the zero-mean hyperplane. The caller supplies the constant kernel
from ellipticity and zero row sums. The determinant uses `GaussianPinnedDet`.
K plus the orthogonal projection onto constants has determinant det' K. -/
def PinnedGaussianKernel.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (o : ι),
    K.PosSemidef → (∀ i, ∑ j, K i j = 0) →
    (∀ u : ι → ℝ, K *ᵥ u = 0 → ∃ c : ℝ, u = fun _ => c) →
    let a := (Fintype.card ι : ℝ)
    let J : Matrix ι ι ℝ := fun _ _ => a⁻¹
    let G := (K + J)⁻¹ - J
    let A := pinnedMatrix K o
    A.PosDef ∧ (K + J).PosDef ∧ A.det = (K + J).det / a ∧
      ∀ x y : {x : ι // x ≠ o},
        A⁻¹ x y = G x y - G x o - G o y + G o o

/-- The pin-dependent variance and the trace bound on d copies. The Fourier diagonalization
of K on the current rectangular torus comes from the convolution multiplier and L3134–3136.
This includes periods one and provides the exact factor four for L3166. -/
def PinnedGaussianFourier.Stmt : Prop :=
  ∀ (t w : ℕ) [NeZero t] [NeZero w] (K : Matrix (Site t w) (Site t w) ℝ)
    (o : Site t w) (symbol : Site t w → ℝ),
    K.PosSemidef → symbol 0 = 0 → (∀ k ≠ 0, 0 < symbol k) →
    (∀ k x, ∑ y, (K x y : ℂ) * rectWave k y = (symbol k : ℂ) * rectWave k x) →
    let a := (Fintype.card (Site t w) : ℝ)
    let A := pinnedMatrix K o
    let S := A⁻¹
    let V := 4 / a * ∑ k ∈ univ.erase 0, (symbol k)⁻¹
    A.PosDef ∧ A.det = (∏ k ∈ univ.erase 0, symbol k) / a ∧
    (∀ x : {x : Site t w // x ≠ o},
      S x x = a⁻¹ * (∑ k ∈ univ.erase 0, ‖rectWave k x - rectWave k o‖ ^ 2 / symbol k)
      ∧ S x x ≤ V) ∧
    ∀ d : ℕ, (d : ℝ) * S.trace ≤ (d : ℝ) * (a - 1) * V

/-- Normalizing integral of d independent pinned coordinates. This is a specialization
of `GaussianQuadraticIntegral`, with positive precision supplied by `PinnedGaussianKernel`.
The Balaban change of variables is an additional reference, `balaban-lean` (Apache-2.0,
`LICENSE`), `Balaban/Green/GaussianChangeGeneral.lean:lintegral_pd_gaussian_change`. -/
def PinnedGaussianIntegral.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (o : ι) (d : ℕ),
    let A := pinnedMatrix K o
    A.PosDef →
    let f := fun z : ({x : ι // x ≠ o} × Fin d) → ℝ =>
      Real.exp (-(∑ j : Fin d,
        (fun x => z (x, j)) ⬝ᵥ (A *ᵥ fun x => z (x, j))) / 2)
    Integrable f ∧
      (∫ z, f z) = (2 * Real.pi) ^ ((d * (Fintype.card ι - 1) : ℕ) / (2 : ℝ)) *
        A.det ^ (-(d : ℝ) / 2)

/-- Splitting off the translation mode preserves Lebesgue measure and the tangent
energy, as in L3191. The zero row sums come from the kinetic symbol at zero. -/
def PinnedGaussianTranslation.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (o : ι) (d : ℕ),
    K.IsHermitian → (∀ i, ∑ j, K i j = 0) →
    let split := fun z : (ι × Fin d) → ℝ =>
      ((fun j : Fin d => z (o, j)),
       (fun p : {x : ι // x ≠ o} × Fin d => z (p.1, p.2) - z (o, p.2)))
    MeasurePreserving split volume (volume.prod volume) ∧
    ∀ z,
      (∑ j : Fin d, (fun x => z (x, j)) ⬝ᵥ (K *ᵥ fun x => z (x, j))) =
        ∑ j : Fin d, (fun x => (split z).2 (x, j)) ⬝ᵥ
          (pinnedMatrix K o *ᵥ fun x => (split z).2 (x, j))

end

end SigmaModel.Bg
