module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# b.gaussian-algebra

p.obs.gaussian/identity and p.obs.gaussian/bounds use orthonormal tangent and radial
frames and positive inverse covariance H (L1107–1114, L1132–1141).
l.obs.trace/variance uses the positive block precision from L779–780, L899–905.
-/

@[expose] public section

open Matrix

namespace SigmaModel.Bg

/-- The four identities supplied by orthonormal frames of complementary subspaces. -/
structure IsGaussianFrame {m t k : Type*}
    [Fintype m] [DecidableEq m] [Fintype t] [DecidableEq t] [Fintype k] [DecidableEq k]
    (O : Matrix t m ℝ) (J : Matrix m k ℝ) : Prop where
  row : O * Oᵀ = 1
  col : Jᵀ * J = 1
  orth : O * J = 0
  total : Oᵀ * O + J * Jᵀ = 1

/-- Inverse of the tangent covariance. -/
def GaussianTangentInverse.Stmt : Prop :=
  ∀ {m t k : Type*}
    [Fintype m] [DecidableEq m] [Fintype t] [DecidableEq t] [Fintype k] [DecidableEq k]
    (O : Matrix t m ℝ) (J : Matrix m k ℝ) (H : Matrix m m ℝ),
    IsGaussianFrame O J → H.PosDef →
    (O * H⁻¹ * Oᵀ)⁻¹ =
      O * H * Oᵀ - O * H * J * (Jᵀ * H * J)⁻¹ * (Jᵀ * H * Oᵀ)

/-- Determinant of the tangent covariance. -/
def GaussianTangentDet.Stmt : Prop :=
  ∀ {m t k : Type*}
    [Fintype m] [DecidableEq m] [Fintype t] [DecidableEq t] [Fintype k] [DecidableEq k]
    (O : Matrix t m ℝ) (J : Matrix m k ℝ) (H : Matrix m m ℝ),
    IsGaussianFrame O J → H.PosDef →
    (O * H⁻¹ * Oᵀ).det = H.det⁻¹ * (Jᵀ * H * J).det

/-- The cancellation in L1137–1141. In p.obs.gaussian/identity, B is D in tangent
coordinates, G is the compressed covariance, and the stationarity equation follows
from the formula for μ in L1114. -/
def GaussianStationarySquare.Stmt : Prop :=
  ∀ {t k : Type*} [Fintype t] [DecidableEq t] [Fintype k]
    (B : Matrix k t ℝ) (P : Matrix t t ℝ) (F : k → ℝ) (μ z : t → ℝ),
    P.IsHermitian → P *ᵥ μ = -(Bᵀ *ᵥ F) →
    let E := P - Bᵀ * B
    let r := B *ᵥ μ + F
    (z - μ) ⬝ᵥ (P *ᵥ (z - μ)) - (B *ᵥ z + F) ⬝ᵥ (B *ᵥ z + F) =
      -(r ⬝ᵥ r) + z ⬝ᵥ (E *ᵥ z) - μ ⬝ᵥ (E *ᵥ μ)

/-- Block square completion at L779–780. The input kinetic matrix K may have a
constant-mode kernel. The observed precision M is positive by p.obs.scalar (L795).
The linear predictor and new precision are the literal formulas of L780. -/
def GaussianBlockSquare.Stmt : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (x : ι → ℝ) (y : κ → ℝ),
    let M := K + Qᵀ * Q
    M.PosDef →
    let P := M⁻¹ * Qᵀ
    let Knext := 1 - Q * P
    let z := x - P *ᵥ y
    let d := y - Q *ᵥ x
    x ⬝ᵥ (K *ᵥ x) + d ⬝ᵥ d = z ⬝ᵥ (M *ᵥ z) + y ⬝ᵥ (Knext *ᵥ y)

/-- Variance decomposition through one observation (L899–905).
l.obs.trace/variance supplies the two Poisson equations on zero-sum vectors,
using that K and Knext preserve constants. M is positive by L795. The equality
holds for any solutions, with no choice of inverse on a constant-mode kernel. -/
def GaussianBlockVariance.Stmt : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (ell x : ι → ℝ) (y : κ → ℝ),
    let M := K + Qᵀ * Q
    M.PosDef →
    let C := M⁻¹
    let P := C * Qᵀ
    K *ᵥ x = ell → (1 - Q * P) *ᵥ y = Pᵀ *ᵥ ell →
    ell ⬝ᵥ x = ell ⬝ᵥ (C *ᵥ ell) + (Pᵀ *ᵥ ell) ⬝ᵥ y

/-- Rank-one determinant formula for the pinned Gaussian in e.loc.pin/upper and
e.loc.pin/lower (L3157–3179). The pinned site o makes the index nonempty. The caller
supplies zero row sums and symmetry from the kinetic matrix. The formula also holds
when the kernel is larger than the constants. -/
def GaussianPinnedDet.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (o : ι) (s : ℝ),
    K.IsHermitian → (∀ i, ∑ j, K i j = 0) →
    let J : Matrix ι ι ℝ := fun _ _ => 1
    let incl : {i : ι // i ≠ o} → ι := Subtype.val
    (K + s • J).det = s * (Fintype.card ι : ℝ) ^ 2 * (K.submatrix incl incl).det

end SigmaModel.Bg
