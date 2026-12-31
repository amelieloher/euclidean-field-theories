module

public import Mathlib.Analysis.Matrix.Normed
public import SigmaModel.Statements.Lift.Gaussian
public import SigmaModel.Defs.Obs.Torus

/-!
# Uniform estimates on the angle operators

u.s1011.gauss-bounds, L3950–L3979; the angle form is used in e.lift.velocity
(L4036–L4042) and in Section 11 (L4474–L4478). The Gaussian moments come from
`Bg.GaussianPolynomialMoment`, `Bg.GaussianCoordinateTail` and the spectral endpoints.
Polynomial growth permits
differentiation under the integral.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
namespace SigmaModel

universe u v

/-- Scaled derivative bound through order r on the indicated chart domain. -/
def LiftJetLe {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (S : Set E) (C : ℝ) (f : E → F) : Prop :=
  ContDiffOn ℝ r f S ∧ ∀ j ≤ r, ∀ z ∈ S, ‖iteratedFDeriv ℝ j f z‖ ≤ C

/-- u.s1011.gauss-bounds, weighted covariance and spectral error (L3950–L3956,
L3975–L3979). Input: `Bg.InverseSqrtMatrixError`, `Bg.InverseSqrtWeighted`
and weighted kernel multiplication. The polynomial is finite in the distance of d. -/
def LiftGaussianCovBounds.Stmt : Prop :=
  ∀ (c C a B V : ℝ), 0 < c → c ≤ C → 0 < a → 0 < B → 0 < V →
    ∃ (a' K ε : ℝ), 0 < a' ∧ 0 < K ∧ 0 < ε ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → I → ℝ) (H : Matrix I I ℝ),
      (∀ i j, 0 ≤ d i j ∧ d i j = d j i) → (∀ i, d i i = 0) →
      (∀ i j k, d i k ≤ d i j + d j k) →
      (∀ (i : I) (r : ℕ), (Nat.card {j : I // d i j ≤ (r : ℝ)} : ℝ) ≤ V * (1 + r) ^ 2) →
      Bg.MatrixInSpectralInterval c C H → KernelLe d a H B B →
      ∀ s : ℝ, 1 ≤ s →
        let P := liftGaussianCov s C H
        P.PosDef ∧ KernelLe d a' P K K ∧
        ∀ i j, |(H * P - 1) i j| ≤ K * Real.exp (-ε * s ^ 2)

/-- u.s1011.gauss-bounds, scalar localization of the angle integral (L3967–L3979).
It transfers a small jet bound from a larger chart box. Global growth controls the
discarded Gaussian tails. This estimate also applies componentwise to `gaussianG1`. -/
def LiftGaussianWindow.Stmt : Prop :=
  ∀ (C B : ℝ) (D A d r : ℕ) (u v : ℝ), 0 < C → 0 < B → 45 < u → u < v →
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∃ s₀ : ℝ, 1 < s₀ ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (s η : ℝ)
      (P : Matrix I I ℝ) (m : I → ℝ) (f : (I → ℝ) → ℝ),
      s₀ ≤ s → 0 ≤ η → P.PosDef → (∀ i, P i i ≤ C) →
      (Fintype.card I : ℝ) ≤ B * s ^ D → ‖m‖ ≤ B * s ^ 45 →
      Bg.HasPolynomialJets f →
      (∀ k ≤ r, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B * Real.exp (A * s) * (1 + ‖z‖) ^ d) →
      LiftJetLe r {z | ‖z‖ ≤ s ^ v} η f →
      ∀ i, LiftJetLe r {z | ‖z‖ ≤ s ^ u}
        (K * η + K * Real.exp (-δ * s ^ 2)) (fun z => Bg.gaussianG0 P m f z i)

/-- u.s1011.gauss-bounds, comparison in two sets of smooth Gaussian data (L3958–L3967).
Here w is an output parameter. The bound allows polynomial-in-s derivatives of both
means and covariances and retains the small factor η of their difference.
`Bg.GaussianAngleDerivative` and positive lower covariance bounds justify
the parameter derivatives.
For the `outputAt` parameterization, precompose with a smooth radial clip that is
identity on a neighbourhood of the comparison box. This preserves the jets there. -/
def LiftGaussianCompare.Stmt : Prop :=
  ∀ (c C B : ℝ) (D d r : ℕ) (u v : ℝ), 0 < c → c ≤ C → 0 < B → 0 < u → 0 < v →
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] (s η : ℝ),
      1 < s → 0 ≤ η → (Fintype.card I : ℝ) ≤ B * s ^ D →
      ∀ (P Q : (Y → ℝ) → Matrix I I ℝ) (m m' : (Y → ℝ) → I → ℝ)
        (f : ((Y → ℝ) × (I → ℝ)) → ℝ),
        let W := {w : Y → ℝ | ‖w‖ ≤ s ^ v}
        let U := {p : (Y → ℝ) × (I → ℝ) | p.1 ∈ W ∧ ‖p.2‖ ≤ s ^ u}
        (∀ w ∈ W, Bg.MatrixInSpectralInterval c C (P w) ∧
          Bg.MatrixInSpectralInterval c C (Q w)) →
        ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ m → ContDiff ℝ ∞ m' →
        LiftJetLe r W (B * s ^ d) P → LiftJetLe r W (B * s ^ d) Q →
        LiftJetLe r W (B * s ^ d) m → LiftJetLe r W (B * s ^ d) m' →
        LiftJetLe r W (η * B * s ^ d) (P - Q) →
        LiftJetLe r W (η * B * s ^ d) (m - m') →
        ContDiff ℝ ∞ f →
        (∀ k ≤ r + 1, ∀ w ∈ W, ∀ z,
          ‖iteratedFDeriv ℝ k f (w, z)‖ ≤ B * s ^ d * (1 + ‖z‖) ^ d) →
        ∀ i, LiftJetLe r U (K * η * s ^ e) (fun p =>
          Bg.gaussianG0 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i -
          Bg.gaussianG0 (Q p.1) (m' p.1) (fun z => f (p.1, z)) p.2 i)

/-- u.s1011.gauss-bounds, vector localization (L3973–L3979, L4474–L4477).
The two wedge terms use the same scalar Gaussian bounds with the extra cosine weight. -/
def LiftGaussianVectorWindow.Stmt : Prop :=
  ∀ (C B : ℝ) (D A d r : ℕ) (u v : ℝ), 0 < C → 0 < B → 45 < u → u < v →
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∃ s₀ : ℝ, 1 < s₀ ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (s η : ℝ)
      (P : Matrix I I ℝ) (m : I → ℝ) (f : (I → ℝ) → I → ℝ),
      s₀ ≤ s → 0 ≤ η → P.PosDef → (∀ i, P i i ≤ C) →
      (Fintype.card I : ℝ) ≤ B * s ^ D → ‖m‖ ≤ B * s ^ 45 →
      (∀ j, Bg.HasPolynomialJets (fun z => f z j)) →
      (∀ j k, k ≤ r → ∀ z,
        ‖iteratedFDeriv ℝ k (fun z => f z j) z‖ ≤ B * Real.exp (A * s) * (1 + ‖z‖) ^ d) →
      (∀ j, LiftJetLe r {z | ‖z‖ ≤ s ^ v} η (fun z => f z j)) →
      ∀ i j, LiftJetLe r {z | ‖z‖ ≤ s ^ u}
        (K * η + K * Real.exp (-δ * s ^ 2)) (fun z => Bg.gaussianG1 P m f z i j)

/-- u.s1011.gauss-bounds, comparison for the wedge output (L3958–L3967,
L4478). The angle weight is bounded, and both Gaussian terms have the same
positive covariance bounds.
For the `outputAt` parameterization, precompose with a smooth radial clip that is
identity on a neighbourhood of the comparison box. This preserves the jets there. -/
def LiftGaussianVectorCompare.Stmt : Prop :=
  ∀ (c C B : ℝ) (D d r : ℕ) (u v : ℝ), 0 < c → c ≤ C → 0 < B → 0 < u → 0 < v →
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] (s η : ℝ),
      1 < s → 0 ≤ η → (Fintype.card I : ℝ) ≤ B * s ^ D →
      ∀ (P Q : (Y → ℝ) → Matrix I I ℝ) (m m' : (Y → ℝ) → I → ℝ)
        (f : ((Y → ℝ) × (I → ℝ)) → I → ℝ),
        let W := {w : Y → ℝ | ‖w‖ ≤ s ^ v}
        let U := {p : (Y → ℝ) × (I → ℝ) | p.1 ∈ W ∧ ‖p.2‖ ≤ s ^ u}
        (∀ w ∈ W, Bg.MatrixInSpectralInterval c C (P w) ∧
          Bg.MatrixInSpectralInterval c C (Q w)) →
        ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ m → ContDiff ℝ ∞ m' →
        LiftJetLe r W (B * s ^ d) P → LiftJetLe r W (B * s ^ d) Q →
        LiftJetLe r W (B * s ^ d) m → LiftJetLe r W (B * s ^ d) m' →
        LiftJetLe r W (η * B * s ^ d) (P - Q) →
        LiftJetLe r W (η * B * s ^ d) (m - m') →
        ContDiff ℝ ∞ f →
        (∀ j k, k ≤ r + 1 → ∀ w ∈ W, ∀ z,
          ‖iteratedFDeriv ℝ k (fun p => f p j) (w, z)‖ ≤ B * s ^ d * (1 + ‖z‖) ^ d) →
        ∀ i j, LiftJetLe r U (K * η * s ^ e) (fun p =>
          Bg.gaussianG1 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i j -
          Bg.gaussianG1 (Q p.1) (m' p.1) (fun z => f (p.1, z)) p.2 i j)

end SigmaModel


