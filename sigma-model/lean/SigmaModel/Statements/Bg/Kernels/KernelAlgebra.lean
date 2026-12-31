module

public import SigmaModel.Statements.Bg.Kernels.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# b.kernel-algebra

Users include `x.s45.free` (L778–L782), `l.obs.isometry/lift` and `/maps`
(L975–L1011, L6727–L6746), `p.obs.gaussian` (L1129–L1155), and `l.obs.window/covariance`
(L1184–L1199). Each supplies row and column bounds in the common units of its products.
The mixed kernel and walk users include `u.s67.trees` and the torus integrals in s67
(L1942–L1963, L2238–L2242), and the s1011 Gaussian and pin coefficient bounds
(L3950–L3979, L4022–L4042, L4495–L4515). To retain total length, multiply kernels with each
factor already weighted and use rate zero. Finite arrays can use `tsum_fintype` to recover
matrix multiplication. Scalar entries also work with site-and-component indices. For
same-size blocks the coefficient ring can use a submultiplicative matrix norm.
-/

@[expose] public section

namespace SigmaModel.Bg

/-- Multiply two kernels, with explicit row and column bounds and absolute convergence.
For distance weights use the triangle inequality in a common ambient metric space. A diameter
weight can use the same inequality by anchoring both factors at their shared site
(`Metric.diam_union'`). The exponents and all bound constants are inputs. -/
def KernelProduct.Stmt : Prop :=
  ∀ (ι κ η R : Type) [NormedRing R] [CompleteSpace R]
    (d₁ : ι → κ → ℝ) (d₂ : κ → η → ℝ) (d₃ : ι → η → ℝ) (a : ℝ)
    (K : ι → κ → R) (J : κ → η → R) (rK cK rJ cJ : ℝ),
    0 ≤ a → 0 ≤ rK → 0 ≤ cK → 0 ≤ rJ → 0 ≤ cJ →
    (∀ x y, 0 ≤ d₁ x y) → (∀ y z, 0 ≤ d₂ y z) →
    (∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) →
    KernelBound d₁ a K rK cK → KernelBound d₂ a J rJ cJ →
    (∀ x z, Summable (fun y => ‖K x y * J y z‖)) ∧
    KernelBound d₃ a (fun x z => ∑' y, K x y * J y z) (rK * rJ) (cK * cJ)

/-- For a kernel already bounded at rate `a`, discarding entries at cost above `r`
bounds the discarded part at rate `b` by the explicit factor `exp (-(a-b)*r)`.
The input weights are supplied by the same users as for `KernelProduct`. -/
def KernelTruncation.Stmt : Prop :=
  ∀ (ι κ R : Type) [NormedAddCommGroup R] (d : ι → κ → ℝ)
    (a b r rK cK : ℝ) (K : ι → κ → R),
    b ≤ a → KernelBound d a K rK cK →
    KernelBound d b (fun x y => if r < d x y then K x y else 0)
      (Real.exp (-(a - b) * r) * rK) (Real.exp (-(a - b) * r) * cK)

/-- Ranges add under matrix multiplication, as used for the truncations at L1165–L1199
and for the finite-degree approximation in `b.inverse-sqrt-polynomial`.
The radii are inputs and need no comparison across different applications. -/
def KernelProductRange.Stmt : Prop :=
  ∀ (ι κ η R : Type) [Fintype κ] [Semiring R]
    (d₁ : ι → κ → ℝ) (d₂ : κ → η → ℝ) (d₃ : ι → η → ℝ)
    (K : Matrix ι κ R) (J : Matrix κ η R) (r s : ℝ),
    (∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) →
    (∀ x y, r < d₁ x y → K x y = 0) → (∀ y z, s < d₂ y z → J y z = 0) →
    ∀ x z, r + s < d₃ x z → (K * J) x z = 0

/-- The `k * k` bound used by `l.spin.errors/i` at L3569–L3589.
The ball-sum hypothesis is for the polynomial part of the inverse weight at L3349.
The lattice or auxiliary torus volume bound supplies `M`, uniformly in the exponential
rate. The factor depends only on `M` and the polynomial order `j`. -/
def PolynomialExponentialConvolution.Stmt : Prop :=
  ∀ (X : Type) [PseudoMetricSpace X] (α a M : ℝ) (j : ℕ),
    0 ≤ α → 0 ≤ a → 0 ≤ M →
    let P := fun x y : X => ((1 + α * dist x y) ^ j)⁻¹
    let K := fun x y : X => Real.exp (-a * dist x y) * P x y
    (∀ x, Summable (P x) ∧ (∑' y, P x y) ≤ M) →
    ∀ x z, Summable (fun y => K x y * K y z) ∧
      (∑' y, K x y * K y z) ≤ (2 : ℝ) ^ (j + 1) * M * K x z

/-- Convolution of two polynomial kernels of different orders, for L3714, where the order `i` alone
is not summable. The difference of the orders supplies the ball sum `M`. -/
def MixedPolynomialConvolution.Stmt : Prop :=
  ∀ (X : Type) [PseudoMetricSpace X] (α M : ℝ) (i j : ℕ), 0 ≤ α → 0 ≤ M → i ≤ j →
    let P := fun (k : ℕ) (x y : X) => ((1 + α * dist x y) ^ k)⁻¹
    (∀ x, Summable (P (j - i) x) ∧ (∑' y, P (j - i) x y) ≤ M) →
    ∀ x z, Summable (fun y => P i x y * P j y z) ∧ (∑' y, P i x y * P j y z) ≤ M * P i x z

end SigmaModel.Bg
