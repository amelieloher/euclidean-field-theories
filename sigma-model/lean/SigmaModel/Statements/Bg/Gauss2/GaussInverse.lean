module

public import Mathlib.MeasureTheory.Measure.Tilted
public import SigmaModel.Statements.Bg.Gauss2.Basic

/-!
# b.gauss-inverse

`e.spin.flow` needs the weak divergence, a pointwise kernel bound and the remainder
at arbitrary finite order (L3302–3314, L3345–3356). `l.spin.errors/i` tests the same
field with a weighted affine envelope on the derivatives (L3569–3591).
The auxiliary Gaussian supplies the positive covariance at L3297–3302.
L3306 and L3326–3328 give bounded W and bounded first derivatives; L3312 and L3574
supply the derivative envelopes. This is the angle-integral alternative in s89.
-/

@[expose] public section

open MeasureTheory Finset

open scoped Matrix

namespace SigmaModel.Bg

noncomputable section

/-- Bounded continuously differentiable tests with bounded derivative. -/
def IsGaussianWeakTest {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ ∃ A B : ℝ, ∀ z, |φ z| ≤ A ∧ ‖fderiv ℝ φ z‖ ≤ B

/-- The scalar angle operator in weak form. The standard covariance proof is
used. K is explicit in the covariance
diagonals, so no uniform bound on the coordinate count is implicit. -/
def GaussianWeakInverse.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (f : (ι → ℝ) → ℝ) (A : ℝ), P.PosDef → 0 ≤ A →
    Measurable f → (∀ z, |f z| ≤ A) →
    let μ := gaussianCoords m P
    let u := gaussianG0 P m f
    Integrable f μ ∧ Measurable u ∧
    (∀ z i, |u z i| ≤ A * (Real.pi / 2) * Real.sqrt (P i i)) ∧
    ∀ φ, IsGaussianWeakTest φ →
      let l := fun z => ∑ i, coordDeriv i φ z * u z i
      let r := fun z => (f z - ∫ y, f y ∂μ) * φ z
      Integrable l μ ∧ Integrable r μ ∧ (∫ z, l z ∂μ) = ∫ z, r z ∂μ

/-- Finite Neumann inverse for the normalized tilt. K is a sum of the individual
first absolute noise moment bounds times the score bounds B. No contraction premise
is needed at finite order. In L3306 the score is small, permitting arbitrarily high
accuracy by increasing J. -/
def GaussianNeumannInverse.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (W f : (ι → ℝ) → ℝ) (A D : ℝ) (B : ι → ℝ) (J : ℕ),
    P.PosDef → 0 ≤ A → 0 ≤ D → (∀ i, 0 ≤ B i) →
    ContDiff ℝ 1 W → (∀ z, |W z| ≤ D) → (∀ z i, |coordDeriv i W z| ≤ B i) →
    Measurable f → (∀ z, |f z| ≤ A) →
    let μ := (gaussianCoords m P).tilted (fun z => -W z)
    let G := gaussianG0 P m
    let T := fun h z => -(∑ i, coordDeriv i W z * G h z i)
    let u := fun z i => ∑ h ∈ range (J + 1), G (T^[h] f) z i
    let ε := T^[J + 1] f
    let K := ∑ i, B i * (Real.pi / 2) * Real.sqrt (P i i)
    IsProbabilityMeasure μ ∧ Measurable u ∧ Integrable f μ ∧ Integrable ε μ ∧
    (∀ z, |ε z| ≤ A * K ^ (J + 1)) ∧
    (∀ z i, |u z i - G f z i| ≤
      A * (Real.pi / 2) * Real.sqrt (P i i) * (∑ h ∈ range J, K ^ (h + 1))) ∧
    ∀ φ, IsGaussianWeakTest φ →
      let l := fun z => ∑ i, coordDeriv i φ z * u z i
      let r := fun z => ((f z - ∫ y, f y ∂μ) - (ε z - ∫ y, ε y ∂μ)) * φ z
      Integrable l μ ∧ Integrable r μ ∧ (∫ z, l z ∂μ) = ∫ z, r z ∂μ

/-- The leading field with a coordinatewise derivative envelope. At L3312 take B = 0.
At L3574 the nonnegative matrix B records the coefficients multiplying |z_v|.
The interpolated field costs the explicit mean, initial displacement, and noise scale;
the covariance entries give the decay before summing over the differentiated labels. -/
def GaussianInverseEnvelope.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (f : (ι → ℝ) → ℝ) (a : ι → ℝ) (B : Matrix ι ι ℝ),
    P.PosDef → ContDiff ℝ 1 f → (∀ i, 0 ≤ a i) → (∀ i j, 0 ≤ B i j) →
    (∀ z i, |coordDeriv i f z| ≤ a i + ∑ j, B i j * |z j|) →
    ∀ z i, |gaussianG0 P m f z i| ≤
      ∑ j, |P i j| * (a j + ∑ v, B j v *
        (|m v| + |z v - m v| + Real.sqrt (P v v)))

end

/-- Derivatives and size of every term of the finite Neumann series. `a` bounds the first
derivatives of the source, `B` the score, `H i j` the second derivative of `W` in the directions
`i, j`. The matrix `N` is local when `H` and `P` are, so the sum over `h ≤ J` has the decay of L3312.
The first term is the bound with `h = 0`. Used at L3312, L3368, L3700 and L5210. -/
def GaussianNeumannEnvelope.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (W f : (ι → ℝ) → ℝ) (a B : ι → ℝ) (H : Matrix ι ι ℝ),
    P.PosDef → ContDiff ℝ 2 W → ContDiff ℝ 1 f →
    (∀ z i, |coordDeriv i W z| ≤ B i) →
    (∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ H i j) →
    (∀ z j, |coordDeriv j f z| ≤ a j) →
    let G := gaussianG0 P m
    let T := fun h z => -(∑ i, coordDeriv i W z * G h z i)
    let N : Matrix ι ι ℝ := fun j k =>
      (∑ i, H i j * |P i k|) + if j = k then ∑ i, B i * Real.sqrt (P i i) else 0
    ∀ h : ℕ, ContDiff ℝ 1 (T^[h] f) ∧
      (∀ z j, |coordDeriv j (T^[h] f) z| ≤ ((N ^ h) *ᵥ a) j) ∧
      ∀ z i, |G (T^[h] f) z i| ≤ ∑ j, |P i j| * ((N ^ h) *ᵥ a) j

/-- The field of the finite series is jointly measurable in the coordinates and a parameter η (the
output spins). `dW η z i` is the score. The divergence is used in the joint law at L3317, L3597, L5223. -/
def GaussianNeumannMeasurable.Stmt : Prop :=
  ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (m : Ω → ι → ℝ) (f : Ω → (ι → ℝ) → ℝ) (dW : Ω → (ι → ℝ) → ι → ℝ),
    Measurable m → Measurable (Function.uncurry f) → Measurable (Function.uncurry dW) →
    let G := fun η => gaussianG0 P (m η)
    let T := fun η h z => -(∑ i, dW η z i * G η h z i)
    ∀ h : ℕ, Measurable (fun p : Ω × (ι → ℝ) => (T p.1)^[h] (f p.1) p.2) ∧
      Measurable (fun p : Ω × (ι → ℝ) => G p.1 ((T p.1)^[h] (f p.1)) p.2)

end SigmaModel.Bg
