module

public import Mathlib.RingTheory.Derivation.Basic
public import SigmaModel.Statements.Bg.Gauss2.Basic

/-!
# b.wedge-algebra

`x.s1011.tensors` and `e.lift.series` use the divergence and contraction identities
(L3902–3904, L3939–3948). `x.s1011.wedge` and `u.s1011.wedge-div` use redundant
rotation coefficients, with a half sum and the rotation bracket sign (L4328–4344).
`u.s1011.pin-divergence` uses the divergence of the bracket (L4436–4453).
For the pushforward by a chart (L3904, L4489), Mathlib supplies
`extDeriv_pullback` and `extDerivWithin_pullback`.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SigmaModel.Bg

/-- Labelled derivations with the rotation bracket convention of L4337.
L4337 supplies the commutator, and coordinate derivatives have zero bracket constants. -/
structure CoefficientFrame (A : Type*) [CommRing A] [Algebra ℝ A]
    (ι : Type*) [Fintype ι] where
  R : ι → Derivation ℝ A A
  c : ι → ι → ι → ℝ
  c_antisymm : ∀ a b l, c a b l = -c b a l
  comm : ∀ a b f, R a (R b f) - R b (R a f) = -∑ l, c a b l • R l f

namespace CoefficientFrame

variable {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]

/-- Differentiation along a field given by its rotation coefficients. -/
def along (F : CoefficientFrame A ι) (X : ι → A) (f : A) : A :=
  ∑ a, X a * F.R a f

/-- Coefficient expression for the bracket of two fields. -/
def bracket (F : CoefficientFrame A ι) (X Y : ι → A) (l : ι) : A :=
  F.along X (Y l) - F.along Y (X l) - ∑ a, ∑ b, F.c a b l • (X a * Y b)

/-- Divergence of a labelled field with the given scores. -/
def div (F : CoefficientFrame A ι) (s X : ι → A) : A :=
  ∑ a, (X a * s a - F.R a (X a))

/-- Exterior derivative of a one-form evaluated on two basis fields. -/
def exterior (F : CoefficientFrame A ι) (ψ : ι → A) (a b : ι) : A :=
  F.R a (ψ b) - F.R b (ψ a) + ∑ l, F.c a b l • ψ l

/-- Divergence of an alternating coefficient array, with one free label. -/
noncomputable def divTwo (F : CoefficientFrame A ι) (s : ι → A) (C : TwoCoeffs ι A) (l : ι) : A :=
  F.div s (fun a => C a l) + (1 / 2 : ℝ) • ∑ a, ∑ b, F.c a b l • C a b

end CoefficientFrame

/-- In coordinates the two-index pushforward agrees with the half-weighted sum
of wedges of columns. L4328–4332 supplies the linear lift B and alternating C. -/
def WedgePushForward.Stmt : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] (B : Matrix κ ι ℝ) (C : Matrix ι ι ℝ),
    (∀ a b, C a b = -C b a) →
    ∀ i j,
      (B * C * Bᵀ) i j = (1 / 2 : ℝ) * ∑ a, ∑ b,
        C a b * wedgeCoeffs (fun l => B l a) (fun l => B l b) i j

/-- The weak rotation identity of L4339–4343. Weighted integration by parts supplies
the score equation on the smooth algebra (L3904, L4334). See
the paper at these lines. -/
def WedgeDivergence.Stmt : Prop :=
  ∀ {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (F : CoefficientFrame A ι) (E : A →ₗ[ℝ] ℝ) (s : ι → A),
    (∀ a f, E (F.R a f) = E (f * s a)) →
    ∀ (C : TwoCoeffs ι A) (ψ : ι → A), (∀ a b, C a b = -C b a) →
      E ((1 / 2 : ℝ) • ∑ a, ∑ b, C a b * F.exterior ψ a b) =
        E (∑ l, F.divTwo s C l * ψ l)

/-- Wedge product rule and divergence of a bracket. In the history at L4436–4448
the reference product area is invariant along each basis rotation, so the score
is the derivative of the joint action D along that rotation. -/
def WedgeBracket.Stmt : Prop :=
  ∀ {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (F : CoefficientFrame A ι) (X Y : ι → A) (D : A),
    let s := fun a => F.R a D
    (∀ l, F.divTwo s (wedgeCoeffs X Y) l =
      F.div s X * Y l - F.div s Y * X l - F.bracket X Y l) ∧
    F.div s (F.bracket X Y) = F.along X (F.div s Y) - F.along Y (F.div s X)

/-- The degree-two identities with potential D and perturbation W. In L3902–3904
the derivations are coordinate derivatives, and W is smooth with symmetric Hessian.
The frame commutator encodes the corresponding identities for rotation coefficients. -/
def WedgeContraction.Stmt : Prop :=
  ∀ {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (F : CoefficientFrame A ι) (D W : A) (C : TwoCoeffs ι A), (∀ a b, C a b = -C b a) →
    let s := fun a => F.R a D
    let E₁ := fun (X : ι → A) => ∑ a, F.R a W * X a
    let E₂ := fun b => E₁ (fun a => C a b)
    F.div s (F.divTwo s C) = 0 ∧
      E₁ E₂ = 0 ∧ F.div s E₂ = -E₁ (F.divTwo s C)

/-- Finite series identity at L3944–3948 with the score discrepancy ε from the
angle version.
The exact version sets ε = 0. -/
def WedgeSeries.Stmt : Prop :=
  ∀ {A : Type*} [Ring A] (δ G E proj ε : A),
    δ * G + G * δ = 1 - proj - ε → δ * E = -(E * δ) → E * E = 0 → E * proj = 0 →
    ∀ J : ℕ,
      let T := -(E * G)
      let S := ∑ h ∈ range (J + 1), T ^ h
      let R := ∑ h ∈ range J, ∑ i ∈ range (h + 1), T ^ i * (E * ε) * T ^ (h - i)
      1 - (δ + E) * (G * S) =
        T ^ (J + 1) + proj * S + G * S * (δ + E) - G * T ^ J * E + (ε * S - G * R)

/-- The same identity on a source in degree zero or one. Only its Neumann iterates
need the homotopy relation. This lets L3946 use the scalar and vector homotopies
without an inverse in any higher degree. Multiplication of endomorphisms is composition. -/
def WedgeSeriesOnSource.Stmt : Prop :=
  ∀ {M : Type*} [AddCommGroup M] (δ G E proj ε : AddMonoid.End M)
    (J : ℕ) (f : M),
    δ * E = -(E * δ) → E * E = 0 → E * proj = 0 →
    let T := -(E * G)
    let S := ∑ h ∈ range (J + 1), T ^ h
    let R := ∑ h ∈ range J, ∑ i ∈ range (h + 1), T ^ i * (E * ε) * T ^ (h - i)
    (∀ h ≤ J, (δ * G + G * δ) ((T ^ h) f) = (1 - proj - ε) ((T ^ h) f)) →
    f - ((δ + E) * (G * S)) f =
      (T ^ (J + 1) + proj * S + G * S * (δ + E) - G * T ^ J * E + (ε * S - G * R)) f

/-- The coefficients of a one-form in a chart, and on linear fields. `η` is an ambient one-form. The left
sides are the arrays `exterior` of `CoefficientFrame`, with zero bracket constants in a chart and with the
matrix commutator for rotations. With `WedgeDivergence` on both sides this is the pushforward of the
divergence of a two-vector at L3904 and L4489. -/
def OneFormCoefficients.Stmt : Prop :=
  ∀ {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E → E →L[ℝ] ℝ),
    let dη := fun x a b => fderiv ℝ η x a b - fderiv ℝ η x b a
    (∀ (q : V → E) (z a b : V), ContDiffAt ℝ 2 q z → DifferentiableAt ℝ η (q z) →
      let ψ := fun (v y : V) => η (q y) (fderiv ℝ q y v)
      fderiv ℝ (ψ b) z a - fderiv ℝ (ψ a) z b = dη (q z) (fderiv ℝ q z a) (fderiv ℝ q z b)) ∧
    ∀ (A B : E →L[ℝ] E) (x : E), DifferentiableAt ℝ η x →
      fderiv ℝ (fun y => η y (B y)) x (A x) - fderiv ℝ (fun y => η y (A y)) x (B x) +
        η x ((A * B - B * A) x) = dη x (A x) (B x)

end SigmaModel.Bg
