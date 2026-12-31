module

public import SigmaModel.Statements.Lift.Gaussian

/-!
# Exact locality of the inverse and covariance

l.lift.inverse/local, L3916–L3917 and L3950. `Bg.MatrixPolynomialLocal` restricts
the covariance and the mean to a common patch, and Gaussian marginals give exact
restriction of the angle integral. Polynomial growth gives integrability in the
restricted carrier as well.
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

/-- Coordinates in the radius-R neighbourhood of S. The distance may vanish for different
coordinate directions at the same site. -/
def LiftWithin {I : Type*} (d : I → I → ℝ) (S : Finset I) (R : ℝ) : Set I :=
  {j | ∃ i ∈ S, d i j ≤ R}

/-- The local assumptions about the precision and score that feed the finite inverse. -/
def LiftLocalScore {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (R : ℝ) (H : Matrix I I ℝ) (W : (I → ℝ) → ℝ) : Prop :=
  (∀ i j, R < d i j → H i j = 0) ∧
    ∀ i, DependsOn (Bg.coordDeriv i W) {j | d i j ≤ R}

/-- Embed a patch by setting all coordinates outside it to zero. -/
def liftZeroExtend {I : Type*} [DecidableEq I] (U : Finset I) (z : U → ℝ) (j : I) : ℝ :=
  if hj : j ∈ U then z ⟨j, hj⟩ else 0

/-- l.lift.inverse/local, exact scalar restriction (L3917, L3950).
The patch contains every covariance path and score argument from the original source.
On the polynomial degree and precision range of the parent chart the radius is at most
`s^10` for b large at fixed J. -/
def LiftScalarPatch.Stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (R : ℝ),
    0 ≤ R → (∀ i j, d i j = d j i) → (∀ i, d i i = 0) →
    (∀ i j k, d i k ≤ d i j + d j k) →
    ∀ (S U : Finset I) (s c C : ℝ) (J : ℕ),
      LiftWithin d S (((J : ℝ) + 2) * (2 * (⌈s ^ 2⌉₊ : ℝ) + 1) * R) ⊆ (U : Set I) →
      ∀ (H : Matrix I I ℝ) (linear : I → ℝ) (W f : (I → ℝ) → ℝ),
        0 < c → c ≤ C → Bg.MatrixInSpectralInterval c C H → LiftLocalScore d R H W →
        Bg.HasPolynomialJets W → Bg.HasPolynomialJets f → DependsOn f (S : Set I) →
        let P := liftGaussianCov s C H
        let P' := liftGaussianCov s C (H.submatrix (Subtype.val : U → I) Subtype.val)
        let m := liftGaussianMean P linear
        let m' := liftGaussianMean P' (fun i : U => linear i)
        let u := liftInverseScalar P m W f J
        let u' := liftInverseScalar P' m' (W ∘ liftZeroExtend U) (f ∘ liftZeroExtend U) J
        (∀ z (i : U), u z i = u' (fun j : U => z j) i) ∧
          ∀ z i, i ∉ U → u z i = 0

/-- l.lift.inverse/local, exact vector restriction (L3917, L3950). The initial vector
is supported on S in its label and arguments. On a common patch of two tori both
computations restrict to the same smaller matrix and source. -/
def LiftVectorPatch.Stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (R : ℝ),
    0 ≤ R → (∀ i j, d i j = d j i) → (∀ i, d i i = 0) →
    (∀ i j k, d i k ≤ d i j + d j k) →
    ∀ (S U : Finset I) (s c C : ℝ) (J : ℕ),
      LiftWithin d S (((J : ℝ) + 2) * (2 * (⌈s ^ 2⌉₊ : ℝ) + 1) * R) ⊆ (U : Set I) →
      ∀ (H : Matrix I I ℝ) (linear : I → ℝ) (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ),
        0 < c → c ≤ C → Bg.MatrixInSpectralInterval c C H → LiftLocalScore d R H W →
        Bg.HasPolynomialJets W →
        (∀ i, Bg.HasPolynomialJets (fun z => F z i) ∧ DependsOn (fun z => F z i) (S : Set I)) →
        (∀ z i, i ∉ S → F z i = 0) →
        let P := liftGaussianCov s C H
        let P' := liftGaussianCov s C (H.submatrix (Subtype.val : U → I) Subtype.val)
        let m := liftGaussianMean P linear
        let m' := liftGaussianMean P' (fun i : U => linear i)
        let u := liftInverseVector P m W F J
        let u' := liftInverseVector P' m' (W ∘ liftZeroExtend U)
          (fun z (i : U) => F (liftZeroExtend U z) i) J
        (∀ z (i j : U), u z i j = u' (fun k : U => z k) i j) ∧
          ∀ z i j, i ∉ U ∨ j ∉ U → u z i j = 0

/-- l.lift.inverse/local, orthogonal frame change (L3917, L3950).
Read the coordinate change on one or both indices after the inverse. -/
def LiftInverseFrame.Stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    (P R : Matrix I I ℝ) (m : I → ℝ) (W f : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ),
    P.PosDef → R * Rᵀ = 1 → Rᵀ * R = 1 →
    Bg.HasPolynomialJets W → Bg.HasPolynomialJets f →
    (∀ i, Bg.HasPolynomialJets (fun z => F z i)) →
    ∀ (J : ℕ) (z : I → ℝ),
      let warp := fun x => Rᵀ *ᵥ x
      let P' := R * P * Rᵀ
      let m' := R *ᵥ m
      let F' := fun x => R *ᵥ F (warp x)
      liftInverseScalar P' m' (W ∘ warp) (f ∘ warp) J (R *ᵥ z) =
        R *ᵥ liftInverseScalar P m W f J z ∧
      Matrix.of (liftInverseVector P' m' (W ∘ warp) F' J (R *ᵥ z)) =
        R * Matrix.of (liftInverseVector P m W F J z) * Rᵀ

end SigmaModel
