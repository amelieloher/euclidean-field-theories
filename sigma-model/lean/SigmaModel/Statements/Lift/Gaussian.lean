module

public import SigmaModel.Defs.Lift.Gaussian
public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra

/-!
# The angle homotopy and the finite-series identities

e.lift.gauss (L3906–L3913), e.lift.series (L3933–L3948).
Input: `Bg.GaussianHomotopyScalar`, `Bg.GaussianHomotopyVector`,
`Bg.HasPolynomialJetsAlgebra`, `Bg.WedgeContraction`, and `Bg.WedgeSeriesOnSource`.
Polynomial growth justifies the Gaussian integrals at each step.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel

/-- e.lift.gauss, L3906–L3913. The polynomial covariance is positive and depends only
on the precision, including in the normal coordinates. The angle operators are the
shared operators of `Bg.GaussianHomotopyScalar` and `Bg.GaussianHomotopyVector`. -/
def LiftGaussian.Stmt : Prop :=
  ∀ (c C : ℝ), 0 < c → c ≤ C →
    ∀ {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℝ) (s : ℝ),
      Bg.MatrixInSpectralInterval c C H → (liftGaussianCov s C H).PosDef ∧
      ∀ (m z : I → ℝ) (a : ℝ) (v : I → ℝ),
        Bg.gaussianG0 (liftGaussianCov s C H) m (fun _ => a) z = 0 ∧
        ∀ i j, Bg.gaussianG1 (liftGaussianCov s C H) m (fun _ => v) z i j = 0

/-- e.lift.series, scalar source (L3944–L3948). With the polynomial covariance, the
difference between the exact and approximate scores contributes one contraction. -/
def LiftScalarSeries.Stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    (P H : Matrix I I ℝ) (m linear : I → ℝ) (W f : (I → ℝ) → ℝ) (J : ℕ),
    P.PosDef → Bg.HasPolynomialJets W → Bg.HasPolynomialJets f →
    let d := fun z => H *ᵥ z + linear
    let s := fun z i => d z i + Bg.coordDeriv i W z
    let T := spinInverseStep P m W
    let u := liftInverseScalar P m W f J
    (∀ i, Bg.HasPolynomialJets (fun z => u z i)) ∧
    (∀ h, Integrable (T^[h] f) (Bg.gaussianCoords m P)) ∧
    ∀ z, f z - Bg.coordDiv s u z =
      (T^[J + 1] f) z + liftInverseMean P m W f J -
      ∑ i, (d z i - Bg.gaussianScore m P z i) * u z i

/-- e.lift.series, vector source (L3933–L3948), with the covariance discrepancy.
`E` uses the score of W. The two terms involving `ε` come from replacing the
exact covariance by a polynomial. The divergence is on the first tensor index. -/
def LiftVectorSeries.Stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    (P H : Matrix I I ℝ) (m linear : I → ℝ)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ) (J : ℕ),
    P.PosDef → H.IsHermitian → Bg.HasPolynomialJets W →
    (∀ i, Bg.HasPolynomialJets (fun z => F z i)) →
    let d := fun z => H *ᵥ z + linear
    let s := fun z i => d z i + Bg.coordDeriv i W z
    let E := fun (G : (I → ℝ) → I → ℝ) z => ∑ i, Bg.coordDeriv i W z * G z i
    let ε := fun (G : (I → ℝ) → I → ℝ) z j =>
      -(∑ i, (d z i - Bg.gaussianScore m P z i) * Bg.gaussianG1 P m G z i j) -
      Bg.gaussianG0 P m (fun y => ∑ i, (d y i - Bg.gaussianScore m P y i) * G y i) z j
    let T₀ := spinInverseStep P m W
    let T₁ := liftInverseVectorStep P m W
    let r := fun z => ∑ h ∈ Finset.range J, ∑ k ∈ Finset.range (h + 1),
      (T₀^[k] (E (ε (T₁^[h - k] F)))) z
    let U := liftInverseVector P m W F J
    (∀ i j, Bg.HasPolynomialJets (fun z => U z i j)) ∧
    ∀ z j, F z j - Bg.coordDivTwo s U z j =
      (T₁^[J + 1] F) z j + liftInverseScalar P m W (Bg.coordDiv s F) J z j -
      Bg.gaussianG0 P m (T₀^[J] (E F)) z j +
      (∑ h ∈ Finset.range (J + 1), ε (T₁^[h] F) z j) - Bg.gaussianG0 P m r z j

end SigmaModel
