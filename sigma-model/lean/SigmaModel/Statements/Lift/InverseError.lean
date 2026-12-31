module

public import SigmaModel.Statements.Lift.GaussianBounds

/-!
# Residual of the finite inverse

l.lift.inverse/error, L3919–L3927, L3973–L3982. The series identities of
`LiftScalarSeries` and `LiftVectorSeries` reduce the residual to terms with
a small score, a covariance error, or a localized source. All coordinate integrals
operate on functions smooth with polynomial growth.
-/

@[expose] public section

open scoped ContDiff Matrix Matrix.Norms.Elementwise
namespace SigmaModel

/-- Data of the input box in L3919–L3927. The mean bound uses weighted covariance
bounds; the spectral interval alone gives a Euclidean bound with a volume factor. -/
def LiftInverseData {I : Type} [Fintype I] [DecidableEq I]
    (c C B b : ℝ) (D d : ℕ) (H : Matrix I I ℝ) (linear : I → ℝ)
    (W : (I → ℝ) → ℝ) : Prop :=
  let s := Real.log b
  let P := liftGaussianCov s C H
  Bg.MatrixInSpectralInterval c C H ∧ (Fintype.card I : ℝ) ≤ B * s ^ D ∧
  ‖liftGaussianMean P linear‖ ≤ B * s ^ 45 ∧
  Bg.HasPolynomialJets W ∧
  ∀ i, LiftJetLe 4 Set.univ (B * b⁻¹ * s ^ d) (Bg.coordDeriv i W)

/-- l.lift.inverse/error, scalar part (L3919–L3924 and L3981).
The order comes after the growth data, the evaluation window and the accuracy.
The conclusion controls one input derivative. -/
def LiftInverseScalarError.Stmt : Prop :=
  ∀ (c C B : ℝ) (D d A a : ℕ) (u v M : ℝ),
    0 < c → c ≤ C → 0 < B → 45 < u → u < v → 0 < M →
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (b : ℝ) (H : Matrix I I ℝ) (linear : I → ℝ) (W f : (I → ℝ) → ℝ),
      b₀ ≤ b → LiftInverseData c C B b D d H linear W → Bg.HasPolynomialJets f →
      (∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r f z‖ ≤ B * b ^ A * (1 + ‖z‖) ^ a) →
      let P := liftGaussianCov (Real.log b) C H
      let m := liftGaussianMean P linear
      let score := fun z i => (H *ᵥ z) i + linear i + Bg.coordDeriv i W z
      let S := liftInverseScalar P m W f J
      LiftJetLe 1 {z | ‖z‖ ≤ Real.log b ^ u} (K * b ^ (-M))
        (fun z => f z - Bg.coordDiv score S z - liftInverseMean P m W f J)

/-- l.lift.inverse/error, vector part (L3919–L3927 and L3981).
The scalar c₀ is allowed to vary with the output; each use fixes that output first.
Only the value of the residual is needed for the pushforward to spins. -/
def LiftInverseVectorError.Stmt : Prop :=
  ∀ (c C B : ℝ) (D d A a : ℕ) (u v M : ℝ),
    0 < c → c ≤ C → 0 < B → 45 < u → u < v → 0 < M →
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (b : ℝ) (H : Matrix I I ℝ) (linear : I → ℝ)
      (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ) (c₀ : ℝ),
      b₀ ≤ b → LiftInverseData c C B b D d H linear W →
      (∀ i, Bg.HasPolynomialJets (fun z => F z i)) →
      (∀ i r, r ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ r (fun z' => F z' i) z‖ ≤
        B * b ^ A * (1 + ‖z‖) ^ a) → |c₀| ≤ B * b ^ A →
      let s := Real.log b
      let P := liftGaussianCov s C H
      let m := liftGaussianMean P linear
      let score := fun z i => (H *ᵥ z) i + linear i + Bg.coordDeriv i W z
      (∀ z, ‖z‖ ≤ s ^ v → |Bg.coordDiv score F z - c₀| ≤ b ^ (-M - 1)) →
      ∀ z, ‖z‖ ≤ s ^ u → ∀ i,
        |F z i - Bg.coordDivTwo score (liftInverseVector P m W F J) z i| ≤ K * b ^ (-M)

/-- l.lift.inverse/error, parameter derivative for the scalar use in e.lift.joint,
L3923 and L4052–L4056. The parameter lives in the common output chart. Derivatives
of precision and mean are bounded on the whole coherent box. The source's global
growth bound covers both variables, including the Gaussian tails at fixed output.
For the `outputAt` parameterization, precompose with a smooth radial clip that is
identity on a neighbourhood of the comparison box. This preserves the jets there. -/
def LiftInverseScalarParamError.Stmt : Prop :=
  ∀ (c C B : ℝ) (D d A a : ℕ) (u v M : ℝ),
    0 < c → c ≤ C → 0 < B → 45 < u → u < v → 0 < M →
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
      (b : ℝ) (H : (Y → ℝ) → Matrix I I ℝ) (linear : (Y → ℝ) → I → ℝ)
      (W f : ((Y → ℝ) × (I → ℝ)) → ℝ),
      b₀ ≤ b →
      let s := Real.log b
      let Mbox := {w : Y → ℝ | ‖w‖ ≤ s ^ 45}
      let Zbox := {p : (Y → ℝ) × (I → ℝ) | p.1 ∈ Mbox ∧ ‖p.2‖ ≤ s ^ u}
      let Ww := fun w z => W (w, z)
      let fw := fun w z => f (w, z)
      let Gscore := fun i p => Bg.coordDeriv i (Ww p.1) p.2
      (∀ w ∈ Mbox, LiftInverseData c C B b D d (H w) (linear w) (Ww w)) →
      ContDiff ℝ ∞ H → ContDiff ℝ ∞ linear → ContDiff ℝ ∞ W → ContDiff ℝ ∞ f →
      LiftJetLe 4 Mbox (B * s ^ d) H → LiftJetLe 4 Mbox (B * s ^ d) linear →
      (∀ i, LiftJetLe 4 {p | p.1 ∈ Mbox} (B * b⁻¹ * s ^ d) (Gscore i)) →
      (∀ w ∈ Mbox, Bg.HasPolynomialJets (fw w)) →
      (∀ r ≤ 4, ∀ w ∈ Mbox, ∀ z,
        ‖iteratedFDeriv ℝ r f (w, z)‖ ≤ B * b ^ A * (1 + ‖z‖) ^ a) →
      let P := fun w => liftGaussianCov s C (H w)
      let m := fun w => liftGaussianMean (P w) (linear w)
      let Dscore := fun w z i => (H w *ᵥ z) i + linear w i + Gscore i (w, z)
      let S := fun w => liftInverseScalar (P w) (m w) (Ww w) (fw w) J
      LiftJetLe 1 Zbox (K * b ^ (-M)) (fun p =>
        f p - Bg.coordDiv (Dscore p.1) (S p.1) p.2 -
          liftInverseMean (P p.1) (m p.1) (Ww p.1) (fw p.1) J)

end SigmaModel

