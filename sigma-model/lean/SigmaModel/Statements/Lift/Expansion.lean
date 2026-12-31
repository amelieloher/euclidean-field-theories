module

public import SigmaModel.Statements.Lift.Chart

/-!
# Polynomial expansions of the local action and correction

e.lift.flat (L3890–L3900), e.lift.velocity (L4022–L4048), and e.lift.joint
(L4050–L4056). Input: the local action of Section 9, the normal equations
`NormalEquations`, and the Gaussian inverse bounds.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel

/-- A weighted sum of absolute monomial coefficients. Weights are assigned to their
argument labels; the power of each weight is the multiplicity of that argument. -/
noncomputable def liftPolyNorm {I : Type*} (w : I → ℝ) (p : MvPolynomial I ℝ) : ℝ :=
  ∑ α ∈ p.support, |p.coeff α| * α.prod fun i e => w i ^ e

namespace LiftStepData

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev InputCoord := LiftChart.Coord ((liftAux L D.strength).Grp 0) n
abbrev OutputCoord := LiftChart.Coord ((liftAux L D.strength).Grp 1) n

/-- The two coordinate arrays in the fixed common frame, output and input in that order. -/
abbrev CommonCoords := (D.OutputCoord → ℝ) × (D.InputCoord → ℝ)

/-- A scaled box of input radius `s^u` and the coherent output radius. -/
def commonBox (u : ℝ) : Set D.CommonCoords :=
  {p | ‖p.1‖ ≤ Real.log D.strength ^ 45 ∧ ‖p.2‖ ≤ Real.log D.strength ^ u}

/-- Polynomial evaluation in the joint coordinates. The variables are ordered input then output. -/
noncomputable def evalCommon (f : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (p : D.CommonCoords) : ℝ := f.eval (Sum.elim p.2 p.1)

/-- Common-frame readout. -/
noncomputable def commonRead (e : Sph n) (p : D.CommonCoords) :
    Config ((liftAux L D.strength).Grp 0) n × Config ((liftAux L D.strength).Grp 1) n :=
  let V := D.chart.outputAt e p.1
  (D.chart.read V (D.chart.commonFrame e V *ᵥ p.2), V)

/-- Weights of polynomial arguments at fine distance from a given output. -/
noncomputable def polyWeight (a : ℝ) (Y : (liftAux L D.strength).Grp 1) :
    D.InputCoord ⊕ D.OutputCoord → ℝ :=
  let X := liftAux L D.strength
  Sum.elim
    (fun x => Real.exp (a * X.liftParentDist D.grid 0 x.1 Y))
    (fun V => Real.exp (a * L * (X.per 1).dist V.1 Y))

end LiftStepData

/-- e.lift.flat, quartic action expansion (L3892–L3900). The additive function of w
cancels by taking the difference to z = 0. The polynomial's variables are ξ and w.
Anchoring the terms supplies the weighted coefficients used in L4042. -/
def LiftFlatAction.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∃ e₀ : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
    ∀ (E : Sph n),
      let X := liftAux L D.strength
      let s := Real.log D.strength
      ∃ U₂ : X.Grp 0 → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ,
      (∀ x, (U₂ x).totalDegree ≤ 4 ∧
        liftPolyNorm (D.polyWeight a (D.chart.parent x)) (U₂ x) ≤ C) ∧
      let Δ := fun p : D.CommonCoords =>
        let v := D.commonRead E p
        let ξ := D.chart.flatCoords E p.1 p.2
        let diff := fun j : D.OutputCoord => p.1 j - ∑ x, D.chart.avg j.1 x * ξ (x, j.2)
        let Kfine := Matrix.of (spinCovCoords n D.fullKinetic)
        D.chart.action v.1 + D.chart.cost v.1 v.2 -
          ((∑ i, ξ i * (Kfine *ᵥ ξ) i) / 2 + (∑ j, diff j ^ 2) / 2) -
          D.strength⁻¹ * ∑ x, D.evalCommon (U₂ x) (p.1, ξ)
      LiftJetLe 5 (D.commonBox 58) (K * D.strength⁻¹ ^ 2 * s ^ e₀)
        (fun p => Δ p - Δ (p.1, 0))

/-- e.lift.velocity, source polynomials (L4028–L4035). The output-only singular
term cancels by the normal equations. This is the scalar source of the inverse. -/
def LiftSourceExpansion.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∃ e₀ : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
    ∀ (E : Sph n) (α : LiftLabel ((liftAux L D.strength).Grp 1) n),
      let s := Real.log D.strength
      ∃ f₀ f₁ : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ,
        f₀.totalDegree ≤ 2 ∧ f₁.totalDegree ≤ 3 ∧
        liftPolyNorm (D.polyWeight a α.1) f₀ + liftPolyNorm (D.polyWeight a α.1) f₁ ≤ C ∧
        LiftJetLe 2 (D.commonBox 58) (K * D.strength⁻¹ * s ^ e₀) (fun p =>
          let V := D.chart.outputAt E p.1
          let z := D.chart.commonFrame E V *ᵥ p.2
          D.uncutSource V α z - D.uncutSource V α 0 -
            D.evalCommon f₀ p - spinNoise D.strength * D.evalCommon f₁ p)

/-- e.lift.velocity, inverse in common coordinates before pushforward (L4036–L4039).
Inputs: `LiftSourceExpansion`, `LiftGaussianCompare`, `LiftGaussianWindow`,
and `Bg.GaussianHomotopyDegree`. The local perturbation contributes at order g². -/
def LiftInverseSourceExpansion.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    ∃ e₀ : ℕ, ∀ (J : ℕ) (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
    D.order = J → D.upper = C → (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (E : Sph n) (α : LiftLabel ((liftAux L D.strength).Grp 1) n),
      let X := liftAux L D.strength
      let s := Real.log D.strength
      let g := spinNoise D.strength
      ∃ P₁ P₂ : D.InputCoord → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ,
        (∀ x, (P₁ x).totalDegree ≤ 1 ∧ (P₂ x).totalDegree ≤ 2) ∧
        (∑ x, Real.exp (a * X.liftParentDist D.grid 0 x.1 α.1) *
          (liftPolyNorm (D.polyWeight a α.1) (P₁ x) +
            liftPolyNorm (D.polyWeight a α.1) (P₂ x))) ≤ B ∧
        ∀ x, LiftJetLe 2 (D.commonBox 55) (K * g ^ 2 * s ^ e₀) (fun p =>
          let V := D.chart.outputAt E p.1
          let R := D.chart.commonFrame E V
          let z := R *ᵥ p.2
          let P := liftGaussianCov s C (D.chart.precision V)
          let m := liftGaussianMean P (D.chart.drift V)
          let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
          (Rᵀ *ᵥ liftInverseScalar P m (D.chart.perturbation V) f J z) x -
            D.evalCommon (P₁ x) p - g * D.evalCommon (P₂ x) p)

/-- e.lift.velocity, correction polynomials (L4022–L4026 and L4036–L4048).
Their weighted absolute sums precede the inverse order.
Input: `LiftInverseSourceExpansion` and the chart differential. The polynomials
apply before any cutoff, as needed at L4418–L4427. -/
def LiftVelocityExpansion.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    ∃ e₀ : ℕ, ∀ (J : ℕ) (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
    D.order = J → D.upper = C → (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (E : Sph n) (α : LiftLabel ((liftAux L D.strength).Grp 1) n),
      let X := liftAux L D.strength
      let s := Real.log D.strength
      let g := spinNoise D.strength
      ∃ P₁ P₂ : LiftLabel (X.Grp 0) n → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ,
        (∀ x, (P₁ x).totalDegree ≤ 1 ∧ (P₂ x).totalDegree ≤ 2) ∧
        (∑ x, Real.exp (a * X.liftParentDist D.grid 0 x.1 α.1) *
          (liftPolyNorm (D.polyWeight a α.1) (P₁ x) +
            liftPolyNorm (D.polyWeight a α.1) (P₂ x))) ≤ B ∧
        ∀ x, LiftJetLe 2 (D.commonBox 55) (K * g ^ 3 * s ^ e₀) (fun p =>
          let v := D.commonRead E p
          D.uncutCorrection v.1 v.2 x α - g * D.evalCommon (P₁ x) p -
            g ^ 2 * D.evalCommon (P₂ x) p)


/-- e.lift.joint, exact divergence pushforward (L4050).
The density in the coordinates includes the area term of L3877. Normal Gaussian
coordinates contribute zero because the source and the perturbation ignore them.
The sitewise Euclidean `s ^ 58` box includes the rotated `s ^ 55` comparison box
with room to differentiate. Each parent chart uses its own pole. -/
def LiftJointPushforward.Stmt : Prop :=
  ∀ {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ),
    D.IsLocal φ A F σpoly Bpoly d Cjet → Real.exp 1 < D.strength →
    let s := Real.log D.strength
    2 * spinNoise D.strength * s ^ 60 < 1 / 2 →
    ∀ (V : Config ((liftAux L D.strength).Grp 1) n),
      let P := liftGaussianCov s D.upper (D.chart.precision V)
      P.PosDef →
      let m := liftGaussianMean P (D.chart.drift V)
      ∀ (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (z : D.InputCoord → ℝ),
        (∀ x, ‖(WithLp.toLp 2 (fun j : Fin n => z (x, j)) : Amb n)‖ ≤ s ^ 58) →
        let q := D.chart.read V z
        let W := D.chart.perturbation V
        let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
        let score := fun y i => (D.chart.precision V *ᵥ y) i + D.chart.drift V i +
          Bg.coordDeriv i W y
        liftJointDiv (fun q' V' => D.chart.action q' + D.chart.cost q' V')
          D.uncut (Pi.single α 1) q V =
          D.uncutSource V α z - Bg.coordDiv score (liftInverseScalar P m W f D.order) z

/-- e.lift.joint, L4050–L4056. The uncut field has divergence equal to the output-only
mean term, up to one scaled derivative. Input: `LiftInverseScalarParamError` and
the pushforward of the coordinate divergence with the graph-chart area term. -/
def LiftJointDivergence.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ Dpow : ℕ, ∀ M : ℝ, 0 < M → ∃ J₀ : ℕ,
    ∀ (J : ℕ), J₀ ≤ J → ∀ (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
    D.order = J → D.upper = C → (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (E : Sph n) (α : LiftLabel ((liftAux L D.strength).Grp 1) n),
      let s := Real.log D.strength
      let out := fun V =>
        let P := liftGaussianCov s C (D.chart.precision V)
        let m := liftGaussianMean P (D.chart.drift V)
        D.uncutSource V α 0 + liftInverseMean P m (D.chart.perturbation V)
          (fun z => D.uncutSource V α z - D.uncutSource V α 0) J
      (LiftJetLe 1 {w | ‖w‖ ≤ s ^ 45} (K * D.strength ^ Dpow)
        (fun w => out (D.chart.outputAt E w))) ∧
      LiftJetLe 1 (D.commonBox 55) (K * D.strength ^ (-M)) (fun p =>
        let v := D.commonRead E p
        liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
          D.uncut (Pi.single α 1) v.1 v.2 - out v.2)

end SigmaModel

