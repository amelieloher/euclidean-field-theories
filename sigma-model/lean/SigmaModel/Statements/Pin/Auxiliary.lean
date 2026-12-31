module

public import SigmaModel.Defs.Pin.Local
public import SigmaModel.Statements.Lift.One
public import SigmaModel.Statements.Lift.InverseError

/-! u.s1011.pin-source, u.s1011.pin-divergence, u.s1011.pin-tensor and
u.s1011.pin-decay (L4400–L4515), on the same auxiliary period. -/

@[expose] public section

open scoped Matrix ContDiff
namespace SigmaModel

/-- Fine distances for a source and two input sites on the auxiliary period. -/
noncomputable def LiftStepData.pinDiameter {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (x y : (liftAux L D.strength).Grp 0) : ℝ :=
  let X := liftAux L D.strength
  let r := (X.per 0).dist x y
  let d := fun Y => max (X.liftParentDist D.grid 0 x Y) (X.liftParentDist D.grid 0 y Y)
  match S with
  | .inl a => max r (d a.1)
  | .inr (a, b) => max (max r (max (d a.1) (d b.1))) (L * (X.per 1).dist a.1 b.1)

/-- u.s1011.pin-source and u.s1011.pin-decay, L4400–L4405, L4413–L4428 and L4495–L4502.
Expand the rotation coefficients before applying the inverse chart differential.
`LiftVelocityExpansion` gives the two velocity jets, including their derivatives.
The prediction weights and the products in the bracket give the leading diameter bound. -/
def PinRotationSourceAffine.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
    ∀ (J : ℕ) (Cjet : ℕ → ℝ), ∃ K' b₀ : ℝ, ∃ r : ℕ, 0 < K' ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    let X := liftAux L D.strength
    let I := LiftLabel (X.Grp 0) n
    ∀ (e : Sph n) (S : PinSource (X.Grp 1) n),
      ∃ (U v : I → ℝ) (M : Matrix I D.InputCoord ℝ) (N : Matrix I D.OutputCoord ℝ),
        (∀ x, |U x| ≤ K * Real.exp (-rate * D.pinDiameter S x.1 x.1)) ∧
        (∀ x j, |M x j| ≤ K * Real.exp (-rate * D.pinDiameter S x.1 j.1)) ∧
        (∀ a, S = .inl a → U =
          D.chartPrediction (fun _ => e) (fun _ => e) *ᵥ pinVertical (fun _ => e) (pinBasis a)) ∧
        ∀ p ∈ D.commonBox 55,
          let qV := D.commonRead e p
          let F := pinSource D.uncut qV.1 qV.2 S
          ‖F - (U + spinNoise D.strength • (v + M *ᵥ p.2 + N *ᵥ p.1))‖ ≤
            K' * spinNoise D.strength ^ 2 * Real.log D.strength ^ r

/-- u.s1011.pin-source and u.s1011.pin-decay, L4407–L4434 and L4495–L4502.
`PinRotationSourceAffine` supplies the rotation coefficients. Expand their action on the
spin and apply the inverse chart differential. The norm is componentwise in the common frame,
with one bound for every pole. -/
def PinSourceAffine.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
    ∀ (J : ℕ) (Cjet : ℕ → ℝ), ∃ K' b₀ : ℝ, ∃ r : ℕ, 0 < K' ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n),
      ∃ (u v : D.InputCoord → ℝ) (M : Matrix D.InputCoord D.InputCoord ℝ)
        (N : Matrix D.InputCoord D.OutputCoord ℝ),
        (∀ a, |u a| ≤ K * Real.exp (-rate * D.pinDiameter S a.1 a.1)) ∧
        (∀ a b, |M a b| ≤ K * Real.exp (-rate * D.pinDiameter S a.1 b.1)) ∧
        (∀ a, (match S with | .inl _ => True | .inr _ => False) → u a = 0) ∧
        ∀ p ∈ D.commonBox 55,
          let V := D.chart.outputAt e p.1
          let R := D.chart.commonFrame e V
          let f := Rᵀ *ᵥ D.pinChartSource V S (R *ᵥ p.2)
          ‖f - ((spinNoise D.strength)⁻¹ • u + v + M *ᵥ p.2 + N *ᵥ p.1)‖ ≤
            K' * spinNoise D.strength * Real.log D.strength ^ r

/-- u.s1011.pin-source, L4409–L4411. Growth of the extended chart source.
The exponent precedes the lift order. The cut readout is used for all input coordinates. -/
def PinSourceModerate.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∀ r : ℕ, ∃ E : ℕ, ∀ (J : ℕ) (Cjet : ℕ → ℝ),
    ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (e : Sph n) V, D.chart.IsCoherent e V →
    ∀ S a, ContDiff ℝ ∞ (fun z => D.pinChartSource V S z a) ∧
      LiftJetLe r Set.univ (K * D.strength ^ E) (fun z => D.pinChartSource V S z a)

/-- u.s1011.pin-divergence, L4436–L4457. Bg.WedgeBracket and LiftJointDivergence
are used with output rotations held fixed before taking their vertical projection.
The output term is constant in z. -/
def PinSourceDivergence.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∀ a : ℝ, 0 < a → ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ Cjet : ℕ → ℝ,
    ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (e : Sph n) V, D.chart.IsCoherent e V →
    ∀ S, ∃ c₀ : ℝ, ∀ (z : D.InputCoord → ℝ),
      ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ ≤ Real.log D.strength ^ 55 →
      |Bg.coordDiv (fun y j => Bg.coordDeriv j (D.pinChartAction V) y)
        (D.pinChartSource V S) z - c₀| ≤
        K * D.strength ^ (-a - 6)

/-- u.s1011.pin-tensor, L4463–L4472. Bg.GaussianHomotopyVector gives a centred wedge
against the constant; the perturbation iterates then vanish. Only the inverse
discards the constant. The input divergence in PinSourceDivergence retains it. -/
def PinInverseConstant.Stmt : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Matrix I I ℝ), P.PosDef →
    ∀ m W (v : I → ℝ) (J : ℕ) z i j, liftInverseVector P m W (fun _ => v) J z i j = 0

/-- u.s1011.pin-tensor, L4478–L4483, in the angle formulation.
The cosine-sine integral is one half and the centred covariance is P.
The skew matrix is P Mᵀ - M P in the first-index divergence convention. -/
def PinAffineTensor.Stmt : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Matrix I I ℝ), P.PosDef →
    ∀ (M : Matrix I I ℝ) (m v z : I → ℝ) i j,
      Bg.gaussianG1 P m (fun y => v + M *ᵥ y) z i j =
        ((P * Mᵀ) i j - (M * P) i j) / 2

/-- u.s1011.pin-decay, L4504–L4515, covariance formulation.
The weighted covariance and the affine coefficient each supply one side of the
triangle bound. Two finite row sums bound the antisymmetrization. -/
def PinCovarianceDecay.Stmt : Prop :=
  ∀ (I : Type) [Fintype I] (d : I → I → ℝ) (D : I → I → ℝ)
    (P M : Matrix I I ℝ) (a C₁ C₂ : ℝ),
    0 ≤ a → 0 ≤ C₁ → 0 ≤ C₂ → Pᵀ = P →
    (∀ x y, D x y = D y x) →
    (∀ x y z, D x y ≤ d x z + D z y) →
    (∀ x, (∑ z, Real.exp (a * d x z) * |P x z|) ≤ C₁) →
    (∀ x y, |M x y| ≤ C₂ * Real.exp (-a * D x y)) →
    ∀ x y, |((P * Mᵀ) x y - (M * P) x y) / 2| ≤ C₁ * C₂ * Real.exp (-a * D x y)

/-- u.s1011.pin-tensor and u.s1011.pin-decay, L4474–L4515. The finite inverse
has an accuracy-uniform leading coefficient. Bg.GaussianHomotopyAffine gives the affine
calculation and the covariance decay gives the diameter estimate (V12, G15). -/
def PinTensorLeading.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
    ∀ (J J' : ℕ) (Cjet : ℕ → ℝ), ∃ K' b₀ : ℝ, ∃ r : ℕ, 0 < K' ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n),
      ∃ B : Matrix (LiftLabel ((liftAux L D.strength).Grp 0) n)
          (LiftLabel ((liftAux L D.strength).Grp 0) n) ℝ,
        (∀ x y, |B x y| ≤ K * Real.exp (-rate * D.pinDiameter S x.1 y.1)) ∧
        ∀ p ∈ D.commonBox 50,
          let qV := D.commonRead e p
          ∀ x y, |D.pinUncutTensor J' qV.1 qV.2 S x y - spinNoise D.strength ^ 2 * B x y| ≤
            K' * spinNoise D.strength ^ 3 * Real.log D.strength ^ r

/-- u.s1011.pin-divergence and u.s1011.pin-tensor, L4458–L4461 and L4485–L4493.
The error before the chart pushforward is the vector case of LiftInverseVectorError.
TensorPushForward gives the physical error after one remaining differential. -/
def PinTensorResidual.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∀ a : ℝ, 0 < a → ∃ J₀ J'₀ : ℕ, ∀ J ≥ J₀, ∀ J' ≥ J'₀, ∀ Cjet : ℕ → ℝ,
    ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords),
      p ∈ D.commonBox 50 →
      let v := D.commonRead e p
      let U := fun q => D.chart.action q + D.chart.cost q v.2
      let E := fun q => D.pinUncutTensor J' q v.2 S
      ∀ x, ‖liftGenerator (pinSource D.uncut v.1 v.2 S - pinDiv U E v.1) x (v.1 x)‖ ≤
        K * spinNoise D.strength * D.strength ^ (-a - 3)

end SigmaModel

