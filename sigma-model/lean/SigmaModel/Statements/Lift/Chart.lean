module

public import SigmaModel.Defs.Lift.Action
public import SigmaModel.Defs.Lift.Products
public import SigmaModel.Statements.Lift.InverseError
public import SigmaModel.Statements.Spin.Action

/-!
# The parent chart and the flat coefficients

x.s1011.chart (L3866–L3881) and e.lift.flat (L3883–L3900). The local remainder
is the one furnished by Section 9. The coercive free precision, `Bg.ShortestRotation`,
and the chart area formula from `Bg.SphereGraphChart` are the other geometric inputs.
-/

@[expose] public section

open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace
namespace SigmaModel

/-- The local action data from `SpinActionSmoothing` and the free step at one level.
The derivative exponent d is structural and Cjet can depend on the accuracy. -/
def LiftStepData.IsLocal {n L : ℕ} (D : LiftStepData n L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ) : Prop :=
  D.grid = ordinaryGrid φ L ∧ D.grid.IsRegular A ∧ IsForm F D.form ∧
  D.grid.IsCovariance D.form D.covariance ∧
  CoefBound (D.rules.poly D.level) σpoly Bpoly ∧
  D.rules.sym = Finset.univ ∧ ContDiff ℝ ∞ D.remainder ∧
  (∀ q : Config (spinActionPatch (1 + Real.log D.strength) 0) n,
    ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
      D.remainder (Bg.ambientConfig (rotConfig g q)) = D.remainder (Bg.ambientConfig q)) ∧
  ∀ (q : Config (spinActionPatch (1 + Real.log D.strength) 0) n)
    (w : LocWord (spinActionPatch (1 + Real.log D.strength) 0) n), w.IsUnit →
      |Bg.rotWord w D.remainder (Bg.ambientConfig q)| ≤ Cjet w.length * D.strength ^ d w.length ∧
      (w.length ≤ 6 →
        spinNoise D.strength ^ w.length *
          |Bg.rotWord w D.remainder (Bg.ambientConfig q)| ≤
          Cjet 6 * spinNoise D.strength ^ 6 * (1 + Real.log D.strength) ^ d 6)

/-- x.s1011.chart, L3868–L3881. A common coercivity interval and a weighted bound
hold before either inverse order or the smooth remainder is supplied. The chart size
bound is the polynomial site count used for integrating all Gaussian coordinates. -/
def LiftChart.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass),
    ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∃ c C a K b₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < a ∧ 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.grid = ordinaryGrid φ L →
      D.grid.IsRegular A → IsForm F D.form → D.grid.IsCovariance D.form D.covariance →
      let X := liftAux L D.strength
      let s := Real.log D.strength
      (Fintype.card (LiftChart.Coord (X.Grp 0) n) : ℝ) ≤ K * s ^ 80 ∧
      2 * spinNoise D.strength * s ^ 60 < 1 / 2 ∧
      ∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V) ∧
        KernelLe (fun i j : LiftChart.Coord (X.Grp 0) n => (X.per 0).dist i.1 j.1) a
          (D.chart.precision V) K K

/-- e.lift.flat, the precision and drift comparisons (L3883–L3890, L3896–L3900).
Both inputs are written in the common-pole coordinates. The chart uses the projection
at each parent and transports ambient normal coordinates along with tangent coordinates. -/
def LiftFlatLinear.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L → ∃ K b₀ : ℝ, ∃ d : ℕ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.grid = ordinaryGrid φ L →
    D.grid.IsRegular A → IsForm F D.form → D.grid.IsCovariance D.form D.covariance →
    ∀ (e : Sph n),
      let s := Real.log D.strength
      let W := {w : LiftChart.Coord ((liftAux L D.strength).Grp 1) n → ℝ | ‖w‖ ≤ s ^ 45}
      let V := D.chart.outputAt e
      let R := fun w => D.chart.commonFrame e (V w)
      let E := D.fullKinetic
      LiftJetLe 4 W (K * D.strength⁻¹ * s ^ d)
        (fun w => (R w)ᵀ * D.chart.precision (V w) * R w - D.chart.flatPrecision e E) ∧
      LiftJetLe 4 W (K * D.strength⁻¹ * s ^ d)
        (fun w => (R w)ᵀ *ᵥ D.chart.drift (V w) - D.chart.flatDrift e E w)

/-- e.lift.flat, the small perturbation score (L3883–L3888 and L3890–L3900).
The global input bound is due to radial clipping. Higher jets use the shared
`Bg.ModerateAmbient` estimates on the sources and projections. -/
def LiftFlatScore.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → ∃ e₀ : ℕ,
    ∀ Cjet : ℕ → ℝ, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
    ∀ (e : Sph n),
      let X := liftAux L D.strength
      let s := Real.log D.strength
      let V := D.chart.outputAt e
      let W := fun (p : (LiftChart.Coord (X.Grp 1) n → ℝ) ×
          (LiftChart.Coord (X.Grp 0) n → ℝ)) =>
        D.chart.perturbation (V p.1) (D.chart.commonFrame e (V p.1) *ᵥ p.2)
      ∀ i, LiftJetLe 4 {p : (LiftChart.Coord (X.Grp 1) n → ℝ) ×
          (LiftChart.Coord (X.Grp 0) n → ℝ) | ‖p.1‖ ≤ s ^ 45}
        (K * D.strength⁻¹ * s ^ e₀) (fun p => Bg.coordDeriv i (fun z => W (p.1, z)) p.2)

/-- x.s1011.chart, exact readout on the positive hemisphere (L3868 and L3875–L3879).
The chart conditions hold wherever the common cutoff of L4020 is nonzero. -/
def LiftChartReadout.Stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} (D : LiftChart X Y n),
    Real.exp 1 ≤ D.strength →
    ∀ (q : Config X n) (V : Config Y n),
      (∀ x, 0 < inner ℝ (V (D.parent x) : Amb n) (q x : Amb n) ∧
        ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (V (D.parent x) : Amb n)
          (q x : Amb n)‖ ≤
          Real.log D.strength ^ 60) →
      D.read V (D.coordinates q V) = q

end SigmaModel

