module

public import KPZ.Statements.Sec11.LimitSpace
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Rescaling the torus kernels in the planar growth units -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

/-- The probability balances from Theorem A(ii) at given exponents, uniform in the window
(Section 10.1, Section 11.1). These are supplied by Proposition 9.17 and Proposition 9.25.
The same exponents and constant are used at every index of a sequence and after every reuniting. -/
def HasUniformGrowthBounds (η : Mollifier) (Cw δ cStar G : ℝ) : Prop :=
  0 < δ ∧ δ ≤ cStar ∧ cStar < 1 / 2 ∧ 1 ≤ G ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v, TwoSidedWindow Cw d v → ∀ S T : ℝ, 2 ≤ S → S ≤ T →
    G⁻¹ * (T / S) ^ δ ≤
      twoEndedGrowthSize η d v P ξ T / twoEndedGrowthSize η d v P ξ S ∧
    twoEndedGrowthSize η d v P ξ T / twoEndedGrowthSize η d v P ξ S ≤ G * (T / S) ^ cStar

/-- One equation in a sequence (3.6) (Section 3.2). Planar and torus noises
can live on different spaces. The planar law reads `A` and `γ̄`, the torus law reads the field.
`Cw` is the enclosing two-sided window of Section 10.1. -/
structure KernelScale (Cw : ℝ) where
  /-- Planar probability space. -/
  Ωp : Type
  /-- Planar measurable structure. -/
  mp : MeasurableSpace Ωp
  /-- Planar probability measure. -/
  Pp : @Measure Ωp mp
  /-- Normalisation of the planar measure. -/
  probPp : IsProbabilityMeasure Pp
  /-- Planar noise. -/
  ξp : NoiseSpace ⊤ → Ωp → ℝ
  /-- Regular planar white noise. -/
  whiteP : @IsRegularWhiteNoise ⊤ Ωp mp ξp Pp
  /-- Finite torus side, in units of the exit radius. -/
  side : ℝ≥0∞
  /-- Section 8 lower bound on the torus side. -/
  side_ge : 8 ≤ side
  /-- The side is finite. -/
  side_lt : side < ⊤
  /-- Torus probability space. -/
  Ω : Type
  /-- Torus measurable structure. -/
  m : MeasurableSpace Ω
  /-- Torus probability measure. -/
  P : @Measure Ω m
  /-- Normalisation of the torus measure. -/
  probP : IsProbabilityMeasure P
  /-- Torus noise. -/
  ξ : NoiseSpace side → Ω → ℝ
  /-- Regular torus white noise. -/
  white : @IsRegularWhiteNoise side Ω m ξ P
  /-- Cutoff in the same units. -/
  d : ℝ
  /-- Noise strength. -/
  v : ℝ
  /-- Section 10's enclosing window. -/
  window : TwoSidedWindow Cw d v
  /-- Duration of one unit of scaled time. -/
  T : ℝ

attribute [instance] KernelScale.mp KernelScale.m KernelScale.probPp KernelScale.probP

variable {Cw : ℝ}

/-- The planar fluctuation size for the equation of this scale (Section 3.2). -/
def KernelScale.size (S : KernelScale Cw) (η : Mollifier) (t : ℝ) : ℝ :=
  twoEndedGrowthSize η S.d S.v S.Pp S.ξp t

/-- The planar distance scale (Section 3.2, Section 10.1). -/
def KernelScale.radius (S : KernelScale Cw) (η : Mollifier) : ℝ :=
  growthRadius η S.d S.v S.Pp S.ξp S.T

/-- Condition (3.6) (Section 3.2). Finite prefix restrictions do not affect
either limit. -/
def IsJointScaling (η : Mollifier) (S : ℕ → KernelScale Cw) : Prop :=
  Tendsto (fun n => (S n).T) atTop atTop ∧
  Tendsto (fun n => (S n).side.toReal / (S n).radius η) atTop atTop

/-- The prelimit `𝓛^T_{s,t}` from (3.7) (Section 3.2, Section 11.1).
It represents the specified kernel when `T(t-s) ≥ 2`. -/
def KernelScale.landscape (S : KernelScale Cw) (η : Mollifier) (s t : ℝ) (x y : Plane)
    (ω : S.Ω) : ℝ :=
  (freeHeight η S.d S.v S.ξ (S.T * s) (S.T * t) (S.radius η • x) (S.radius η • y) ω -
      velocity η S.d S.v S.Pp S.ξp * (S.T * (t - s))) / S.size η S.T

/-- The prelimit gain (Section 11.1). -/
def KernelScale.gain (S : KernelScale Cw) (η : Mollifier) (s t : ℝ) (x y : Plane)
    (ω : S.Ω) : ℝ :=
  S.landscape η s t x y ω + ‖x - y‖ ^ 2 / (2 * (t - s))

/-- The spatial supremum of a gain with the polynomial weight of Lemmas 11.2 and 11.4. -/
def weightedGain (α : ℝ) (g : Plane → Plane → ℝ) : ℝ≥0∞ :=
  ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal (|g x y| / (1 + ‖x‖ + ‖y‖) ^ α)

/-- The spatial modulus between two slices (Lemma 11.2). -/
def kernelModulus (M τ : ℝ) (f g : Plane → Plane → ℝ) : ℝ≥0∞ :=
  ⨆ (x : Plane) (y : Plane) (x' : Plane) (y' : Plane)
    (_ : ‖x‖ < M ∧ ‖y‖ < M ∧ ‖x'‖ < M ∧ ‖y'‖ < M ∧ ‖x - x'‖ + ‖y - y'‖ ≤ τ),
    ENNReal.ofReal |f x y - g x' y'|

/-- Boundedness in probability of radii along a sequence (Lemma 11.2). -/
def IsBoundedInProbability {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (N : ∀ n, Ω n → ℝ) : Prop :=
  (∀ n, AEMeasurable (N n) (P n)) ∧
    Tendsto (fun R : ℝ => limsup (fun n => P n {ω | R < N n ω}) atTop) atTop (𝓝 0)

/-- Convergence to zero in probability, for random errors on varying spaces
(Lemma 11.2). -/
def ErrorsTendToZero {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (err : ∀ n, Ω n → ℝ≥0∞) : Prop :=
  (∀ᶠ n in atTop, AEMeasurable (err n) (P n)) ∧
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => P n {ω | ε < err n ω}) atTop (𝓝 0)

end KPZ
