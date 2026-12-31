module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Statements.Bg.Gauss.ParamSmooth
public import SigmaModel.Statements.Spin.Inverse

/-!
# Single-chart estimates

p.spin.div/i and e.spin.tail (L3306, L3322–L3337), e.spin.shift
(L3338–L3343), u.s89.output (L5212–L5218). The pole stays fixed in the chart
derivatives. The parameter that moves the pole is treated by equivariance.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- e.spin.shift, L3338–L3343. Differentiate after translating the Gaussian to mean zero.
The majorants hold along the one-dimensional variation of interest. The Gaussian
probability and the boundedness premises give all integrability in the formula.
Input: `Bg.ParamSmooth` and the translation law for `Bg.gaussianCoords`. -/
def SpinChartShift.Stmt : Prop :=
  ∀ {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Matrix I I ℝ) (m h : I → ℝ)
    (W : ℝ × (I → ℝ) → ℝ) (f : (I → ℝ) → E), P.PosDef →
    ContDiff ℝ 1 W → ContDiff ℝ 1 f →
    (∃ A : ℝ, ∀ z, ‖f z‖ + ‖fderiv ℝ f z‖ ≤ A) →
    (∃ A δ : ℝ, 0 < δ ∧ ∀ t z, |t| < δ →
      |W (t, z)| + ‖fderiv ℝ W (t, z)‖ ≤ A) →
    let μ := spinChartLaw P m (fun z => W (0, z))
    let dW := fun z => fderiv ℝ W (0, z) (1, h)
    let d := fun z => fderiv ℝ f z h
    IsProbabilityMeasure μ ∧
    Integrable dW μ ∧ Integrable f μ ∧ Integrable d μ ∧
    Integrable (fun z => (dW z - ∫ y, dW y ∂μ) • f z) μ ∧
    HasDerivAt (fun t : ℝ => spinChartPredict P (m + t • h) (fun z => W (t, z)) f)
      ((∫ z, d z ∂μ) - (∫ z, (dW z - ∫ y, dW y ∂μ) • f z ∂μ)) 0

/-- e.spin.tail, L3327–L3337. Uniform comparison of a small bounded tilt with
its Gaussian. This supplies the change of law in the tail bound and the moment
bounds for the fixed-pole contraction. Inputs: the Gaussian probability instance
and the normalized density formula for `Measure.tilted`. -/
def SpinChartComparison.Stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (m : I → ℝ)
    (W : (I → ℝ) → ℝ) (A : ℝ), P.PosDef → 0 ≤ A → Measurable W →
    (∀ z, |W z - W 0| ≤ A) →
    let μ₀ := Bg.gaussianCoords m P
    let μ := spinChartLaw P m W
    IsProbabilityMeasure μ ∧
    μ ≤ ENNReal.ofReal (Real.exp (2 * A)) • μ₀ ∧
    μ₀ ≤ ENNReal.ofReal (Real.exp (2 * A)) • μ

/-- u.s89.output, L5212–L5218. The fixed-pole score formula needs only a
bounded measurable source, as differentiation acts on the density. The assumed
integrable envelope dominates the unnormalized density and its derivative.
Input: `Bg.ParamSmooth` or differentiation under the integral in Mathlib. -/
def SpinOutputShift.Stmt : Prop :=
  ∀ {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) (S : ℝ → X → ℝ) (F : X → E),
    Measurable (Function.uncurry S) → StronglyMeasurable F →
    (∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖F x‖ ≤ A) →
    (∀ x, ContDiff ℝ 1 (fun t => S t x)) →
    (∃ δ : ℝ, 0 < δ ∧ ∃ h : X → ℝ, Integrable h μ ∧ ∀ t x, |t| < δ →
      Real.exp (-S t x) * (1 + |deriv (fun s => S s x) t|) ≤ h x) →
    let Z := fun t => ∫ x, Real.exp (-S t x) ∂μ
    let N := fun t => ∫ x, Real.exp (-S t x) • F x ∂μ
    let f := fun t => (Z t)⁻¹ • N t
    let S' := fun x => deriv (fun t => S t x) 0
    0 < Z 0 →
    HasDerivAt f
      (-((Z 0)⁻¹ • ∫ x, (Real.exp (-S 0 x) * S' x) • (F x - f 0) ∂μ)) 0

/-- e.spin.tail, L3330–L3337. The mean bounds are the prediction-kernel estimates
in L3332, generalized in the corrected statement at L5200–L5208. Coordinate Gaussian tails and
`SpinChartComparison` give the same bound for the tilted and free laws. -/
def SpinChartTail.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a K : ℝ), 1 ≤ a → 0 < K →
    ∃ (C c b₀ : ℝ), 0 < C ∧ 0 < c ∧ 1 < b₀ ∧
    ∀ (b σ : ℝ), b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
    ∀ (o : Lattice),
      let S := spinWindow o (spinRadius a b)
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ι : S → X) (e : Sph n)
        (P : Matrix (X × Fin n) (X × Fin n) ℝ) (m : X × Fin n → ℝ)
        (W : (X × Fin n → ℝ) → ℝ),
        (Fintype.card X : ℝ) ≤ K * σ ^ 20 → P.PosDef →
        (∀ x j, P (x, j) (x, j) ≤ K ∧ |m (x, j)| ≤ K * σ ^ 12) →
        (∀ d ∈ spinBonds S,
          ‖(WithLp.toLp 2 fun j : Fin n => m (ι d.2, j) - m (ι d.1, j) : Amb n)‖ ≤
            Real.log b ^ 2 / 3) →
        Measurable W → (∀ z, |W z - W 0| ≤ 1) →
        let bad := {z : X × Fin n → ℝ |
          (∃ x : X, ‖(WithLp.toLp 2 fun j : Fin n => z (x, j) : Amb n)‖ > σ ^ 18) ∨
          ¬ spinGood b 1 (fun y => spinChartReadAmbient e (spinNoise b) σ z (ι y))}
        MeasurableSet bad ∧
        Bg.gaussianCoords m P bad ≤ ENNReal.ofReal (C * Real.exp (-c * σ ^ 4)) ∧
        spinChartLaw P m W bad ≤ ENNReal.ofReal (C * Real.exp (-c * σ ^ 4))

/-- x.s89.conditional, L3293–L3302. The ambient chart projects away an independent
normal Gaussian. This equality identifies the resulting law with the paper's
tangent-coordinate tilt, also for a measurable bounded source. Input:
`Bg.GaussianMeasure` under a linear map and the density change for a map. -/
def SpinAmbientChartEquiv.Stmt : Prop :=
  ∀ {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {n : ℕ}
    (e : Sph n) (E : OrthonormalBasis I ℝ (Bg.SpinTangent e))
    (C : Matrix X X ℝ) (m : X → Bg.SpinTangent e)
    (W : (X → Bg.SpinTangent e) → ℝ), C.PosDef → Measurable W →
    (∃ A : ℝ, 0 ≤ A ∧ ∀ z, |W z| ≤ A) →
    let m₁ := fun i : X × Fin n => ((m i.1 : Bg.SpinTangent e) : Amb n) i.2
    let m₂ := fun i : X × I => E.repr (m i.1) i.2
    let P₂ : Matrix (X × I) (X × I) ℝ :=
      fun i j => if i.2 = j.2 then C i.1 j.1 else 0
    let R₁ := spinChartProject (X := X) e
    let R₂ := fun z : X × I → ℝ => fun x => ∑ j, z (x, j) • E j
    let μ₁ := spinChartLaw (spinCovCoords n C) m₁ (W ∘ R₁)
    let μ₂ := spinChartLaw P₂ m₂ (W ∘ R₂)
    Measurable R₁ ∧ Measurable R₂ ∧ IsProbabilityMeasure μ₁ ∧
      IsProbabilityMeasure μ₂ ∧ μ₁.map R₁ = μ₂.map R₂

end

end SigmaModel
