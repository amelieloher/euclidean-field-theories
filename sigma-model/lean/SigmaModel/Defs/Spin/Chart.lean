module

public import SigmaModel.Defs.Spin.Inverse
public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Statements.Bg.Gauss.SphereChart
public import SigmaModel.Statements.Bg.Gauss.FlatCutoff

/-!
# Conditional chart

x.s89.conditional (L3291–L3302), p.spin.div/i and e.spin.shift (L3306, L3322–L3343).
The Gaussian is expressed in an orthonormal tangent frame at the output pole.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- The truncation of each tangent coordinate in L3295. -/
def spinChartClip {n : ℕ} {e : Sph n} (σ : ℝ) (z : Bg.SpinTangent e) : Bg.SpinTangent e :=
  Bg.descendingCutoff 1 2 (‖z‖ / σ ^ 20) • z

/-- Chart readout as a sphere point, at scales with g * ‖ζ(z)‖ < 1. -/
def spinChartPoint {n : ℕ} (e : Sph n) (g σ : ℝ) (z : Bg.SpinTangent e) : Sph n :=
  open Classical in
  let v := Bg.spinGraphChart e (g • spinChartClip σ z)
  if h : v ∈ Metric.sphere (0 : Amb n) 1 then ⟨v, h⟩ else e

/-- The auxiliary chart field in coordinates of the frame. -/
def spinChartRead {X I : Type} [Fintype I] {n : ℕ} (e : Sph n)
    (E : OrthonormalBasis I ℝ (Bg.SpinTangent e)) (g σ : ℝ)
    (z : X × I → ℝ) : Config X n :=
  fun x => spinChartPoint e g σ (∑ j, z (x, j) • E j)

/-- The graph-chart area term in the negative log density (L3300). -/
def spinChartArea {X I : Type} [Fintype X] [Fintype I] {n : ℕ} {e : Sph n}
    (E : OrthonormalBasis I ℝ (Bg.SpinTangent e)) (g σ : ℝ) (z : X × I → ℝ) : ℝ :=
  (∑ x, Real.log (1 - g ^ 2 * ‖spinChartClip σ (∑ j, z (x, j) • E j)‖ ^ 2)) / 2

/-- The Gaussian action D₀(z,w). H is K+Q*Q and Qw is Q*w in tangent coordinates. -/
def spinChartQuadratic {I : Type} [Fintype I] (H : Matrix I I ℝ)
    (Qw z : I → ℝ) : ℝ :=
  (∑ i, ∑ j, z i * H i j * z j) / 2 - ∑ i, z i * Qw i

/-- Perturbation W of L3300. The second action is minus log of the observation density.
The quadratic is evaluated on the clipped coordinates. -/
def spinChartPotential {X I : Type} [Fintype X] [Fintype I] {n : ℕ} (e : Sph n)
    (E : OrthonormalBasis I ℝ (Bg.SpinTangent e)) (g σ : ℝ)
    (U c : Config X n → ℝ) (H : Matrix (X × I) (X × I) ℝ)
    (Qw z : X × I → ℝ) : ℝ :=
  let q := spinChartRead e E g σ z
  let ζ := fun i : X × I => E.repr (spinChartClip σ (∑ j, z (i.1, j) • E j)) i.2
  U q + c q + spinChartArea E g σ z - spinChartQuadratic H Qw ζ

/-- The normalized auxiliary conditional probability. -/
def spinChartLaw {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ) : Measure (I → ℝ) :=
  (Bg.gaussianCoords m P).tilted (fun z => -W z)

/-- The chart prediction (L3302), before the cutoff in the output. -/
def spinChartPredict {I : Type} [Fintype I] [DecidableEq I]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Matrix I I ℝ)
    (m : I → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → E) : E :=
  ∫ z, f z ∂spinChartLaw P m W

/-- Project ambient chart coordinates onto the tangent plane. The Gaussian can carry independent
normal coordinates, since the potential and all spin readouts ignore them. This gives a fixed
coordinate type even when the output pole changes. -/
def spinChartProject {X : Type} {n : ℕ} (e : Sph n) (z : X × Fin n → ℝ)
    (x : X) : Bg.SpinTangent e :=
  ⟨Bg.spinProj e (WithLp.toLp 2 fun i => z (x, i)), by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have h : ‖(e : Amb n)‖ = 1 := by simp
    simp [Bg.spinProj, inner_sub_right, real_inner_smul_right, h]⟩

/-- Spin readout in ambient Gaussian coordinates. -/
def spinChartReadAmbient {X : Type} {n : ℕ} (e : Sph n) (g σ : ℝ)
    (z : X × Fin n → ℝ) : Config X n :=
  fun x => spinChartPoint e g σ (spinChartProject e z x)

/-- Auxiliary chart action in the fixed ambient coordinates. The frame version integrates
out the unused normal coordinates of the ambient Gaussian. -/
def spinChartPotentialAmbient {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (g σ : ℝ)
    (U c : Config X n → ℝ) (H : Matrix (X × Fin n) (X × Fin n) ℝ)
    (Qw z : X × Fin n → ℝ) : ℝ :=
  let q := spinChartReadAmbient e g σ z
  let clip := fun x => spinChartClip σ (spinChartProject e z x)
  let ζ := fun i : X × Fin n => ((clip i.1 : Bg.SpinTangent e) : Amb n) i.2
  let area := (∑ x, Real.log (1 - g ^ 2 * ‖clip x‖ ^ 2)) / 2
  U q + c q + area - spinChartQuadratic H Qw ζ

end

end SigmaModel
