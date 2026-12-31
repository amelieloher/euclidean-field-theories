module

public import SigmaModel.Defs.Gradient
public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Defs.FormCalc.Operators
public import SigmaModel.Statements.Bg.Laws.CondTower
public import SigmaModel.Statements.Bg.Oper.WaveCalculus

/-!
# x.s1719.wave, l.range.wave, p.range.heat/i–ii (L7400–L7491)

The partial gradient differentiates cylinder functions in the kept sites. On a Gibbs law, the
graph for a finite set is identified with the gradients of its conditional laws by
`FormCalc.PartialFibre.Stmt`. Forms use the counting measure on labels of `FormL2`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- Graph distance to the support, with weight one for the empty support. -/
def rangeRadius {t w : ℕ} (A : Finset (Site t w)) (x : Site t w) : ℕ :=
  if h : A.Nonempty then A.inf' h (siteDist x) else 0

/-- The label weight of L7446–L7449. -/
def rangeWeight {t w : ℕ} (A : Finset (Site t w)) (α : ℝ) (x : Site t w) : ℝ :=
  Real.exp (α * rangeRadius A x)

/-- L² norm of the site-weighted gradient, also for an unbounded weight on the plane. -/
def rangeWeightedNorm {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} (w : ι → ℝ) (d : FormL2 μ) : ℝ≥0∞ :=
  eLpNorm (fun z : Config ι n × ι => w z.2 • d z) 2 (μ.prod Measure.count)

abbrev RangeState {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) := WithLp 2 (FunL2 μ × FormL2 μ)

/-- An L² scalar supported on a finite set, using a measurable representative there. -/
def RangeSupported {ι : Type*} {n : ℕ} {μ : Measure (Config ι n)}
    (A : Finset ι) (f : FunL2 μ) : Prop :=
  ∃ F : Config A n → ℂ, Measurable F ∧ f =ᵐ[μ] fun q => F (A.restrict q)

/-- Every site of the support is separated from the inner boundary by at least `b`.
The distance condition is vacuous when the region has no crossing bonds. -/
def RangeCollar {t w : ℕ} (A I : Finset (Site t w)) (b : ℝ) : Prop :=
  A ⊆ I ∧ ∀ x ∈ A, ∀ y ∈ I, (∃ z ∉ I, siteDist y z = 1) → b ≤ siteDist x y

/-- The region law with only its internal bonds, for the scalar approximation of §3.3. -/
def rangeFreeLaw {t w n : ℕ} (β : ℝ) (I : Finset (Site t w)) : Measure (Config I n) :=
  normalize (FormCalc.expLaw
    (FormCalc.pairPotential β (FormCalc.bondCount (Subtype.val : I → Site t w)) (fun _ => 0)))

/-- Componentwise exterior gradient of the wave pair. The one-form has only labels in `I`.
Its derivative in an exterior spin therefore uses the fixed ambient coordinates at its label.
The squared norm uses full contraction over these components. -/
def RangeExteriorDerivative {t w n : ℕ} {μ : Measure (Config (Site t w) n)}
    (I : Finset (Site t w)) (v : RangeState μ) (energy : ℝ) : Prop :=
  let G := FormCalc.partialGraph μ (I : Set _)ᶜ
  ∃ d : FormL2 μ, WithLp.toLp 2 (v.fst, d) ∈ G ∧
    ∃ (a : I → Fin n → FunL2 μ) (da : I → Fin n → FormL2 μ),
      (∀ x i, a x i =ᵐ[μ] fun q => v.snd (q, (x : Site t w)) i) ∧
      (∀ x i, WithLp.toLp 2 (a x i, da x i) ∈ G) ∧
      energy = ‖d‖ ^ 2 + ∑ x, ∑ i, ‖da x i‖ ^ 2

/-- One spin turned by the angle `θ` in a coordinate plane. -/
def rangeMove {t w n : ℕ} (y : Site t w) (τ : Bg.RotPlane n) (θ : ℝ)
    (q : Config (Site t w) n) : Config (Site t w) n :=
  locSpinFlow [(y, Bg.planeGenerator τ)] (fun _ => θ) q

open Classical in
/-- Indicator of the inner boundary `∂⁻I` (L7407). -/
def rangeInner {t w : ℕ} (I : Finset (Site t w)) (x : Site t w) : ℝ :=
  if x ∈ I ∧ ∃ z ∉ I, siteDist x z = 1 then 1 else 0

/-- The components of the one-form at the labels of `I`, as classes in `L²`. -/
def IsRangeComponents {t w n : ℕ} {μ : Measure (Config (Site t w) n)} (I : Finset (Site t w))
    (V : FormL2 μ) (a : I → Fin n → FunL2 μ) : Prop :=
  ∀ x i, a x i =ᵐ[μ] fun q => V (q, (x : Site t w)) i

end

end SigmaModel
