module

public import SigmaModel.Statements.Prob.Adaptive
public import SigmaModel.Defs.Excess.Rows
public import SigmaModel.Defs.Compact.Grid
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import SigmaModel.Statements.Prob.Variance

/-!
# x.gap.rectangle, x.gap.density, x.gap.selected, x.gap.rare
P2:L5778–5788, L5808–5815, L5841–5852, L5976–5979, L6059–6067.
A finite vertex law uses the same prescribed-law formula as Prob.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.Gap

noncomputable section

structure VertexLaw (X : Type*) [MeasurableSpace X] where
  w : ℕ
  w_pos : NeZero w
  base : Measure X
  base_prob : IsProbabilityMeasure base
  energy : (Site w w → X) → ℝ
  measurable_energy : Measurable energy

attribute [instance] VertexLaw.w_pos VertexLaw.base_prob

abbrev VertexLaw.Array {X : Type*} [MeasurableSpace X] (v : VertexLaw X) :=
  Site v.w v.w → X

abbrev VertexLaw.Sites {X : Type*} [MeasurableSpace X] (v : VertexLaw X) :=
  Finset (Site v.w v.w)

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

def VertexLaw.weight (q : v.Array) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-v.energy q))

def VertexLaw.law : Measure v.Array :=
  normalize ((Measure.pi fun _ : Site v.w v.w => v.base).withDensity v.weight)

def VertexLaw.given (P : v.Sites) (q : v.Array) : Measure v.Array :=
  probPrescribedLaw (fun _ => v.base) v.weight P q

def marginal {I : Type*} {X : Type*} [MeasurableSpace X]
    (μ : Measure (I → X)) (S : Finset I) : Measure (S → X) :=
  μ.map (fun q x => q x)

def jointTV {I : Type*} {X : Type*} [MeasurableSpace X]
    (μ : Measure (I → X)) (S T : Finset I) : ℝ≥0∞ :=
  Bg.tv (μ.map (fun q => (S.restrict q, T.restrict q)))
    ((marginal μ S).prod (marginal μ T))

/-- The unnormalised integral with the coordinates in S fixed. -/
def VertexLaw.mass (S : v.Sites) (q : v.Array) : ℝ :=
  ∫ z, Real.exp (-v.energy (probPatch S q z)) ∂Measure.pi (fun _ => v.base)

/-- All-point density relative to the product base; values off S are irrelevant. -/
def VertexLaw.density (S : v.Sites) (q : v.Array) : ℝ :=
  v.mass S q / v.mass ∅ q

/-- Conditional density fixing P, evaluated on S (disjoint from P). -/
def VertexLaw.conditionalDensity (S P : v.Sites) (q : v.Array) : ℝ :=
  v.mass (S ∪ P) q / v.mass P q

def VertexLaw.logRatio (S T : v.Sites) (q : v.Array) : ℝ :=
  Real.log (v.density (S ∪ T) q / (v.density S q * v.density T q))

def VertexLaw.increments (C c : ℝ) : Prop :=
  (∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C) ∧
  ∀ q x y u z, x ≠ y →
    |v.energy (Function.update (Function.update q x u) y z) -
      v.energy (Function.update q x u) - v.energy (Function.update q y z) +
      v.energy q| ≤ C * Real.exp (-c * siteDist x y)

def interaction {w : ℕ} (C c : ℝ) (S T : Finset (Site w w)) : ℝ :=
  C * ∑ x ∈ S, ∑ y ∈ T, Real.exp (-c * siteDist x y)

def boundary {w : ℕ} (S : Finset (Site w w)) : Finset (Site w w) :=
  open Classical in
  S.filter fun x => ∃ y : Site w w, y ∉ S ∧ siteDist x y = 1

structure Rectangle (w : ℕ) where
  origin : Site w w
  width : ℕ
  height : ℕ

def Rectangle.sites {w : ℕ} (D : Rectangle w) : Finset (Site w w) :=
  (Finset.range D.width ×ˢ Finset.range D.height).image
    fun z => D.origin + ((z.1 : ZMod w), (z.2 : ZMod w))

def Rectangle.longest {w : ℕ} (D : Rectangle w) : ℕ := max D.width D.height

def Rectangle.valid {w : ℕ} (D : Rectangle w) : Prop :=
  0 < D.width ∧ 0 < D.height ∧ D.longest ≤ w

def Rectangle.allowed {w : ℕ} (D : Rectangle w) : Prop :=
  D.valid ∧ (D.width = w ∨ 5 * D.width ≤ 4 * w) ∧
    (D.height = w ∨ 5 * D.height ≤ 4 * w)

def Rectangle.expand {w : ℕ} (D : Rectangle w) (r : ℕ) : Rectangle w :=
  ⟨D.origin - ((r : ZMod w), (r : ZMod w)), D.width + 2*r, D.height + 2*r⟩

/-- Layers with inner radius inclusive and outer radius exclusive, at positive radii. -/
def Rectangle.ring {w : ℕ} (D : Rectangle w) (s b : ℕ) : Finset (Site w w) :=
  (D.expand (s+b-1)).sites \ (D.expand (s-1)).sites

def Rectangle.central {w : ℕ} (D : Rectangle w) (r : ℕ) : Finset (Site w w) :=
  D.ring (r/4) (3*r/4-r/4)

def VertexLaw.localError (o : Site v.w v.w) (h u : ℕ) (q : v.Array) : ℝ :=
  (1 / (h : ℝ)^2) * ∑ x ∈ (square o h).filter
    (fun x => Compact.neighbourhood {x} u ⊆ square o h),
    (Bg.tv (marginal (v.given (Finset.univ \ square o h) q) (Compact.neighbourhood {x} u))
      (marginal v.law (Compact.neighbourhood {x} u))).toReal

def VertexLaw.parallel (C c : ℝ) : Prop :=
  ∀ S T : v.Sites, Disjoint S T →
    ∀ o l t, 1 ≤ l → l ≤ v.w → 1 ≤ t →
      S ∪ T ⊆ square o l → CountBandsSeparated t S T →
      jointTV v.law S T ≤ ENNReal.ofReal (C * (2+(l:ℝ))^2 * Real.exp (-c*t))

def Family (X : Type*) [MeasurableSpace X] := ℕ → VertexLaw X

def Family.regular (F : Family X) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ j, 3 ≤ (F j).w ∧ (F j).increments C c ∧ (F j).parallel C c

def Family.selected (F : Family X) : Prop :=
  ∀ u : ℕ, ∀ ε > (0 : ℝ), ∃ h₀ : ℕ, ∀ j h, h₀ ≤ h → 1 ≤ h →
    2*h ≤ (F j).w → ∀ o q, (F j).localError o h u q ≤ ε

def entropy {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y) : ℝ≥0∞ := klDiv μ ν

def rareBound {I Y : Type*} [MeasurableSpace Y] (π ρ : Measure (I → Y))
    (Z : Finset I) (s : ℝ) (p : ℝ≥0∞) : Prop :=
  ∀ E : Set (Z → Y), MeasurableSet E →
    marginal ρ Z E ≤ ENNReal.ofReal (Real.exp (-s)) → marginal π Z E ≤ p

def VertexLaw.siteVariance (μ : Measure v.Array) (f : v.Array → ℝ)
    (z : Site v.w v.w) : ℝ :=
  ∫ q, condVar (probOffSite (fun _ : Site v.w v.w => X) z) f μ q ∂μ

/-- One-site conditional variance bound, P2:L6102–6107. -/
def VertexLaw.resamples (C : ℝ) : Prop :=
  ∀ f : v.Array → ℝ, MemLp f 2 v.law →
    variance f v.law ≤ C*∑ z, v.siteVariance v.law f z

end
end SigmaModel.Gap
