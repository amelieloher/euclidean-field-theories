module

public import SigmaModel.Defs.Plane
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Kernel.Integral

/-!
# b.rp

u.s89.rp-obs uses bond cuts aligned with the observation blocks (L2799). The independent
conditional expectations are bounded measurable half-tests and the bump is reflection
invariant. u.s1415.planeform and u.model.edge use both cuts on even tori and their
plane limits (L285–L291, L6599–L6604). The torus boundary energy is the scalar-product
coupling at L2779, and conditioning on the two fixed rows supplies the site cut.

Use the complex version of the positive tensor expansion. The file
s89/RP.lean, S89.rp and S89.rp_obs, gives the real half-kernel proof and Markov lifting.
There is no estimate constant. The half-test bounds can depend on the tests.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

universe u v w

open scoped InnerProductSpace Topology

/-- Reflection across the two cuts in the first coordinate, through rows for k = 0
and between rows for k = 1. The first retained row is c. -/
def ReflectionPositivity.torusReflect {t w : ℕ} (c : ZMod t) (k : ℕ) (x : Site t w) : Site t w :=
  (2 * c - (k : ZMod t) - x.1, x.2)

/-- For a row cut the fixed rows belong to both halves. -/
def ReflectionPositivity.torusHalf (t w : ℕ) (c : ZMod t) (k : ℕ) : Set (Site t w) :=
  {x | (x.1 - c).val < t / 2 + (1 - k)}

/-- A continuous local half-plane test. At a bond cut the first retained row is 1. -/
def ReflectionPositivity.PlaneTest (k : ℕ) (A : Finset (Site 0 0)) : Prop :=
  ∀ x ∈ A, (k : ℤ) ≤ (x.1 : ℤ)

/-- The half-plane reflection in the line x₁ = k/2. -/
def ReflectionPositivity.planeReflect (k : ℕ) (x : Site 0 0) : Site 0 0 :=
  ((k : ZMod 0) - x.1, x.2)

/-- The coupling of two half-tests across a ferromagnetic cut. -/
noncomputable def ReflectionPositivity.coupledForm {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (B : X → EuclideanSpace ℝ ι) (F G : X → ℂ) : ℂ :=
  ∫ p, star (F p.1) * G p.2 * (Real.exp ⟪B p.1, B p.2⟫_ℝ : ℂ) ∂μ.prod μ

open ReflectionPositivity

/-- Reflection positive cross-cut coupling for u.s89.rp-obs and the bond cut
(L2779, L2799, L6599–L6604). -/
def ReflectionCoupling.Stmt : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (ι : Type v) [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (B : X → EuclideanSpace ℝ ι) (R : ℝ),
    Measurable B → (∀ x, ‖B x‖ ≤ R) →
    let Φ := coupledForm μ B
    ∀ (F G : X → ℂ) (C : ℝ), Measurable F → Measurable G →
      (∀ x, ‖F x‖ ≤ C ∧ ‖G x‖ ≤ C) →
      0 ≤ (Φ F F).re ∧ (Φ F F).im = 0 ∧ ‖Φ F G‖ ^ 2 ≤ (Φ F F).re * (Φ G G).re

/-- Independent conditional observations preserve reflection positivity and Cauchy–Schwarz
for u.s89.rp-obs (L2799–L2803). -/
def ReflectionMarkov.Stmt : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (ι : Type v) [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (B : X → EuclideanSpace ℝ ι) (R : ℝ),
    Measurable B → (∀ x, ‖B x‖ ≤ R) →
    let Φ := coupledForm μ B
    ∀ (Y : Type w) [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
      (f g : Y → ℂ) (C : ℝ), Measurable f → Measurable g →
      (∀ y, ‖f y‖ ≤ C ∧ ‖g y‖ ≤ C) →
      let F := fun x => ∫ y, f y ∂κ x
      let G := fun x => ∫ y, g y ∂κ x
      0 ≤ (Φ F F).re ∧ (Φ F F).im = 0 ∧ ‖Φ F G‖ ^ 2 ≤ (Φ F F).re * (Φ G G).re

/-- The fixed-row reflection for u.s1415.planeform and u.model.edge (L6599–L6604). -/
def ReflectionTorusSite.Stmt : Prop :=
  ∀ (n t w : ℕ) [NeZero t] [NeZero w] (β : ℝ), 0 < n → 0 ≤ β →
    4 ≤ t → 3 ≤ w → Even t →
    ∀ (c : ZMod t),
    ∀ (F : Config (Site t w) n → ℂ) (C : ℝ), Measurable F →
    (∀ q, ‖F q‖ ≤ C) → DependsOn F (torusHalf t w c 0) →
    let a := ∫ q, star (F (q ∘ torusReflect c 0)) * F q ∂torusLaw β t w n
    0 ≤ a.re ∧ a.im = 0

/-- The bond reflection for u.s89.rp-obs and u.s1415.planeform (L2779, L2799, L6599–L6604). -/
def ReflectionTorusBond.Stmt : Prop :=
  ∀ (n t w : ℕ) [NeZero t] [NeZero w] (β : ℝ), 0 < n → 0 ≤ β →
    4 ≤ t → 3 ≤ w → Even t →
    ∀ (c : ZMod t),
    ∀ (F : Config (Site t w) n → ℂ) (C : ℝ), Measurable F →
    (∀ q, ‖F q‖ ≤ C) → DependsOn F (torusHalf t w c 1) →
    let a := ∫ q, star (F (q ∘ torusReflect c 1)) * F q ∂torusLaw β t w n
    0 ≤ a.re ∧ a.im = 0

/-- Exchanging the two periods preserves the torus law. With `ReflectionTorusSite` and
`ReflectionTorusBond` this gives the cuts in the second coordinate used by the chessboard estimate. -/
def TorusLawSwap.Stmt : Prop :=
  ∀ (t w n : ℕ) [NeZero t] [NeZero w] (β : ℝ), 0 < n →
    MeasurePreserving (fun (q : Config (Site t w) n) (x : Site w t) => q (x.2, x.1))
      (torusLaw β t w n) (torusLaw β w t n)

/-- Local limit of the square torus laws along a given sequence of sides (L6582–L6585). For the
periodic plane limit of Defs/Plane every such sequence with sides at least three is allowed. -/
def ReflectionPositivity.IsTorusLimitAlong (n : ℕ) (β : ℝ) (R : ℕ → ℕ) [∀ k, NeZero (R k)]
    (μ : Measure (Config (Site 0 0) n)) : Prop :=
  ∀ (A : Finset (Site 0 0)) (f : C(Config A n, ℝ)),
    Tendsto (fun k => ∫ q, f (fun x => q (toTorus (R k) x)) ∂torusLaw β (R k) (R k) n) atTop
      (𝓝 (∫ q, f (fun x => q x) ∂μ))

/-- The site or bond reflection form for a test on the specified finite set. -/
noncomputable def ReflectionPositivity.planeForm {n : ℕ}
    (μ : Measure (Config (Site 0 0) n)) (k : ℕ) (A : Finset (Site 0 0))
    (F : Config A n → ℂ) : ℂ :=
  ∫ q, star (F (fun x => q (planeReflect k x))) * F (fun x => q x) ∂μ

/-- Continuous tests, limits along any sequence of even sides (L6582–L6604). -/
def ReflectionPlaneContinuous.Stmt : Prop :=
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 ≤ β →
    ∀ (R : ℕ → ℕ) [∀ k, NeZero (R k)], Tendsto R atTop atTop → (∀ k, Even (R k)) →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ],
    IsTorusLimitAlong n β R μ →
    ∀ (k : ℕ), k ≤ 1 → ∀ (A : Finset (Site 0 0)), PlaneTest k A →
    ∀ F : C(Config A n, ℂ), 0 ≤ (planeForm μ k A F).re ∧ (planeForm μ k A F).im = 0

/-- The extension from continuous to bounded measurable local tests (L285–L291, L6599–L6604). -/
def ReflectionPlaneExtension.Stmt : Prop :=
  ∀ (n : ℕ) (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ]
    (k : ℕ) (A : Finset (Site 0 0)),
    (∀ F : C(Config A n, ℂ), 0 ≤ (planeForm μ k A F).re ∧ (planeForm μ k A F).im = 0) →
    ∀ (F : Config A n → ℂ) (C : ℝ), Measurable F → (∀ q, ‖F q‖ ≤ C) →
    0 ≤ (planeForm μ k A F).re ∧ (planeForm μ k A F).im = 0

/-- Bounded measurable tests, limits along any sequence of even sides (L6582–L6604). -/
def ReflectionPlane.Stmt : Prop :=
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 ≤ β →
    ∀ (R : ℕ → ℕ) [∀ k, NeZero (R k)], Tendsto R atTop atTop → (∀ k, Even (R k)) →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ],
    IsTorusLimitAlong n β R μ →
    ∀ (k : ℕ), k ≤ 1 → ∀ (A : Finset (Site 0 0)), PlaneTest k A →
    ∀ (F : Config A n → ℂ) (C : ℝ), Measurable F → (∀ q, ‖F q‖ ≤ C) →
    0 ≤ (planeForm μ k A F).re ∧ (planeForm μ k A F).im = 0

/-- The two reflection forms of Defs/Plane: the form itself, and the form of the unit translate
(L285–L291, L6599–L6604). -/
def ReflectionPlaneForm.Stmt : Prop :=
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 ≤ β →
    ∀ (R : ℕ → ℕ) [∀ k, NeZero (R k)], Tendsto R atTop atTop → (∀ k, Even (R k)) →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ],
    IsTorusLimitAlong n β R μ → ∀ F : Config (Site 0 0) n → ℝ, IsHalfLocal F →
    0 ≤ reflForm μ F F ∧ 0 ≤ reflForm μ F (fun q => F (shiftOne q))

end SigmaModel.Bg
