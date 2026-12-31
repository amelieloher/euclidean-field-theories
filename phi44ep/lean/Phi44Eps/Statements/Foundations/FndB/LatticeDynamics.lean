module

public import Phi44Eps.Defs.P1b.Langevin
public import Phi44Eps.Defs.P1b.CriticalDynamicsDefs
public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Statements.Foundations.P1a.Kernels

/-!
# The Langevin equation on `ℤ³` with a long-range interaction

Background for Section 15.5 (paper `paper/phi44eps.tex`, lines 5661–5713; survey rows B4, B5). Everything is a statement on single paths of the noise. The paper takes the solution on `ℤ³` as a limit of tori on a probability space
of Skorokhod, and shows with the theorem of Yamada and Watanabe [Kurtz, Theorem 1.5] that it is a function of the initial field and the noise. Here the solution is constructed for every initial field and every path of
the noise which are summable with the weight `ϱ(x) = (1+|x|)^{-3-α}`, and `LatticeLangevinWellPosed.partMeasurable` says that it is a measurable function of them. So no theorem of Skorokhod or of Yamada and Watanabe is
needed, and `IsWellPosedLangevin` (S15) follows for every initial law with bounded first moments.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Phi44Eps

/-- The weight `ϱ(x) = (1 + |x|)^{-3-α}` (line 5666). -/
def dynamicsWeight (ε : ℝ) (x : Site) : ℝ := (1 + siteNorm x) ^ (-(3 + alphaExp ε))

/-- **The weight and the interaction** (e.vol.weight, line 5668). Paper: "`cϱ(x) ≤ J(x) ≤ Cϱ(x)` and `∑_{x≠y} ϱ(x)J(x-y) ≤ Cϱ(y)`", with `J(x) = -A(0,x)` for `x ≠ 0`. The weight is summable, uniformly in `ε`. -/
def InteractionWeight.Stmt : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ ε ∈ Icc (0 : ℝ) (1 / 5), Summable (dynamicsWeight ε) ∧ ∑' x, dynamicsWeight ε x ≤ C ∧
    (∀ x : Site, x ≠ 0 → c * dynamicsWeight ε x ≤ -latticeInteraction ε 0 x ∧ -latticeInteraction ε 0 x ≤ C * dynamicsWeight ε x) ∧
    ∀ y : Site, Summable (fun x => if x = y then 0 else dynamicsWeight ε x * -latticeInteraction ε x y) ∧
      ∑' x, (if x = y then 0 else dynamicsWeight ε x * -latticeInteraction ε x y) ≤ C * dynamicsWeight ε y

/-- **The comparison of two solutions** (e.vol.cone, line 5678), integrated in time. Paper: "At a site where the two noises agree they cancel in the equation for `φ - φ'`, and the cubic term does not increase `δ`. Hence
`∂ₜδ(t,x) ≤ ∑_{y≠x} J(x-y) δ(t,y) + |λ| δ(t,x) + |λ-λ'| |φ'(t,x)|`."

Form. For any countable set of sites and any interaction with `A(x,x) ≥ 0`, and at one site `x` at which the noises agree. The signs of the other entries do not matter with `|A(x,y)|`. The function of the time under the integral is
asserted to be integrable. -/
def LangevinComparison.Stmt : Prop :=
  ∀ (X : Type) [Countable X] [DecidableEq X] (A : X → X → ℝ) (m m' g : ℝ) (w w' : X → ℝ≥0 → ℝ) (u u' : ℝ≥0 → X → ℝ), 0 ≤ g → IsLangevinPath A m g w u → IsLangevinPath A m' g w' u' →
    ∀ x : X, 0 ≤ A x x → w x = w' x → ∀ t : ℝ≥0,
      let v : ℝ → ℝ := fun s => ∑' y, (if y = x then 0 else |A x y| * |u s.toNNReal y - u' s.toNNReal y|) + |m| * |u s.toNNReal x - u' s.toNNReal x| + |m - m'| * |u' s.toNNReal x|
      IntervalIntegrable v volume 0 t ∧ |u t x - u' t x| ≤ |u 0 x - u' 0 x| + ∫ s in (0 : ℝ)..t, v s

/-- **Gronwall's lemma for integrable functions** (background; lines 5695 and 5705). Mathlib has it for continuous functions. -/
def IntegralGronwall.Stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a C T : ℝ), 0 ≤ C → IntegrableOn f (Icc 0 T) → (∀ t ∈ Icc 0 T, f t ≤ a + C * ∫ s in (0 : ℝ)..t, f s) → ∀ t ∈ Icc 0 T, f t ≤ a * Real.exp (C * t)

/-- A field which is summable with the weight `ϱ`. -/
def IsWeightedField (ε : ℝ) (φ : Field) : Prop := Summable fun x => dynamicsWeight ε x * |φ x|

/-- A path of the noise on `ℤ³`: it starts at zero, it is continuous at every site, and its maxima over bounded time intervals are summable with the weight `ϱ`. Almost every path of the white noise is of this kind. -/
structure IsWeightedDriver (ε : ℝ) (w : Site → ℝ≥0 → ℝ) : Prop where
  zero : ∀ x, w x 0 = 0
  continuous : ∀ x, Continuous (w x)
  summable : ∀ T : ℝ≥0, Summable fun x => dynamicsWeight ε x * ⨆ t : Icc (0 : ℝ≥0) T, |w x t|

/-- **The equation on `ℤ³` has exactly one solution for every path of the noise** (Steps 1 to 3 of the proof of Proposition 15.6, lines 5692–5712). For every real mass, every `0 ≤ g < ∞`, every initial field and every path of the noise in
the classes above. The solution lies in the same class: the maxima over bounded time intervals are summable with the weight.

Uniqueness is Step 1 of the paper, in the class of all solutions `IsLangevinPath`. For the existence one solves the equation in boxes, with no interaction with the outside; there `max(|u - √2w|, √2 max|w|)` grows at most
linearly in the solution, because the cubic term decreases `|u - √2w|` where it is larger than `√2|w|`. So no power of the noise enters. -/
def LatticeLangevinWellPosed.partPath.Stmt : Prop :=
  ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ m g : ℝ, 0 ≤ g → ∀ (u₀ : Field) (w : Site → ℝ≥0 → ℝ), IsWeightedField ε u₀ → IsWeightedDriver ε w →
    ∃ u : ℝ≥0 → Field, (u 0 = u₀ ∧ IsLangevinPath (latticeInteraction ε) m g w u) ∧ (∀ u', u' 0 = u₀ → IsLangevinPath (latticeInteraction ε) m g w u' → u' = u) ∧
      ∀ T : ℝ≥0, (∀ x, BddAbove (range fun t : Icc (0 : ℝ≥0) T => |u t x|)) ∧ Summable fun x => dynamicsWeight ε x * ⨆ t : Icc (0 : ℝ≥0) T, |u t x|

/-- **The solution is a measurable function of the initial field and the noise** (replaces the theorem of Yamada and Watanabe, line 5711). The σ-algebras are the product σ-algebras. Outside the classes above the function has no meaning. -/
def LatticeLangevinWellPosed.partMeasurable.Stmt : Prop :=
  ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ m g : ℝ, 0 ≤ g → ∃ Φ : Field × (Site → ℝ≥0 → ℝ) → ℝ≥0 → Field, (∀ t, Measurable fun p => Φ p t) ∧
    ∀ (u₀ : Field) (w : Site → ℝ≥0 → ℝ), IsWeightedField ε u₀ → IsWeightedDriver ε w → Φ (u₀, w) 0 = u₀ ∧ IsLangevinPath (latticeInteraction ε) m g w (Φ (u₀, w))

/-- **Almost every path is in the class** (background). A white noise on `ℤ³` is almost surely a driver as above, and a random field with bounded first moments is almost surely summable with the weight. -/
def WeightedDriverOfNoise.Stmt : Prop :=
  ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    (∀ W : Site → ℝ≥0 → Ω → ℝ, IsSiteNoise W P → ∀ᵐ ω ∂P, IsWeightedDriver ε (noisePath W ω)) ∧
    ∀ (φ : Ω → Field) (M : ℝ), Measurable φ → (∀ x, ∫⁻ ω, ‖φ ω x‖ₑ ∂P ≤ .ofReal M) → ∀ᵐ ω ∂P, IsWeightedField ε (φ ω)

/-- **A path on the torus is a periodic path on `ℤ³`** (background for Proposition 15.6, line 5674: "As a periodic field on `ℤ³` the solution satisfies (e.langevin) with the mass `λ` and a periodic noise."). Used in Steps 1 and 2 of the proof (5692–5712), which compare
torus solutions with solutions on `ℤ³`. It follows from `TorusKernelPeriodisation.Stmt`. -/
def PeriodicLangevinPath.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (n : ℕ) [NeZero n] (m g : ℝ) (w : TorusSite n → ℝ≥0 → ℝ) (u : ℝ≥0 → TorusField n),
    IsLangevinPath (torusInteraction n ε) m g w u ↔
      IsLangevinPath (latticeInteraction ε) m g (fun x => w (torusProj n x)) (fun t x => u t (torusProj n x))

end Phi44Eps
