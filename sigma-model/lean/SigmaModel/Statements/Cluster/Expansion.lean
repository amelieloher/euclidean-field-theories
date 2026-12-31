module

public import SigmaModel.Defs.Cluster.Reversal
public import SigmaModel.Statements.Cluster.Grid

/-!
# Expansion of the finite label law
u.s1415.expansion, L6169–L6175, with the density change at L6151.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- u.s1415.expansion, L6169. Input: ScreenLabelEnergy.Stmt.
The identity and locality are finite calculations in the chosen insertion order. -/
def ScreenIncrement.Stmt : Prop :=
  ∀ (a b : ℕ) [NeZero a] [NeZero b], 3 ≤ a → 3 ≤ b →
    ∀ (e : Site a b ≃ Fin (Fintype.card (Site a b))) (F : ScreenLabels (Site a b) → ℝ),
    (∀ k g, F (screenShift k g) = F g) →
    (∃ (C : ℝ) (f : Site a b → ScreenLabels (Site a b) → ℝ),
      (∀ g, F g = C + ∑ v, f v g) ∧
      ∀ v g h, (∀ x ∈ screenCorners v, g x = h x) → f v g = f v h) →
    let W := screenIncrement e F
    (∀ g, ∑ v, W v g = F g - F 0) ∧
    (∀ v k g, W v (screenShift k g) = W v g) ∧
    (∀ v g h, (∀ x ∈ screenUnitBall v, g x = h x) → W v g = W v h) ∧
    ∀ v ε, 0 ≤ ε → ¬ screenBadAt F ε v → ∀ g, |W v g| ≤ ε

/-- u.s1415.expansion, L6171. Input: ScreenIncrement.Stmt for the good bound.
The finite products and minimum are measurable in the parameters when their
real inputs are measurable. Each possible selected set has a measurable fiber. -/
def ScreenSelectionMeasurable.Stmt : Prop :=
  ∀ {Ω V : Type} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (W : Ω → V → ScreenLabels V → ℝ),
    (∀ v g, Measurable fun q => W q v g) →
    (∀ v g, Measurable fun q => screenSelectProb (W q) g v) ∧
    (∀ g J, MeasurableSet {p : Ω × (V → ℝ) |
      screenSelected (screenSelectProb (W p.1) g) p.2 = J}) ∧
    (letI : MeasurableSpace (ScreenLabels V) := ⊤
     letI : MeasurableSpace (Finset V) := ⊤
     Measurable fun p : (Ω × ScreenLabels V) × (V → ℝ) =>
       screenSelected (screenSelectProb (W p.1.1) p.1.2) p.2) ∧
    (∀ J g, Measurable fun q => screenPosteriorWeight (W q) J g) ∧
    ∀ (F : Ω → ScreenLabels V → ℝ) (e : V ≃ Fin (Fintype.card V)),
      (∀ g, Measurable fun q => F q g) →
      ∀ v g, Measurable fun q => screenIncrement e (F q) v g

/-- u.s1415.expansion, L6171–L6174. The inputs are deterministic increment
values. Uniforms have unit mass, so the measurable event uses a finite measure.
The exponential times its probability is the unnormalised posterior weight. -/
def ScreenSelectionWeight.Stmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (W : V → ScreenLabels V → ℝ),
    (∀ v g, 0 ≤ screenSelectProb W g v ∧ screenSelectProb W g v ≤ 1) ∧
    (∀ v ε, 0 ≤ ε → (∀ g, |W v g| ≤ ε) → ∀ g, screenSelectProb W g v ≤ 2 * ε) ∧
    ∀ (J : Finset V) (g : ScreenLabels V),
      0 ≤ screenPosteriorWeight W J g ∧
      Real.exp (∑ v, W v g) *
        ((screenUniforms V) {U | screenSelected (screenSelectProb W g) U = J}).toReal =
          screenPosteriorWeight W J g

/-- u.s1415.expansion, L6174–L6175. Input: ScreenIncrement.Stmt.
Each local factor is invariant under the flip on components it meets.
The resulting reindexing acts even on label assignments of zero weight. -/
def ScreenPosteriorSymmetry.Stmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (ball : V → Finset V)
    (W : V → ScreenLabels V → ℝ),
    (∀ v k g, W v (screenShift k g) = W v g) →
    (∀ v g h, (∀ x ∈ ball v, g x = h x) → W v g = W v h) →
    ∀ J C : Finset V, ∃ T : ScreenLabels V ≃ ScreenLabels V,
      (∀ g, T g = screenFlip ball J C g) ∧
      ∀ g, screenPosteriorWeight W J (T g) = screenPosteriorWeight W J g

/-- u.s1415.expansion, L6151 and L6169–L6175. Inputs: ScreenGridMarginal.Stmt,
ScreenLabelAction.Stmt, ScreenIncrement.Stmt, ScreenSelectionMeasurable.Stmt,
ScreenSelectionWeight.Stmt and Bg.TorusDisintegration.Stmt.
A slice fixes the initial label g and the selected set J. The law of the
remaining spins is the explicit conditional update given the rotated grid.
The integrand on the right is integrable, so the slices can be summed over g under the
integral, which `t.scr.decay` needs. -/
def ScreenJointSelection.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
      (e : Site a b ≃ Fin (Fintype.card (Site a b))),
    let G := screenGrid o S Finset.univ
    let F := fun σ => screenLogWeight hn β o S η σ
    let W := fun σ => screenIncrement e (F σ)
    ∀ (g : ScreenLabels (Site a b)) (J : Finset (Site a b))
      (A : Set (Config G n)) (f : Config (Site t w) n → ℝ),
    MeasurableSet A → Measurable f → (∃ M : ℝ, ∀ q, |f q| ≤ M) →
    let base := fun q => screenRotate hn o S G g true (G.restrict q)
    let μ := (torusLaw β t w n).prod (screenUniforms (Site a b))
    let D := (Fintype.card (ScreenLabels (Site a b)) : ℝ)
    let slice := fun σ => Real.exp (F σ 0) / D * screenPosteriorWeight (W σ) J g *
      (∫ q, f q ∂(screenSpinFiber hn β o S η σ g))
    MeasurableSet {p : Config (Site t w) n × (Site a b → ℝ) |
      base p.1 ∈ A ∧ screenSelected (screenSelectProb (W (base p.1)) g) p.2 = J} ∧
    Integrable slice (productUnif G n) ∧
    (∫ p, {p | base p.1 ∈ A ∧
      screenSelected (screenSelectProb (W (base p.1)) g) p.2 = J}.indicator
        (fun p => f p.1 / D) p ∂μ) = ∫ σ in A, slice σ ∂(productUnif G n)

/-- u.s1415.expansion, L6171–L6175. Inputs: ScreenJointSelection.Stmt and
ScreenSelectionWeight.Stmt. Positive total weight is the domain of the
conditional law. For a fixed transformed grid and selected set the mixture
of the Gibbs fibers is a probability and integrates bounded measurable tests. -/
def ScreenSpinPosteriorLaw.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
      (e : Site a b ≃ Fin (Fintype.card (Site a b)))
      (σ : Config (screenGrid o S Finset.univ) n) (J : Finset (Site a b)),
    let W := screenIncrement e (screenLogWeight hn β o S η σ)
    let Z := ∑ g, screenPosteriorWeight W J g
    0 < Z →
    let ν := screenSpinPosterior hn β o S η e σ J
    IsProbabilityMeasure ν ∧
    ∀ f : Config (Site t w) n → ℝ, Measurable f → (∃ M : ℝ, ∀ q, |f q| ≤ M) →
      (∫ q, f q ∂ν) =
        (∑ g, screenPosteriorWeight W J g * ∫ q, f q ∂(screenSpinFiber hn β o S η σ g)) / Z

end SigmaModel
