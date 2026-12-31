module

public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Defs.Gradient
public import SigmaModel.Statements.Bg.Laws.CondTower
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# b.fibred-l2, u.s1213.measurable

Conditional operators as a function of the exterior (paper, L239–L246, L4753–L4756, L4921–L4926,
L5633–L5647). The exterior is a point of an arbitrary measurable space `X`, so the plane and
unnormalised exterior weights are included, and the conditional laws are a kernel. The conditional
minimal pair at `η` is `minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) (W η))`, a formula and not a
measurable choice. Two facts replace the direct integral of the conditional operators:

* every conditional quantity is a measurable function of `η`, since it is a supremum over one
  countable family of smooth tests (`FibreMeasurable`);
* the integral of the conditional minimum against any exterior weight is the supremum of the global
  dual functional over tests which are smooth on the fibres and depend measurably on `η`
  (`FibreDual`). The weight is a part of the measure `m`; so the exterior weights commute with the
  conditional residuals.

Users: x.s1213.norm, e.cost.low, l.cost.labels, u.s1213.additive, e.scr.fix, t.cost, e.point.dual.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

/-- u.s1213.measurable. The conditional minimum, the pairings with a measurable field, the site
energies and the pairings of two labels are measurable functions of the exterior. A field which is
not square integrable on a fibre has the class zero there. Only finiteness of the laws is used. -/
def FibreMeasurable.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (X : Type) [MeasurableSpace X]
    (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ], (∀ η, IsFiniteMeasure (κ η)) →
    ∀ (w : ι → ℝ) (W : X × Config ι n → Idx ι n p → 𝕜), Measurable W →
    let m := fun η => minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) fun q => W (η, q))
    Measurable (fun η => ‖m η‖) ∧ Measurable (fun η => ‖(m η).fst‖) ∧
    (∀ W' : X × Config ι n → Idx ι n p → 𝕜, Measurable W' →
      Measurable fun η => ⟪cls (κ η) fun q => W' (η, q), (m η).fst⟫_𝕜) ∧
    ∀ W' : X × Config ι n → Idx ι n (p + 1) → 𝕜, Measurable W' →
      Measurable fun η => ⟪cls (κ η) fun q => W' (η, q), (m η).snd⟫_𝕜

/-- The pairings of two labels of the conditional minimal pair (L5410–L5414) are measurable. -/
def FibreLabelsMeasurable.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (X : Type) [MeasurableSpace X]
    (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ], (∀ η, IsFiniteMeasure (κ η)) →
    ∀ (w : ι → ℝ) (W : X × Config ι n → Idx ι n (p + 1) → 𝕜), Measurable W →
    let m := fun η => minPair (extGraph 𝕜 (κ η) w (p + 1)) (cls (κ η) fun q => W (η, q))
    ∀ x y : ι, Measurable (fun η => sitePair (m η).fst x y) ∧
      Measurable (fun η => sitePair (m η).snd x y) ∧
      Measurable (fun η => siteEnergy (m η).fst x) ∧ Measurable fun η => siteEnergy (m η).snd x

/-- The value of the dual functional of the conditional minimum at the smooth form `a`. -/
noncomputable def fibreDual {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {n p : ℕ}
    (ν : Measure (Config ι n)) (w : ι → ℝ) (W : Config ι n → Idx ι n p → 𝕜) (a : Smooth 𝕜 ι n p) :
    ℝ :=
  2 * RCLike.re ⟪cls ν W, cls ν a.val⟫_𝕜 - ‖cls ν a.val‖ ^ 2 - ‖cls ν (a.ext w)‖ ^ 2

/-- b.fibred-l2: the integral of the conditional minimum is the supremum of the integrated dual
functional over finitely many smooth forms chosen by a measurable function of the exterior. For an
exterior weight `v ≥ 0` take the measure `m.withDensity v`. -/
def FibreDual.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (X : Type) [MeasurableSpace X]
    (κ : Kernel X (Config ι n)) [IsFiniteKernel κ] (m : Measure X) [IsFiniteMeasure m]
    (w : ι → ℝ) (W : X × Config ι n → Idx ι n p → 𝕜), Measurable W →
    Integrable (fun z => ∑ I, ‖W z I‖ ^ 2) (m.compProd κ) →
    Integrable (fun η => ‖minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) fun q => W (η, q))‖ ^ 2) m ∧
    (∀ a : Smooth 𝕜 ι n p, Integrable (fun η => fibreDual (κ η) w (fun q => W (η, q)) a) m) ∧
    IsLUB {c : ℝ | ∃ (N : ℕ) (a : Fin (N + 1) → Smooth 𝕜 ι n p) (σ : X → Fin (N + 1)),
        Measurable σ ∧ c = ∫ η, fibreDual (κ η) w (fun q => W (η, q)) (a (σ η)) ∂m}
      (∫ η, ‖minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) fun q => W (η, q))‖ ^ 2 ∂m)

/-- The conditional minimal pairs of a square integrable field are the restrictions of measurable
fields in the exterior and the spins together. The field is the Riesz representative of the bounded
functional `W' ↦ ∫ ⟨W', Y_η⟩ dm` on the square integrable fields of `m ⊗ κ`. -/
def FibreField.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (X : Type) [MeasurableSpace X]
    (κ : Kernel X (Config ι n)) [IsFiniteKernel κ] (m : Measure X) [IsFiniteMeasure m]
    (w : ι → ℝ) (W : X × Config ι n → Idx ι n p → 𝕜), Measurable W →
    Integrable (fun z => ∑ I, ‖W z I‖ ^ 2) (m.compProd κ) →
    let P := fun η => minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) fun q => W (η, q))
    ∃ (Y : X × Config ι n → Idx ι n p → 𝕜) (T : X × Config ι n → Idx ι n (p + 1) → 𝕜),
      Measurable Y ∧ Measurable T ∧
      ∀ᵐ η ∂m, IsClass (P η).fst (fun q => Y (η, q)) ∧ IsClass (P η).snd fun q => T (η, q)

/-- Restriction of a smooth form to the spins at the sites `s k`, the other spins fixed: the
components with labels in the range of `s` are again those of a smooth form, and `d` restricts to
`d` in these spins. It is the pullback by an affine map. Used for the subdivision of a region. -/
def SmoothFormFix.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι κ : Type) [Fintype ι] [Fintype κ] (n p : ℕ) (s : κ → ι),
    Function.Injective s → ∀ (ζ : Config ι n) (e : Config κ n → Config ι n),
      (∀ r k, e r (s k) = r k) → (∀ r x, x ∉ Set.range s → e r x = ζ x) →
      ∀ a : Smooth 𝕜 ι n p, ∃ b : Smooth 𝕜 κ n p,
        (∀ r I, b.val r I = a.val (e r) fun k => (s (I k).1, (I k).2)) ∧
        ∀ (w : ι → ℝ) (r : Config κ n) (J : Idx κ n (p + 1)),
          b.ext (w ∘ s) r J = a.ext w (e r) fun k => (s (J k).1, (J k).2)

/-- An element of the gradient graph of a law with the Gibbs property restricts to elements of the
conditional graphs, for almost every exterior. The sites may be infinitely many. A subsequence of
the approximating local functions converges on almost every fibre. -/
def GradientFibre.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (Q : Finset (Site t w)), μ.bind (condUpdate β Q) = μ →
    ∀ (F : FunL2 μ) (d : FormL2 μ), WithLp.toLp 2 (F, d) ∈ gradGraph μ →
      ∀ᵐ η ∂μ, let ν := condLaw β Q η
        let f := fun q => funArr (F (glue Q q η))
        let g := fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i
        IsClass (cls ν f) f ∧ IsClass (cls ν g) g ∧
          WithLp.toLp 2 (cls ν f, cls ν g) ∈ extGraph ℂ ν (fun _ => 1) 0

end SigmaModel.Bg
