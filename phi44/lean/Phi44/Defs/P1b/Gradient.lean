module

public import Phi44.Defs.Lattice
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# `L²(μ)`, the closed gradient, the projection `Π` and the operator `ℬ` (paper, lines 245–270)

Everything here is generic: `μ` is any measure on the fields `Field = ℝ^{ℤ⁴}` (in the paper, the law of the critical field,
line 245). Line 227: "let `∂` be the closure in `L²(μ)` of the gradient on smooth functions of finitely many spins. Let `‖·‖` be
the norm of `L²(μ)`, and also of `ℓ²(ℤ⁴)` and of `L²(μ;ℓ²(ℤ⁴))`, and let `Π` be the orthogonal projection of `L²(μ)` on the
closed span of the spins." Lines 229–233 define the form `F ↦ ‖∂F − 𝔼[∂F]‖²` on `dom ∂ ∩ ker Π` and its self-adjoint
operator `ℬ` in `ker Π`.

Encodings.
* `L2 μ = Lp ℝ 2 μ`, `Ell2 = ℓ²(ℤ⁴)` (Mathlib's `lp`), `VecL2 μ = L²(μ; ℓ²(ℤ⁴))`; real spaces (the inequalities of Theorem E
  for complex `F` follow from those for its real and imaginary parts, since `∂`, `Π`, `𝔼` and `ℬ` are real operators).
* "Smooth functions of finitely many spins": `F(φ) = f(φ(s₁), …, φ(sₙ))` with `f` smooth with compact support
  (`IsSmoothCylinder`). For a probability measure the closure is the same with bounded derivatives instead of compact support
  (multiply by `χ(·/k)`), and, when the spins have all moments, with any smooth `f` such that `F, ∂F ∈ L²`.
* The closure of the gradient is encoded by its GRAPH, `gradGraph μ`, the closure in `L²(μ) × L²(μ;ℓ²)` of the pairs
  `(F, ∂F)`. This needs no closability: "`F ∈ dom ∂` and `∂F = V`" is `(F, V) ∈ gradGraph μ`. Closability (the graph is the
  graph of an operator) is the background statement `Phi44.CriticalGradientClosable.Stmt`, and is also a conjunct of Theorem E.
* `ℬ` is encoded by its graph too (`SlowOperatorApply μ F H`: `F ∈ dom ℬ` and `ℬF = H`), by the defining relation of the
  operator of a form (Kato's first representation theorem): `F` in the form domain, `H` in the closure of the form domain, and
  `q(F, G) = ⟨H, G⟩` for every `G` in the form domain. No existence or choice is involved.
* The mobility `η_∞` is the infimum of line 270 (`mobility`), a literal `sInf` (junk `0` on an empty set); the statements that
  read it assert `η_∞ > 0`, which forces the set to be nonempty.
* That `SlowOperatorApply` is the graph of the self-adjoint operator `ℬ` of the paper (the form domain is dense in `ker Π`, the
  form is closed, the resolvent exists) is the background `Phi44.CriticalSlowForm.Stmt`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Phi44

variable (μ : Measure Field)

/-- `L²(μ)`, real. -/
abbrev L2 := Lp ℝ 2 μ

/-- `ℓ²(ℤ⁴)`, real. -/
abbrev Ell2 := lp (fun _ : Site => ℝ) 2

/-- The vector fields `L²(μ; ℓ²(ℤ⁴))`. -/
abbrev VecL2 := Lp Ell2 2 μ

/-- `F` is a smooth function of finitely many spins with compact support: `F(φ) = f(φ(s₁), …, φ(sₙ))` (line 245). -/
def IsSmoothCylinder (F : Field → ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Site) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ F = fun φ => f fun i => φ (s i)

/-- The partial derivative `∂ₓF(φ)` of a function of the field in the spin at `x`. -/
noncomputable def spinPartial (F : Field → ℝ) (x : Site) (φ : Field) : ℝ :=
  deriv (fun r : ℝ => F (Function.update φ x (φ x + r))) 0

/-- The pairs `(F, ∂F)` in `L²(μ) × L²(μ;ℓ²)` of the smooth functions of finitely many spins (classes of representatives). -/
def cylinderGraph : Set (L2 μ × VecL2 μ) :=
  {p | ∃ F, IsSmoothCylinder F ∧ (p.1 : Field → ℝ) =ᵐ[μ] F ∧
    ∀ᵐ φ ∂μ, ∀ x, (p.2 φ : Site → ℝ) x = spinPartial F x φ}

/-- The graph of the closed gradient `∂` (line 245): the closure of the graph of the gradient on smooth functions of finitely
many spins. `(F, V) ∈ gradGraph μ` means `F ∈ dom ∂` and `∂F = V`. -/
noncomputable def gradGraph : Submodule ℝ (L2 μ × VecL2 μ) :=
  (Submodule.span ℝ (cylinderGraph μ)).topologicalClosure

/-- The closure of the gradient is an operator: no pair `(0, V)` with `V ≠ 0` in its graph. -/
def GradientClosable : Prop :=
  ∀ V : VecL2 μ, ((0 : L2 μ), V) ∈ gradGraph μ → V = 0

/-- The domain of `∂`. -/
noncomputable def gradDomain : Submodule ℝ (L2 μ) :=
  (gradGraph μ).map (LinearMap.fst ℝ (L2 μ) (VecL2 μ))

/-- The mean `𝔼[V] ∈ ℓ²(ℤ⁴)` of a vector field, for a finite measure (a Bochner integral; `V ∈ L²(μ; ℓ²) ⊆ L¹` since `μ` is
finite, so no junk value). -/
noncomputable def meanGrad [IsFiniteMeasure μ] (V : VecL2 μ) : Ell2 :=
  ∫ φ, V φ ∂μ

/-- `V − 𝔼[V]`, the vector field with its mean removed (line 249). -/
noncomputable def centredField [IsFiniteMeasure μ] (V : VecL2 μ) : VecL2 μ :=
  V - Lp.const 2 μ (meanGrad μ V)

/-- The spins `φ(x)` as elements of `L²(μ)` (those that are square integrable). -/
def spinSet : Set (L2 μ) :=
  {F | ∃ x : Site, (F : Field → ℝ) =ᵐ[μ] fun φ => φ x}

/-- The closed span of the spins (line 245). -/
noncomputable def spinSpan : ClosedSubmodule ℝ (L2 μ) :=
  (Submodule.span ℝ (spinSet μ)).closure

/-- `Π`, the orthogonal projection of `L²(μ)` on the closed span of the spins (line 245). -/
noncomputable def linearPart : L2 μ →L[ℝ] L2 μ :=
  (spinSpan μ).toSubmodule.starProjection

/-- The form domain `dom ∂ ∩ ker Π` of the form `F ↦ ‖∂F − 𝔼[∂F]‖²` (line 251). -/
noncomputable def slowFormDomain : Submodule ℝ (L2 μ) :=
  gradDomain μ ⊓ (spinSpan μ).toSubmoduleᗮ

/-- `F ∈ dom ℬ` and `ℬF = H`, where `ℬ` is the operator in `ker Π` of the form `q(F) = ‖∂F − 𝔼[∂F]‖²` (lines 247–251):
`F` lies in the form domain, `H` in its closure, and `q(F, G) = ⟨H, G⟩` for every `G` of the form domain, where
`q(F, G) = ⟨∂F − 𝔼[∂F], ∂G − 𝔼[∂G]⟩` is the polar form. When the gradient is closable (`GradientClosable`) and the form is
closed and densely defined in `ker Π` (line 251), this is the graph of the self-adjoint operator of the form. -/
def SlowOperatorApply [IsFiniteMeasure μ] (F H : L2 μ) : Prop :=
  F ∈ (spinSpan μ).toSubmoduleᗮ ∧ H ∈ (slowFormDomain μ).topologicalClosure ∧
    ∃ V : VecL2 μ, (F, V) ∈ gradGraph μ ∧
      ∀ G W, (G, W) ∈ gradGraph μ → G ∈ (spinSpan μ).toSubmoduleᗮ →
        ⟪centredField μ V, centredField μ W⟫_ℝ = ⟪H, G⟫_ℝ

/-- `F` lies in the range of the spectral projection of `ℬ` on `[0, a]` (line 251), for `a ≥ 0`: `F ∈ dom ℬⁿ` and
`‖ℬⁿF‖ ≤ aⁿ‖F‖` for every `n` (with `u n = ℬⁿF`). For a nonnegative self-adjoint `ℬ` this is the range of `1_{[0,a]}(ℬ)`:
`‖ℬⁿF‖² = ∫ λ^{2n} dμ_F(λ)`, which is at most `a^{2n}‖F‖²` for all `n` if and only if the spectral measure `μ_F` of `F` gives no
mass to `(a, ∞)`. A choice-free encoding of the class of (e.BL) in Theorem E. It is contained in the class
`‖ℬF‖ ≤ a‖F‖` (`Phi44.InSlowSpectralRange.exists_slowOperatorApply`), which the paper's proof uses (line 5056). -/
def InSlowSpectralRange [IsFiniteMeasure μ] (a : ℝ) (F : L2 μ) : Prop :=
  ∃ u : ℕ → L2 μ, u 0 = F ∧ ∀ n, SlowOperatorApply μ (u n) (u (n + 1)) ∧ ‖u n‖ ≤ a ^ n * ‖F‖

/-- The ratios `‖∂F‖² / ‖∂ΠF‖²` over `F ∈ dom ∂` with `∂ΠF ≠ 0` (line 270). -/
def mobilityRatios : Set ℝ :=
  {r | ∃ F V W, (F, V) ∈ gradGraph μ ∧ (linearPart μ F, W) ∈ gradGraph μ ∧ W ≠ 0 ∧ r = ‖V‖ ^ 2 / ‖W‖ ^ 2}

/-- The mobility `η_∞` of the measure `μ` (line 270): the infimum of `‖∂F‖²/‖∂ΠF‖²` over all `F` in the domain of `∂` with
`∂ΠF ≠ 0`, "a number which depends on the measure alone". The set is bounded below by `0`; it is nonempty as soon as some spin
is square integrable with nonzero gradient (for the critical field, `F = φ(0)`), so `sInf` is the true infimum. Theorem D
(`Phi44.EquilibriumDynamics.Stmt`) says that this is the mobility of the scaling limit of the dynamics, and Proposition 1.3
(`Phi44.FiniteLengthStiffnessMobility.Stmt`) that the mobilities at length `R` tend to it. -/
noncomputable def mobility : ℝ :=
  sInf (mobilityRatios μ)

end Phi44
