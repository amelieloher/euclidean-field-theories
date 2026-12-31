module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
public import SigmaModel.Defs.OperatorGraph
public import SigmaModel.Defs.Spins

/-!
# The closed gradient, its resolvent and the heat semigroup (paper, L213–L226, L243–L249)

For any probability law `μ` on spin configurations over a countable set of sites (a torus or the plane):

* `LocalFun ι n`: smooth functions of finitely many spins, given by a smooth function of the ambient
  coordinates; `LocalFun.grad` is `Π_{q_x} ∇_x`, L213–L215.
* `gradGraph μ`: the graph of the closed gradient `D`: the closure in `L²(μ) × L²(μ; ⊕_x ℂ^n)` of the
  pairs `(F, DF)`. By closability (a theorem, not used by the definition) it is a graph.
* `heat μ t = e^{-tℒ}`, `ℒ = D*D`: the continuous functional calculus of the bounded operator
  `(1 + ℒ)⁻¹`, see `SigmaModel.Defs.OperatorGraph`. No process is needed.
* the gap `λ`, the invariant gap `λ_inv`, the response `M_r` and the mobility `η_r` as infima over
  `gradGraph μ`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

namespace SigmaModel

variable {ι : Type*} {n : ℕ}

/-- A smooth function of finitely many spins, with a smooth extension to the ambient space. -/
structure LocalFun (ι : Type*) (n : ℕ) where
  /-- the sites on which the function depends -/
  sites : Finset ι
  /-- the extension to the ambient space -/
  toFun : (sites → Amb n) → ℂ
  /-- smoothness of the extension -/
  smooth : ContDiff ℝ ∞ toFun

namespace LocalFun

/-- The value on a spin configuration. -/
def val (F : LocalFun ι n) (q : Config ι n) : ℂ := F.toFun fun x => (q x : Amb n)

open Classical in
/-- Ambient gradient in the spin at `x`; zero off the sites of `F`. -/
noncomputable def ambGrad (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) : ℂ :=
  if h : x ∈ F.sites then
    fderiv ℝ F.toFun (fun y => (q y : Amb n)) (Pi.single ⟨x, h⟩ (EuclideanSpace.single i (1 : ℝ)))
  else 0

/-- The spherical gradient `D_x F = Π_{q_x} ∇_x F` (L213–L215). -/
noncomputable def grad (F : LocalFun ι n) (q : Config ι n) (x : ι) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i =>
    F.ambGrad q x i - ((q x : Amb n) i : ℂ) * ∑ j, ((q x : Amb n) j : ℂ) * F.ambGrad q x j

end LocalFun

section Closed

/-- `L²(μ)`, complex valued. -/
abbrev FunL2 (μ : Measure (Config ι n)) : Type _ := Lp ℂ 2 μ

variable [MeasurableSpace ι]

/-- Square integrable one-forms: `ℂ^n`-valued functions of the configuration and the site, with
counting measure on sites (L209, L220). -/
abbrev FormL2 (μ : Measure (Config ι n)) : Type _ :=
  Lp (EuclideanSpace ℂ (Fin n)) 2 (μ.prod (Measure.count : Measure ι))

/-- The graph of the closed gradient `D` (e.form), L216–L225. -/
noncomputable def gradGraph (μ : Measure (Config ι n)) : Submodule ℂ (WithLp 2 (FunL2 μ × FormL2 μ)) :=
  (Submodule.span ℂ {p | ∃ F : LocalFun ι n,
    p.fst =ᵐ[μ] F.val ∧ p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2}).topologicalClosure

instance (μ : Measure (Config ι n)) : CompleteSpace (gradGraph μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The heat semigroup `e^{-tℒ}`, `ℒ = D*D`, of the stationary spin diffusion (L217–L226), for `t ≥ 0`. -/
noncomputable def heat (μ : Measure (Config ι n)) (t : ℝ) : FunL2 μ →L[ℂ] FunL2 μ :=
  graphHeat (gradGraph μ) t

/-- Variance of a square integrable function. -/
noncomputable def varL2 (μ : Measure (Config ι n)) (f : Config ι n → ℂ) : ℝ :=
  ∫ q, ‖f q - ∫ q', f q' ∂μ‖ ^ 2 ∂μ

/-- The spectral gap `λ` (L439): infimum of `‖Df‖²/Var f` over nonconstant functions of the form domain.
It takes values in `[0,∞]`, so there is no convention for an empty set. -/
noncomputable def gap (μ : Measure (Config ι n)) : ℝ≥0∞ :=
  ⨅ (p : WithLp 2 (FunL2 μ × FormL2 μ)) (_ : p ∈ gradGraph μ) (_ : 0 < varL2 μ p.fst),
    ENNReal.ofReal (‖p.snd‖ ^ 2 / varL2 μ p.fst)

/-- Invariance under simultaneous `SO(n)` rotations, almost surely. -/
def IsSOInvariant (μ : Measure (Config ι n)) (f : Config ι n → ℂ) : Prop :=
  ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, LinearMap.det (g.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
    (fun q => f (rotConfig g q)) =ᵐ[μ] f

/-- The invariant gap `λ_inv` (L441): the same infimum over `SO(n)`-invariant functions. -/
noncomputable def gapInv (μ : Measure (Config ι n)) : ℝ≥0∞ :=
  ⨅ (p : WithLp 2 (FunL2 μ × FormL2 μ)) (_ : p ∈ gradGraph μ) (_ : 0 < varL2 μ p.fst)
    (_ : IsSOInvariant μ p.fst), ENNReal.ofReal (‖p.snd‖ ^ 2 / varL2 μ p.fst)

theorem gap_le_gapInv (μ : Measure (Config ι n)) : gap μ ≤ gapInv μ :=
  le_iInf fun p => le_iInf fun h1 => le_iInf fun h2 => le_iInf fun _ =>
    iInf_le_of_le p (iInf_le_of_le h1 (iInf_le_of_le h2 le_rfl))

/-- The response (e.response), L419: `min_F ‖DF‖² + z‖X - F‖²` over the complex form domain. The set is
nonempty and bounded below by zero. -/
noncomputable def responseMin (μ : Measure (Config ι n)) (X : Config ι n → ℂ) (z : ℝ) : ℝ :=
  sInf {e | ∃ p ∈ gradGraph μ, e = ‖p.snd‖ ^ 2 + z * ∫ q, ‖X q - p.fst q‖ ^ 2 ∂μ}

/-- The mobility (e.mobility), L421: `min_{Y ⊥ X} ‖D(X+Y)‖² + z‖Y‖²`, written with `F = X + Y`. -/
noncomputable def mobilityMin (μ : Measure (Config ι n)) (X : Config ι n → ℂ) (z : ℝ) : ℝ :=
  sInf {e | ∃ p ∈ gradGraph μ, ∫ q, conj (X q) * (p.fst q - X q) ∂μ = 0 ∧
    e = ‖p.snd‖ ^ 2 + z * ∫ q, ‖p.fst q - X q‖ ^ 2 ∂μ}

end Closed

end SigmaModel
