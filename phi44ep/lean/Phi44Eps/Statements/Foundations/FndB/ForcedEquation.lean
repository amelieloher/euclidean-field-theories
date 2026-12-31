module

public import Phi44Eps.Defs.P1b.Langevin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite systems with an additive forcing: existence, uniqueness, order, tangent flow

Background for the dynamics (paper `paper/phi44eps.tex`, lines 2972–3024, 5673, 5741–5757, 6137–6146, 7577, 8100–8143, 8904–8923; survey rows B1, B3, B6, B7).

In every stochastic equation of the paper the coefficient of the noise is deterministic. So for one path of the noise the equation is the integral equation
`u(t) = u(0) + ∫₀ᵗ b(s, u(s)) ds + f(t) - f(0)` with a continuous forcing `f`. `IsForcedPath b f u` is this equation. It contains
* the Langevin dynamics of a finite system (`isForcedPath_of_isLangevinPath`),
* the reversible diffusions with a constant mobility (`FndB/Diffusion.lean`), hence e.obs.sde, e.exist.diffusion, e.upper.diffusion,
* the equation of the chain e.src.sde, after the change of time `r = R e^{-t}`.

Statements, all for one path, without probability:
* `ForcedEquation.partExistsUnique.Stmt`: exactly one solution on `[0,∞)` if the drift is locally Lipschitz and one-sided Lipschitz for some scalar product;
* `ForcedEquation.partCompare.Stmt`: order of two solutions with the same forcing;
* `ForcedEquation.partTangent.Stmt`: the solution is differentiable in its initial value, and the derivative solves the linearised equation;
* `LinearFlowOrder.Stmt`: a linear equation whose matrix has nonnegative entries off the diagonal; the bounds e.vol.tangent and `0 ≤ 𝒦(t) ≤ e^{-t𝒮}` of line 8143.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps

variable {X : Type*}

/-- `u` solves `u(t) = u(0) + ∫₀ᵗ b(s, u(s)) ds + f(t) - f(0)` for all `t ≥ 0`, and is continuous. For a continuous drift `b` the integrand is continuous, so the integral is the usual one. -/
structure IsForcedPath (b : ℝ≥0 → (X → ℝ) → X → ℝ) (f u : ℝ≥0 → X → ℝ) : Prop where
  continuous : Continuous u
  integral_eq : ∀ (t : ℝ≥0) (x : X), u t x = u 0 x + (∫ s in (0 : ℝ)..t, b s.toNNReal (u s.toNNReal) x) + (f t x - f 0 x)

/-- The conditions on the drift under which the equation has exactly one solution for all times: `b` is continuous; it is Lipschitz in the field on bounded sets, uniformly for bounded times; and for a
positive definite matrix `Q` and a number `K` the one-sided bound `⟨φ - ψ, Q (b(t,φ) - b(t,ψ))⟩ ≤ K ⟨φ - ψ, Q (φ - ψ)⟩` holds, which excludes an explosion. -/
structure IsDissipativeDrift [Fintype X] [DecidableEq X] (b : ℝ≥0 → (X → ℝ) → X → ℝ) : Prop where
  continuous : Continuous (Function.uncurry b)
  locallyLipschitz : ∀ (T : ℝ≥0) (r : ℝ), ∃ L : ℝ, ∀ t ≤ T, ∀ φ ψ : X → ℝ, ‖φ‖ ≤ r → ‖ψ‖ ≤ r → ‖b t φ - b t ψ‖ ≤ L * ‖φ - ψ‖
  oneSided : ∃ (Q : Matrix X X ℝ) (K : ℝ), Q.PosDef ∧ ∀ (t : ℝ≥0) (φ ψ : X → ℝ),
    (φ - ψ) ⬝ᵥ (Q *ᵥ (b t φ - b t ψ)) ≤ K * ((φ - ψ) ⬝ᵥ (Q *ᵥ (φ - ψ)))

/-- The matrix `∂b(t,·)(φ)` of the derivative of the drift: the entry `(x,y)` is the derivative of `b(t,φ)(x)` in `φ(y)`. -/
noncomputable def driftJacobian [Fintype X] [DecidableEq X] (b : ℝ≥0 → (X → ℝ) → X → ℝ) (t : ℝ≥0) (φ : X → ℝ) : Matrix X X ℝ :=
  fun x y => fderiv ℝ (b t) φ (Pi.single y 1) x

/-- **A finite system with an additive forcing has exactly one solution** (background; lines 2996, 5673, 6137, 7577, 8107). For a drift as in `IsDissipativeDrift`, a continuous forcing and every initial
value there is exactly one solution on `[0,∞)`.

It contains `FiniteLangevinPathExistsUnique.Stmt` of P1b (`Q = 1`: "Since the cubic term is monotone, there is exactly one solution"), the diffusions with a mobility `D` (`Q = D⁻¹`), and the globally
Lipschitz drifts of lines 2996 and 8107. -/
def ForcedEquation.partExistsUnique.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ≥0 → (X → ℝ) → X → ℝ), IsDissipativeDrift b →
    ∀ f : ℝ≥0 → X → ℝ, Continuous f → ∀ u₀ : X → ℝ, ∃! u : ℝ≥0 → X → ℝ, u 0 = u₀ ∧ IsForcedPath b f u

/-- **Order of two solutions** (background; lines 6146, 3018, 8399: "two solutions with the same Brownian motion, with `h ≤ h'` and `η(0) ≤ η'(0)`, satisfy `η(t) ≤ η'(t)` for all `t`"). Two solutions
with the same forcing and with the drifts `b` and `b'`. The hypothesis on the drifts is `b(t,φ)(x) ≤ b'(t,ψ)(x)` whenever `φ ≤ ψ` and `φ(x) = ψ(x)`; for `b = b'` of class `C¹` it says that the entries of
the derivative off the diagonal are nonnegative. Only `b'` has to be locally Lipschitz. -/
def ForcedEquation.partCompare.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (b b' : ℝ≥0 → (X → ℝ) → X → ℝ), Continuous (Function.uncurry b) → Continuous (Function.uncurry b') →
    (∀ (T : ℝ≥0) (r : ℝ), ∃ L : ℝ, ∀ t ≤ T, ∀ φ ψ : X → ℝ, ‖φ‖ ≤ r → ‖ψ‖ ≤ r → ‖b' t φ - b' t ψ‖ ≤ L * ‖φ - ψ‖) →
    (∀ (t : ℝ≥0) (φ ψ : X → ℝ) (x : X), φ ≤ ψ → φ x = ψ x → b t φ x ≤ b' t ψ x) →
    ∀ f u u' : ℝ≥0 → X → ℝ, IsForcedPath b f u → IsForcedPath b' f u' → u 0 ≤ u' 0 → ∀ t, u t ≤ u' t

/-- **The tangent flow** (background; lines 3017, 5741, 6510, 6588, 8136, 8911: "the derivative of the solution in the initial value at fixed noise"). Let the drift be differentiable in the field with a
continuous derivative. Then the solution `Φ(u₀, t)` is differentiable in the initial value `u₀`, and its derivative `J(u₀,t)` is continuous in `(u₀,t)` and solves
`J(t) = 1 + ∫₀ᵗ ∂b(s, Φ(s)) J(s) ds`. `Φ` is any family of solutions; by `partExistsUnique` there is exactly one. -/
def ForcedEquation.partTangent.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ≥0 → (X → ℝ) → X → ℝ), IsDissipativeDrift b →
    (∀ t, Differentiable ℝ (b t)) → (Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2) →
    ∀ f : ℝ≥0 → X → ℝ, Continuous f → ∀ Φ : (X → ℝ) → ℝ≥0 → X → ℝ, (∀ u₀, Φ u₀ 0 = u₀ ∧ IsForcedPath b f (Φ u₀)) →
      ∃ J : (X → ℝ) → ℝ≥0 → Matrix X X ℝ, Continuous (Function.uncurry J) ∧
        (∀ u₀ t, HasFDerivAt (fun v => Φ v t) (Matrix.toLin' (J u₀ t)).toContinuousLinearMap u₀) ∧
        ∀ u₀ t x y, J u₀ t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (driftJacobian b s.toNNReal (Φ u₀ s.toNNReal) * J u₀ s.toNNReal) x y

/-- **The second derivative of the solution in the initial value** (background; `v''_t`, line 9241 and 9247). Under the hypotheses of `ForcedEquation.partTangent.Stmt`, let the drift be of class `C²` in the field, with a second derivative that is continuous in
`(t,φ)`. Then the tangent flow `J(u₀,t)` is differentiable in `u₀`, and the derivative `J₂(u₀,e,t)` in the direction `e` solves the equation obtained by differentiation. -/
def ForcedEquation.partSecondTangent.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ≥0 → (X → ℝ) → X → ℝ), IsDissipativeDrift b →
    (∀ t, ContDiff ℝ 2 (b t)) → (Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2) →
    (∀ x y, Continuous fun p : ℝ≥0 × (X → ℝ) => fderiv ℝ (fun φ => driftJacobian b p.1 φ x y) p.2) →
    ∀ f : ℝ≥0 → X → ℝ, Continuous f → ∀ Φ : (X → ℝ) → ℝ≥0 → X → ℝ, (∀ u₀, Φ u₀ 0 = u₀ ∧ IsForcedPath b f (Φ u₀)) →
    ∀ J : (X → ℝ) → ℝ≥0 → Matrix X X ℝ, (∀ u₀ t, HasFDerivAt (fun v => Φ v t) (Matrix.toLin' (J u₀ t)).toContinuousLinearMap u₀) →
      (∀ t, ContDiff ℝ 2 fun v => Φ v t) ∧
      ∃ J₂ : (X → ℝ) → (X → ℝ) → ℝ≥0 → Matrix X X ℝ, (Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => J₂ p.1 p.2.1 p.2.2) ∧
        (∀ u₀ e t x y, HasLineDerivAt ℝ (fun v => J v t x y) (J₂ u₀ e t x y) u₀ e) ∧
        ∀ u₀ e t x y, J₂ u₀ e t x y = ∫ s in (0 : ℝ)..t,
          ((driftJacobian b s.toNNReal (Φ u₀ s.toNNReal) * J₂ u₀ e s.toNNReal) x y +
            ∑ z, fderiv ℝ (fun φ => driftJacobian b s.toNNReal φ x z) (Φ u₀ s.toNNReal) (J u₀ s.toNNReal *ᵥ e) * J u₀ s.toNNReal z y)

/-- **Linear equations with nonnegative entries off the diagonal** (background; e.vol.tangent, line 5743, and lines 5756, 8140, 8399). Let `M(t)` be a continuous family of matrices whose entries off the
diagonal are nonnegative, and let `J(t) = 1 + ∫₀ᵗ M(s) J(s) ds`. Then
* `J(t) ≥ 0` for every entry ("The expansion of the solution in these entries");
* `J(t)(x,x) ≥ exp ∫₀ᵗ M(s)(x,x) ds` ("We keep the term without off-diagonal entries");
* if `M(s) ≤ M̄` for every entry and every `s ≤ t`, then `J(t) ≤ e^{tM̄}` for every entry.

For an equation `𝒦' = 𝒦 M` as at line 8139 apply it to the transposed matrices. -/
def LinearFlowOrder.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (M J : ℝ≥0 → Matrix X X ℝ), Continuous M → Continuous J → (∀ t x y, x ≠ y → 0 ≤ M t x y) →
    (∀ t x y, J t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (M s.toNNReal * J s.toNNReal) x y) →
    (∀ t x y, 0 ≤ J t x y) ∧
    (∀ (t : ℝ≥0) (x : X), Real.exp (∫ s in (0 : ℝ)..t, M s.toNNReal x x) ≤ J t x x) ∧
    ∀ (Mbar : Matrix X X ℝ) (t : ℝ≥0), (∀ s ≤ t, ∀ x y, M s x y ≤ Mbar x y) → ∀ x y, J t x y ≤ NormedSpace.exp ((t : ℝ) • Mbar) x y

/-- **Comparison of two linear equations** (background; line 3018, where the majorant `α d_u K_u G_u` depends on `u` and the bound is `Π_{r,R}`). As the last clause of `LinearFlowOrder`, with a majorant that depends on `t`:
`Δ = J̄ - J` solves `Δ' = M̄ Δ + (M̄ - M) J` with a nonnegative forcing term. -/
def LinearFlowOrder.partMajorant.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (M Mbar J Jbar : ℝ≥0 → Matrix X X ℝ), Continuous M → Continuous Mbar → Continuous J → Continuous Jbar →
    (∀ t x y, x ≠ y → 0 ≤ M t x y) → (∀ t x y, M t x y ≤ Mbar t x y) →
    (∀ t x y, J t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (M s.toNNReal * J s.toNNReal) x y) →
    (∀ t x y, Jbar t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (Mbar s.toNNReal * Jbar s.toNNReal) x y) →
    ∀ t x y, J t x y ≤ Jbar t x y

/-! ### Checks -/

/-- A solution of the Langevin equation of a finite system is a solution of the general equation, with the drift `langevinDrift A m g` and the forcing `√2 w`. -/
theorem isForcedPath_of_isLangevinPath {A : X → X → ℝ} {m g : ℝ} {w : X → ℝ≥0 → ℝ} {u : ℝ≥0 → X → ℝ} (hw : ∀ x, w x 0 = 0)
    (h : IsLangevinPath A m g w u) : IsForcedPath (fun _ => langevinDrift A m g) (fun t x => √2 * w x t) u where
  continuous := continuous_pi h.continuous
  integral_eq t x := by simp [h.integral_eq t x, hw x]

end Phi44Eps
