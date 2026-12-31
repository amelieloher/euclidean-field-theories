module

public import Phi44.Defs.S7b.ModeShift

/-!
# The transported form `Q_{i,m}` over many levels (paper, Section 7.7, e.transport, lines 1540–1549)

**Levels counted from the top.** The chain goes from the level `i` to the level `m`. We write a level as `m - d` with the depth
`d ∈ {0, …, n}`, `n = m - i`. If the level `m` has side `N`, the level `m - d` has side `chainSide b N d`, defined by
`chainSide b N 0 = N` and `chainSide b N (d + 1) = b * chainSide b N d`, so that the step from depth `d + 1` to depth `d` has, by
definition, the type of the step of `rgStep` and `conditionalLaw`, and no field is transported along an equality of sides.

**The form.** `Q_{i,i} = I` and `Q_{i,j+1}(φ') = b⁻² E[𝒥_j^* Q_{i,j}(φ_j) 𝒥_j | φ_{j+1} = φ']` (e.transport). `IsTransportedForm` states these two equations
for the family `Q d = Q_{i,m-d}`; they determine `Q d` for `d ≤ n` by recursion from `d = n` down to `d = 0`. `𝒥_j` at `φ_{j+1} = φ'`, `φ_j = φ` is
`J d φ' φ`, the transfer matrix (`IsTransfer`) of the law given `φ'`, which is unique.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

/-- The side of the level `m - d` if the level `m` has side `N`: `b^d N`, by recursion. -/
@[reducible] def chainSide (b N : ℕ) : ℕ → ℕ
  | 0 => N
  | d + 1 => b * chainSide b N d

/-- Check: `chainSide b N d = b^d N`. -/
theorem chainSide_eq (b N d : ℕ) : chainSide b N d = b ^ d * N := by
  induction d with
  | zero => simp
  | succ d ih =>
    change b * chainSide b N d = _
    rw [ih, pow_succ]; ring

instance chainSide_neZero (b N : ℕ) [NeZero b] [NeZero N] : (d : ℕ) → NeZero (chainSide b N d)
  | 0 => ‹NeZero N›
  | d + 1 => haveI := chainSide_neZero b N d; inferInstanceAs (NeZero (b * chainSide b N d))

variable (b N : ℕ) [NeZero b] [NeZero N]

/-- A family of energies, one at each depth. -/
abbrev ChainEnergy := (d : ℕ) → TorusField (chainSide b N d) → ℝ

/-- A family of matrices `𝒥`, the one at `d` for the step from depth `d + 1` to depth `d`; `J d φ' φ` depends on the later field `φ'`
and the earlier field `φ`. -/
abbrev ChainTransfer := (d : ℕ) → TorusField (chainSide b N d) → TorusField (b * chainSide b N d) →
  Matrix (TorusSite (b * chainSide b N d)) (TorusSite (chainSide b N d)) ℝ

/-- A family of matrices that depend on the field, one at each depth. -/
abbrev ChainForm := (d : ℕ) → TorusField (chainSide b N d) → Matrix (TorusSite (chainSide b N d)) (TorusSite (chainSide b N d)) ℝ

variable {b N}

/-- `J` is the family of the matrices `𝒥_j` of (e.gradient) for `V = H_j`, at the steps of a chain of `n` steps (paper line 1543). -/
def IsChainTransfer (n : ℕ) (H : ChainEnergy b N) (J : ChainTransfer b N) : Prop :=
  ∀ d < n, ∀ φ' : TorusField (chainSide b N d), IsTransfer b (H (d + 1)) φ' (J d φ')

/-- `Q d = Q_{i,m-d}` is the transported form e.transport (paper line 1547) of a chain of `n = m - i` steps. -/
structure IsTransportedForm (n : ℕ) (H : ChainEnergy b N) (J : ChainTransfer b N) (Q : ChainForm b N) : Prop where
  base : ∀ φ, Q n φ = 1
  step : ∀ d < n, ∀ (φ' : TorusField (chainSide b N d)) (y y' : TorusSite (chainSide b N d)),
    Q d φ' y y' = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ : TorusField (b * chainSide b N d), ((J d φ' φ)ᵀ * Q (d + 1) φ * J d φ' φ) y y' ∂conditionalLaw b (H (d + 1)) φ'

/-- **Background** (used without comment at e.growthQ, paper line 1556, and at line 3932): the transported form is of class `C¹` in the field, its
entries and their first derivatives grow at most exponentially, and the integrands in e.transport are integrable. So `∂Q_{i,j}` in
(e.growthQ) is a true derivative. The steps of the chain are in their domain (`StepDomain`), so that the conditional laws in
e.transport are the paper's. -/
def TransportedForm.Regular.Stmt : Prop :=
  ∀ (b N : ℕ) [NeZero b] [NeZero N] (n : ℕ) (H : ChainEnergy b N) (J : ChainTransfer b N) (Q : ChainForm b N) (c : ℝ), 0 < c →
    (∀ d < n, HasBoundedHigherDerivs (H (d + 1)) ∧
      ∀ φ' : TorusField (chainSide b N d), HessianGE c (conditionalPotential b (H (d + 1)) φ')) →
    IsChainTransfer n H J → IsTransportedForm n H J Q →
      (∀ d < n, StepDomain b (chainSide b N d) (H (d + 1))) ∧
      (∀ d ≤ n, ∃ K a : ℝ, ∀ x y, ContDiff ℝ 1 (fun φ => Q d φ x y) ∧
        ∀ φ, |Q d φ x y| + ‖fderiv ℝ (fun ψ => Q d ψ x y) φ‖ ≤ K * Real.exp (a * ‖φ‖)) ∧
      ∀ d < n, ∀ (φ' : TorusField (chainSide b N d)) (y y' : TorusSite (chainSide b N d)),
        Integrable (fun φ : TorusField (b * chainSide b N d) => ((J d φ' φ)ᵀ * Q (d + 1) φ * J d φ' φ) y y')
          (conditionalLaw b (H (d + 1)) φ')

/-- **Background** (the existence of the transported form, presupposed at e.transport, paper line 1547, and at line 4017): under
the hypotheses of `TransportedForm.Regular.Stmt`, the steps are in their domain, and there are transfer matrices of the chain and
a transported form. `IsTransportedForm` characterizes `Q`, so its existence is stated here and not chosen.

Proof. `TransferMatrix.ExistsUnique.Stmt`, at every `d < n` and `φ'` (the conditional potential is `H (d + 1)` plus a quadratic
form, so it has bounded higher derivatives), gives `J`; at `d ≥ n` take `J = 0`. Then `Q` is a literal backward recursion: `Q n = 1`,
`Q d` given by the integral of e.transport from `Q (d + 1)` for `d < n`, any value for `d > n`. For `n = 0` no integral is needed.
`TransportedForm.Regular.Stmt` then gives the integrability of the integrands. The family is unique only on `d ≤ n`. -/
def TransportedForm.Exists.Stmt : Prop :=
  ∀ (b N : ℕ) [NeZero b] [NeZero N] (n : ℕ) (H : ChainEnergy b N) (c : ℝ), 0 < c →
    (∀ d < n, HasBoundedHigherDerivs (H (d + 1)) ∧
      ∀ φ' : TorusField (chainSide b N d), HessianGE c (conditionalPotential b (H (d + 1)) φ')) →
    (∀ d < n, StepDomain b (chainSide b N d) (H (d + 1))) ∧
    ∃ (J : ChainTransfer b N) (Q : ChainForm b N), IsChainTransfer n H J ∧ IsTransportedForm n H J Q

end Phi44
