module

public import Phi44.Defs.S7b.TransportedForm
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 7.14 (`p.shift`, paper line 1552): variation of the transported form
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- **Intermediate statement for Proposition 7.14** (Steps 2 and 3, paper lines 1588–1620): the fresh difference, at one step. With the mode `φ⋆` of
`H` at `φ'`, a weight `w` of `H` at `φ⋆`, its renewed weight `w̄`, and `Q` a matrix field with `|Q| + |∂Q| ≤ C̄ ⟦1⟧_r(·; φ)`,
`|E_{1,1}[𝒥_{1,1}^* Q(z) 𝒥_{1,1} | z'] - E_{0,0}[𝒥_{0,0}^* Q(z) 𝒥_{0,0} | z']| ≤ C C̄ ⟦√w̄⟧_{r'}(·; z')`, where `(s, u)` is the law of `H_{s,u}` (so `(0,0)` is that of `H`).

`r'` is any rate with `r' ≤ min(r, ϱ/64, c₀/24)`; the paper takes the minimum (line 1568). `C` depends on `b`, `r`, `r'` and not on `C̄`.
Added to the conclusion: the normalisers of the two laws are finite and positive, and both integrands are integrable
(the paper: "each integral is finite", by the exponential moments of Proposition 7.9 and the bounds of Proposition 7.10), so the
difference is not a difference of junk values; and the infimum in the capacity `w̄` is attained (`CapacityAttained`, so that `w̄` is
the minimum of e.cap; `CapacityNormalization.Stmt`, as `e.curv` at `φ⋆` gives `D - δΔ_w ≥ γw ≥ 0`). -/
def TransportedForm.FreshDifference.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ r ∈ Set.Ioc (0 : ℝ) ϱ', ∀ r' > (0 : ℝ), r' ≤ r → r' ≤ ϱ / 64 → r' ≤ c₀ / 24 →
  ∀ᶠ b in atTop, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (ε : ℝ) (H : TorusField (b * N') → ℝ),
    ε ≤ ε₀ → IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε H →
    ∀ (φ' : TorusField N') (φs w : TorusField (b * N')), IsMode b H φ' φs → IsWeight w →
    AdmAtField ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ ε H φs w →
    ∀ (Cbar : ℝ) (Q : TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ), 1 ≤ Cbar →
    (∀ x x', ContDiff ℝ 1 fun φ => Q φ x x') →
    (∀ φ x x', |Q φ x x'| ≤ Cbar * envGrowth r 1 ![x, x'] φ) →
    (∀ φ u x x', |sitePartial u (fun ψ => Q ψ x x') φ| ≤ Cbar * envGrowth r 1 ![u, x, x'] φ) →
    ∀ (z' : TorusField N') (J₀ J₁ : TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      IsTransfer b H z' J₀ → IsTransfer b (shiftedEnergy H φs 1 1) z' J₁ →
        HasGibbsDensity (conditionalPotential b H z') ∧
        HasGibbsDensity (conditionalPotential b (shiftedEnergy H φs 1 1) z') ∧
        CapacityAttained b ϱ δ (hessian H φs - hessian H 0) w ∧
        ∀ y y' : TorusSite N',
        Integrable (fun z => ((J₁ z)ᵀ * Q z * J₁ z) y y') (conditionalLaw b (shiftedEnergy H φs 1 1) z') ∧
        Integrable (fun z => ((J₀ z)ᵀ * Q z * J₀ z) y y') (conditionalLaw b H z') ∧
        |∫ z, ((J₁ z)ᵀ * Q z * J₁ z) y y' ∂conditionalLaw b (shiftedEnergy H φs 1 1) z' -
            ∫ z, ((J₀ z)ᵀ * Q z * J₀ z) y y' ∂conditionalLaw b H z'| ≤
          C * Cbar * envGrowth r'
            (fun x => √(capacityWeight b ϱ δ (hessian H φs - hessian H 0) w x)) ![y, y'] z'

/-- **Proposition 7.14** (`p.shift`, paper lines 1551–1563, proof 1501–1579; the setting is line 1543).

Paper: *Let `0 ≤ i ≤ m ≤ M`, and let `H_i, …, H_m` be admissible, each the image of the preceding one under (e.Rmap), with `t ≤ b⁻²θ` in (i) at the
levels `i ≤ j < m` and with the weights of Proposition 7.13. Let `r ∈ (0, ϱ']`, let `b` be sufficiently large depending on `r`, let `C̄ ≥ 1`, and
let `H_i, …, H_m` be of a common size `ε ≤ ε_0(b, r)`. Suppose that for `i ≤ j ≤ m` and every `φ` (e.growthQ)
`|Q_{i,j}(φ)| + |∂Q_{i,j}(φ)| ≤ C̄ ⟦1⟧_r(·; φ)`. Let `a` be as in Proposition 7.4 for `H = H_m`. Then, with a constant `C` depending on `b`, `r` and
`C̄`, for all `φ` and `f`, (e.shift) `⟨f, (Q_{i,m}(φ) - Q_{i,m}(0))f⟩ ≤ C |f| ⟨f, (H_m''(φ) + Ca)f⟩^{1/2}`.*

Order of the constants: the order of Section 7.2, with `r` chosen before `b`; `ε₀` does not depend on `C̄` (line 1636); `C` is last. `c₀` and
`ζ` enter only the proof and are omitted.

Form of the Lean statement.
* The level `j = m - d` is written by its depth `d`, with `n = m - i ≤ m` steps (`TransportedForm.lean`); `N` is the side of the level `m`.
* "Each the image of the preceding one": up to an additive constant, which nothing here sees; and the step is in its domain
  (`StepDomain`, `S7`), which the paper's "image under (e.Rmap)" presupposes and which makes `rgStep` and the conditional laws
  of e.transport the paper's objects. It is automatic: `StepImage.Regular.Stmt` gives it for step-admissible energies of size at
  most `ε₀`, and the use at line 4017 has it from Proposition 7.13.
* "With the weights of Proposition 7.13": the family `W` is any choice of weights with which clauses (ii)–(iv) hold at every level, and
  such that `W` at a field `φ'` is e.cap at the mode of `φ'` with the weight of the level before. `AdmissibilityPreserved.Stmt`
  gives such a family from any choice at the first level `i`.
* (e.growthQ) is two bounds, entry by entry, on `Q` and on `∂Q`; each follows from the bound of the sum, so the hypothesis is weaker.
  `Q` is differentiable by `TransportedForm.Regular.Stmt`.
* `a ≥ 0` with `|H_m''(0) - C_m⁻¹(ν, t)| ≤ a ⟦1⟧_{ϱ'}` for some `ν ∈ [1/2, 2]`, `t ∈ (0, θ]`, as in `BoundsAtEveryField.Stmt`.
* Added to the conclusion. (1) At every step the infimum of the capacity that defines the weights is attained
  (`CapacityAttained`, `CapacityNormalization.Stmt`: `e.curv` of `H (d + 1)` at `φ⋆` with the weight `W (d + 1) φ⋆` gives
  `D - δΔ_w ≥ γw ≥ 0`), so that the capacity in the hypothesis on `W` is the minimum of e.cap. (2) The form under the root is
  nonnegative, `H_m''(φ) + Ca ≥ 0`, so that `√` reads a nonnegative number: by (S1), `H_m''(φ) ≥ -Ca` (line 889), with `C` at
  least the constant of (S1); the proof uses it at line 1642 and the use at lines 4019–4023 reads it.

Notes for the proof. (1) The bound on `∂Q` reads `sitePartial` (`fderiv`), which is `0` where `Q` is not differentiable; the
hypothesis is not empty because `Q d` is `C¹` for `d ≤ n`, by `TransportedForm.Regular.Stmt` (its hypotheses follow from
`IsStepAdmissible` at small size by `MixtureCoercivity.Stmt`); the proof needs `Regular` for this and for the integrability in
e.transport. (2) `ε₀` comes after `θ, Λ', ς`, whereas the paper writes `ε₀(b, r)` (line 1554): Step 3 absorbs the piece `H^e_4` of size
`CΛ'ε²` (table, line 1443), so `ε₀` depends on `Λ'`; this is the order of lines 803–805, and the use at line 4017 (size `K√(2g)`,
`g` last) is unaffected. -/
def TransportedFormVariation.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ r ∈ Set.Ioc (0 : ℝ) ϱ', ∀ᶠ b in atTop, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ Cbar : ℝ, 1 ≤ Cbar → ∃ C > (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N], Even N → ∀ (m n : ℕ), n ≤ m → ∀ (ε : ℝ) (H : ChainEnergy b N), ε ≤ ε₀ →
    -- the energies are admissible of the common size `ε`, each the image of the preceding one
    IsAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m N ε (H 0) →
    (∀ d < n, IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m - (d + 1)) (b * chainSide b N d) ε (H (d + 1)) ∧
      StepDomain b (chainSide b N d) (H (d + 1)) ∧ ∃ a₀ : ℝ, ∀ φ', H d φ' = rgStep b (chainSide b N d) (H (d + 1)) φ' + a₀) →
    -- the weights of Proposition 7.13
    ∀ W : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N d),
    (∀ d ≤ n, ∀ φ, IsWeight (W d φ) ∧ AdmAtField ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ ε (H d) φ (W d φ)) →
    (∀ d < n, ∀ (φ' : TorusField (chainSide b N d)) (φs : TorusField (b * chainSide b N d)), IsMode b (H (d + 1)) φ' φs →
      W d φ' = capacityWeight b ϱ δ (hessian (H (d + 1)) φs - hessian (H (d + 1)) 0) (W (d + 1) φs)) →
    -- the transported form and (e.growthQ)
    ∀ (J : ChainTransfer b N) (Q : ChainForm b N), IsChainTransfer n H J → IsTransportedForm n H J Q →
    (∀ d ≤ n, ∀ φ x x', |Q d φ x x'| ≤ Cbar * envGrowth r 1 ![x, x'] φ) →
    (∀ d ≤ n, ∀ φ u x x', |sitePartial u (fun ψ => Q d ψ x x') φ| ≤ Cbar * envGrowth r 1 ![u, x, x'] φ) →
    ∀ a : ℝ, 0 ≤ a →
    (∃ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∃ t ∈ Set.Ioc (0 : ℝ) θ,
      ∀ x y, |hessian (H 0) 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ a * env ϱ' 1 ![x, y]) →
      (∀ d < n, ∀ (φ' : TorusField (chainSide b N d)) (φs : TorusField (b * chainSide b N d)),
        IsMode b (H (d + 1)) φ' φs →
        CapacityAttained b ϱ δ (hessian (H (d + 1)) φs - hessian (H (d + 1)) 0)
          (W (d + 1) φs)) ∧
      ∀ φ : TorusField N,
        FormLE 0 (hessian (H 0) φ + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) ∧
        ∀ f : TorusField N,
          f ⬝ᵥ ((Q 0 φ - Q 0 0) *ᵥ f) ≤
            C * √(∑ x, f x ^ 2) *
              √(f ⬝ᵥ ((hessian (H 0) φ + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f))

end Phi44
