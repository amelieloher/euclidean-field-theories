module

public import Phi44.Defs.S7b.LocalFactor
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Corollary 7.12 (`c.wcum`, paper line 1375): weighted cumulants
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- **Corollary 7.12** (`c.wcum`, paper lines 1374–1382, proof 1322–1332).

Paper: *Let `w` and `w̄` be weights at the levels `m` and `m + 1`, and `C̄ ≥ 1`, with `b⁻⁴ ∑_{x ∈ □_y} w(x) ≤ C̄ w̄(y)` for every `y`, as in
(e.blockmean). Suppose that the factors in Proposition 7.11 satisfy `|∂^iF_j| ≤ s_j ⟦w^{σ_j}⟧_r(·; Nφ)` instead, with `σ_j ∈ {0, ½, 1}`, `w⁰ = 1` and
`σ = ∑_j σ_j ≤ 1`. Then, for `b ≥ b_0(l, k, N, r)` with `b_0` increased if necessary, (e.wcum)
`|cum_V(F_1, …, F_l | φ')| ≤ C s_1⋯s_l ⟦w̄^σ⟧_{ϱ_{l,k}/2}(·; φ')`, with `C` depending on `b`, `l`, `k`, `N`, `r` and `C̄`.*

Order of the constants: as in `CumulantBounds.LargeBase.Stmt`: the cutoff `ε₀` of Proposition 7.9 is a function `εcut` of `b` chosen
before `l, k, N, r` and `C̄` (R2, line 1244; line 3444); `b` large depending on `l, k, N, r` and not on `C̄` (line 1380); then `C`
depending on `C̄`; then every `ε₀ ∈ (0, εcut b]`.

Form of the Lean statement. `w^σ` is the real power of Mathlib, for which `0⁰ = 1`, so `w⁰ = 1` holds; `w^{1/2} = √w`
(`Real.sqrt_eq_rpow`). The sizes satisfy `s_j ≥ 0` (part of `IsLocalFactor`); here it is not automatic, as the weight may vanish.
The rest is as in `CumulantBounds.LargeBase.Stmt` (density of the law and moments asserted).

Proof: the proof of Proposition 7.11 with other sizes of the local functions (line 1385); it applies `CumulantBounds.Split.Stmt`
to local functions of size `C s_j e^{-r_*d_j} ⟦w^{σ_j}⟧_{r/2}(u_j)`. -/
def WeightedCumulantBounds.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∃ εcut : ℕ → ℝ, (∀ b, 0 < εcut b) ∧
  ∀ l k : ℕ, 1 ≤ l → 1 ≤ k → ∀ N : ℝ, 1 ≤ N → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
  ∀ᶠ b in atTop, ∀ Cbar : ℝ, 1 ≤ Cbar → ∃ C > (0 : ℝ), ∀ ε₀ ∈ Set.Ioc (0 : ℝ) (εcut b),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
    IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → fderiv ℝ V 0 = 0 →
    ∀ (w : TorusField (b * N')) (wbar : TorusField N'), IsWeight w → IsWeight wbar →
    (∀ y, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ Finset.univ.filter (inBlock b y), w x ≤ Cbar * wbar y) →
    ∀ σ : Fin l → ℝ, (∀ j, σ j = 0 ∨ σ j = 1 / 2 ∨ σ j = 1) → ∑ j, σ j ≤ 1 →
    ∀ (n : Fin l → ℕ) (e : (Σ j, Fin (n j)) ≃ Fin k) (s : Fin l → ℝ)
      (F : (j : Fin l) → TorusField (b * N') → (Fin (n j) → TorusSite (b * N')) → ℝ)
      (A : Fin k → Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      (∀ j, IsLocalFactor r N (s j) (fun x => w x ^ σ j) (F j)) →
      (∀ i x y, |A i x y| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) →
      ∀ (φ' : TorusField N') (y : Fin k → TorusSite N'),
        HasGibbsDensity (conditionalPotential b V φ') ∧
        HasJointMoments (conditionalLaw b V φ') (contractedFactor e A y F) ∧
        |jointCumulant (conditionalLaw b V φ') (contractedFactor e A y F)| ≤
          C * (∏ j, s j) * envGrowth (cumulantRate c₀ l k / 2) (fun x => wbar x ^ ∑ j, σ j) y φ'

end Phi44
