module

public import Phi44.Defs.S7b.LocalFactor
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 7.11 (`p.cumulants`, paper line 1318): cumulants of local functions

`CumulantBounds.Split.Stmt` is the bound (e.split) of Steps 1 and 2 of the proof (lines 1341–1363), an intermediate statement shared
by the proofs of Proposition 7.11 (Step 3) and Corollary 7.12, which reuses Step 3 with other sizes (line 1385).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- **Intermediate statement for Proposition 7.11 and Corollary 7.12** (e.split, paper lines 1336–1363: Steps 1 and 2 of the proof of
Proposition 7.11, the cumulant of local functions).

Paper: *A local function with centre `x` and size `s̄` is a function `f` of `φ` with
`|f(φ)| + ∑_v e^{r_*|v-x|} |∂_vf(φ)| ≤ s̄ Υ_x(φ)`, `Υ_x(φ) = ∑_u e^{-r_*|x-u| + (N+1)|φ(u)|}`. Let `Υ'_x = ∑_{y'} e^{-r_0|x-by'|/2 + N_1|φ'(y')|}`.
[Step 2] For `l = 1`, Step 1 gives `|E_V[f|φ']| ≤ C s̄ Υ'_x`. Let `l ≥ 2`, let `f_1, …, f_l` be local functions with centres `x_i` and sizes
`s̄_i`, and let `d` be the diameter of the centres. … (e.split) `|cum_V(f_1, …, f_l|φ')| ≤ C s̄_1⋯s̄_l e^{-r_0 d/l} ∑_i Υ'_{x_i}`.*
Here `r_0 = min(c₀/b, r_*/4)` and `N_1 = max(1, l²(N+1)b^{-ζ/2})` (lines 1335, 1329).

Order of the constants: as in `CumulantBounds.AbsoluteBase.Stmt`: the constants of Section 7.2 before `b` (`ζ` enters `N_1`); `b ≥ b_1`
absolute (Step 1 needs `Cpb^{-ζ} ≤ N_1/(2l)` for `p ≤ 2l(N+1)`, that is `b^{ζ/2} ≥ 4C`); `ε₀` of Proposition 7.9, depending on `b`;
then `l, N` and the rate `r_*` (any rate in `(0, 1]`; the proof of 7.11 takes `r_* = r/(16(k+1))`); then `C`.

Form of the Lean statement.
* `l ≥ 1` covers Step 1 (`l = 1`, where the diameter is `0`) and Step 2 together.
* The bound with the diameter `d` is written as one bound for each pair of centres `x_i, x_j`, which is equivalent
  (`d = max_{i,j} |x_i - x_j|`, and the bound decreases in the distance).
* `IsLocalFunction` requires `f` differentiable (`∂_vf` is read); it need not be `C¹`.
* Added to the conclusion: the normaliser of the law is finite and positive, and the moments of the `f_i` exist. -/
def CumulantBounds.Split.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ (b : ℕ) in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
  ∀ l : ℕ, 1 ≤ l → ∀ N : ℝ, 1 ≤ N → ∀ rs ∈ Set.Ioc (0 : ℝ) 1, ∃ C > (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
    IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → fderiv ℝ V 0 = 0 →
    ∀ (f : Fin l → TorusField (b * N') → ℝ) (x : Fin l → TorusSite (b * N')) (sbar : Fin l → ℝ),
      (∀ i, IsLocalFunction rs N (x i) (sbar i) (f i)) → ∀ φ' : TorusField N',
        HasGibbsDensity (conditionalPotential b V φ') ∧ HasJointMoments (conditionalLaw b V φ') f ∧
        ∀ i j : Fin l, |jointCumulant (conditionalLaw b V φ') f| ≤
          C * (∏ i, sbar i) * Real.exp (-(min (c₀ / (b : ℝ)) (rs / 4)) * torusDist (x i) (x j) / l) *
            ∑ i, coarseGrowth b (min (c₀ / (b : ℝ)) (rs / 4)) (cumulantGrowth ζ l b N) (x i) φ'

/-- **Proposition 7.11, first bound** (`p.cumulants`, paper lines 1317–1330, proof 1270–1310).

Paper: *Let `l, k, N ≥ 1` and `r ∈ (0, 1]`, and let `b ≥ b_0(l, k, N, r)`. Let `V` be as in Proposition 7.9 with `∂V(0) = 0`. Let
`F_1, …, F_l` be tensor fields with `k` indices in total such that, for all `φ` and `j`, `|∂^iF_j(φ)| ≤ s_j ⟦1⟧_r(·; Nφ)` for `i = 0, 1` if
`F_j` has an index and for `i = 1, 2` if not. If every index is contracted with a matrix bounded by `e^{-c₀|x-by|/b}`, then for every `φ'`
`|cum_V(F_1, …, F_l | φ')| ≤ C s_1⋯s_l ⟦1⟧_{ϱ_{l,k}}(·; φ')`, with a rate `ϱ_{l,k} > 0` depending only on `l` and `k`, and `C` depending on `b`,
`l`, `k`, `N` and `r`.*

Order of the constants: those of Section 7.2 before `b` (`ζ` enters only the proof and is omitted); the cutoff `ε₀` of Proposition 7.9
as a function `εcut` of `b` ("`V` as in Proposition 7.9": its `ε₀` depends on `b` only, R2, line 1244), chosen before `l, k, N, r`;
then `l, k, N, r`; `b` large depending on them; `C`; every `ε₀ ∈ (0, εcut b]`. So the class of mixtures does not shrink with the test
data `l, k, N, r`, as line 3444 ((H1): "`ε₀` is that of Proposition 7.9") and its use at line 3521 need. `C` does not depend on `ε₀`,
`θ`, `Λ'`, `ς`: the paper's list is `b, l, k, N, r`, and the proof of Proposition 7.13 uses this (`Λ' ≥ 2C(b)`, line 1497).

Form of the Lean statement.
* The rate is the explicit `cumulantRate c₀ l k = c₀/(4l(k+1))` of the proof (line 1335), needed by the conditions of line 809.
* Different indices may be contracted with different matrices `A i`. The hypothesis on the factors is `IsLocalFactor` with `w = 1`
  (only the derivatives that the bounds read are required to exist); for the numbering `e` of the indices see `LocalFactor.lean`.
  `N` is real.
* Added to the conclusion: the normaliser of the law is finite and positive, and the moments of the contracted factors exist
  (`HasJointMoments`), so the cumulant is not a junk value.
* Proof: Step 3 reduces to `CumulantBounds.Split.Stmt`. -/
def CumulantBounds.LargeBase.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∃ εcut : ℕ → ℝ, (∀ b, 0 < εcut b) ∧
  ∀ l k : ℕ, 1 ≤ l → 1 ≤ k → ∀ N : ℝ, 1 ≤ N → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
  ∀ᶠ b in atTop, ∃ C > (0 : ℝ), ∀ ε₀ ∈ Set.Ioc (0 : ℝ) (εcut b),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
    IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → fderiv ℝ V 0 = 0 →
    ∀ (n : Fin l → ℕ) (e : (Σ j, Fin (n j)) ≃ Fin k) (s : Fin l → ℝ)
      (F : (j : Fin l) → TorusField (b * N') → (Fin (n j) → TorusSite (b * N')) → ℝ)
      (A : Fin k → Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      (∀ j, IsLocalFactor r N (s j) 1 (F j)) →
      (∀ i x y, |A i x y| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) →
      ∀ (φ' : TorusField N') (y : Fin k → TorusSite N'),
        HasGibbsDensity (conditionalPotential b V φ') ∧
        HasJointMoments (conditionalLaw b V φ') (contractedFactor e A y F) ∧
        |jointCumulant (conditionalLaw b V φ') (contractedFactor e A y F)| ≤
          C * (∏ j, s j) * envGrowth (cumulantRate c₀ l k) 1 y φ'

/-- **Proposition 7.11, second bound** (`p.cumulants`, paper line 1329).

Paper: *If `b ≥ b_0(l, k, N, r)` is replaced by `b ≥ b_1` with an absolute `b_1`, the bound holds with `⟦1⟧_{r_1}(·; N_1φ')` on the right, where
`r_1 = min(ϱ_{l,k}, c br)` with `c > 0` depending only on `l` and `k`, and `N_1 = max(1, l²(N+1)b^{-ζ/2})`.*

Order of the constants: `b` is chosen before `l, k, N, r`, which is the point of this form; `ε₀` depends on `b` only (it is the `ε₀` of
Proposition 7.9), so it comes before `l, k, N, r` too, as the proof of Lemma 8.21 (`l.oddstep`, line 2539) needs: its iteration changes
`r` and `N` from level to level (line 2531) while `b` is fixed; then `C`. The constant `c` is the explicit `1/(256 l(k+1)²)` of the proof
(line 1335). Otherwise the form is that of `CumulantBounds.LargeBase.Stmt`. -/
def CumulantBounds.AbsoluteBase.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
  ∀ l k : ℕ, 1 ≤ l → 1 ≤ k → ∀ N : ℝ, 1 ≤ N → ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∃ C > (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
    IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → fderiv ℝ V 0 = 0 →
    ∀ (n : Fin l → ℕ) (e : (Σ j, Fin (n j)) ≃ Fin k) (s : Fin l → ℝ)
      (F : (j : Fin l) → TorusField (b * N') → (Fin (n j) → TorusSite (b * N')) → ℝ)
      (A : Fin k → Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      (∀ j, IsLocalFactor r N (s j) 1 (F j)) →
      (∀ i x y, |A i x y| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) →
      ∀ (φ' : TorusField N') (y : Fin k → TorusSite N'),
        HasGibbsDensity (conditionalPotential b V φ') ∧
        HasJointMoments (conditionalLaw b V φ') (contractedFactor e A y F) ∧
        |jointCumulant (conditionalLaw b V φ') (contractedFactor e A y F)| ≤
          C * (∏ j, s j) * envGrowth (cumulantRateAt c₀ l k b r) 1 y (cumulantGrowth ζ l b N • φ')

end Phi44
