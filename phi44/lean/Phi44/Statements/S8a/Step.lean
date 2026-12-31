module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Growth
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# One step: Theorem 8.10 and Proposition 8.11 (paper lines 2007–2112)

The joint proof (line 2028) is split into
* `OneStep.partA.Stmt` — (a), Steps 1–3: the expansion of `H_{m+1}` with `e.error` and `e.higher`, unique coordinates with
  mass `t_{m+1}`, the expansion of `ν_{m+1}` (`e.nustep`), and the remark at the end of Step 3 on how the averages move with
  the stiffness (lines 2070–2074);
* `OneStep.partB.Stmt` (the expansion of `g_{m+1}`) and `QuarticStep.Stmt` (Proposition 8.11) — (b), Step 4, proved together
  from (a);
* `OneStep.partC.Stmt` — (c), Steps 5–7: the expansion of `r_{m+1}`, the remainder at most `K'g_{m+1}²` (which uses
  Proposition 8.11), admissibility (through Proposition 7.13).
`OneStep.Stmt` (Theorem 8.10) is the conjunction of the three parts. `QuarticStep.Stmt` has the hypotheses of Theorem 8.10
only: it concludes that `H_{m+1}` has coordinates and states the identity for every triple with `IsCoords` (there is one, by part
(a)). Parts (b) and (c) are conjuncts of Theorem 8.10 together with part (a), which gives the existence.

**Setting** (lines 1855, 2009): the constants of Section 7.2 in the order of that section, the depth ratio `Q`, then
`K`, `A ≥ 1`, `K'` large depending on `A`, `g` small depending on `A`, `K'` (line 1655); a stop `s` of the torus of depth `M`,
`m < s.n`, an energy `H` at level `m` (side `b * N'`, `N' = levelSide Q b M (m+1)`) with coordinates `(ν, r, gm)` and an
allowance `0 ≤ a ≤ A gm`, in the window (`InWindow`, with the mass `t = t_m = s.sched m`). `H_{m+1}` is `rgStep b N' H`, and
its coordinates are taken with the mass `t_{m+1} = s.sched (m+1)` (`= b²t`, `Stop.sched_succ`).

**Constants.** "There is `K`": `K` is a parameter of every statement (it is shared with the window of Section 8);
parts (a), (b) and Proposition 8.11 hold for every `K > 0`, and part (c), whose Step 7 needs `K` large (line 2111), for every
`K` beyond a threshold (`∀ᶠ K in atTop`), which gives the paper's "there is `K`". "Every sufficiently large `K'` depending
on `A`" is `∀ᶠ K' in atTop` after `A`; "`g` sufficiently small" is `∀ᶠ g in 𝓝[>] 0` last. The errors `O(…)` have explicit
constants placed as the paper says: the error of `r_{m+1}` and `ε_* = C_A(K'g_m³ + ag_m)` do not depend on `K'` (lines 2017,
2038), the constant of `e.higher` and of the move of the stiffness depends on neither `A` nor `K'` (line 2042) and, as Step 7
needs, not on `K`; the constant of the term `K't²g_m²` in `e.nustep` does not depend on `θ` either, since Step 6 absorbs
`Cθ²K'g_m²` by the choice of `θ` (lines 2098, 2105); the other errors may depend on `A` and `K'` (for
Proposition 8.11).

**Domains.** Every statement concludes `StepDomain b N' H` (`S7/Defs/Energy`), so that `rgStep b N' H` is the
paper's `H_{m+1}`. Part (a) concludes the density and the moments of the law `E_0[·|φ']` in the identity of Step 1, and that the
denominator `-𝗌(∂_ν C_{m+1}⁻¹)` of `β'_m` is positive; part (b) and Proposition 8.11 conclude `P̄_{m+1} > 0`, the denominator of
`β_m`. The covariances at both levels are positive definite (part (a)).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace Phi44

/-- **Theorem 8.10, part (a)** (Steps 1–3 of the proof, paper lines 2031–2074).

Paper (statement, lines 2007–2018): *… Then `H_{m+1}` has unique coordinates with mass `t_{m+1}` … `ν_{m+1} = ν_m + β'_m g_m² +
O(g_m³ + t_m²g_m² + ag_m)`.* Step 1 (lines 2031–2048): `H_{m+1} = ½⟨φ', C_{m+1}⁻¹φ'⟩ + E_0[V|φ'] - ½var_0(V_4|φ') + 𝓔` with
(`e.error`) `|∂^k𝓔(φ')| ≤ ε_*⟦1⟧_{2ϱ'}(·; φ')`, `ε_* = C_A(K'g_m³ + ag_m)`, for `1 ≤ k ≤ 8`, and (`e.higher`)
`|∂^kH_{m+1}(φ')| ≤ Cg_m⟦1⟧_{2ϱ'}(·; φ')` for `k ∈ {3, 4}`, `≤ CK'g_m²⟦1⟧_{2ϱ'}(·; φ')` for `5 ≤ k ≤ 8`, with `C` independent
of `A` and `K'`. Step 3 (`e.nustep`, line 2066): `|ν' - ν| ≤ C_A(g_m² + K'g_m³) + CK't²g_m²`; line 2074: a move of the
stiffness from `ν` to `ν'` changes the average of `H_{m+1}''` by at most `Cg_m|ν' - ν|⟦1⟧_{2ϱ'}`, and those of `∂⁴H_{m+1}` and
`∂⁶H_{m+1}` by at most `CK'g_m²|ν' - ν|⟦1⟧_{2ϱ'}`.

Lean form: `𝓔` is defined by the identity of Step 1 (the additive constant is irrelevant for `k ≥ 1`); the averages are at the
mass `t_{m+1}`. Step 2 applies Lemma 8.4 at level `m + 1`; its conclusion `Ψ' ≥ 1/2` for `H_{m+1}` is stated here because
Proposition 8.13 cites it from this proof (line 2213: "for `H_{m+1}` by Step 2 of the proof of Theorem 8.10, `∂_νΨ ≥ 1/2`").
The averages of `∂⁴H_{m+1}` and `∂⁶H_{m+1}` are read at `ν` too, which is not the coordinate of `H_{m+1}`; so their existence at
every stiffness in `[1/2, 2]`, which follows from `e.higher`, is a conclusion (`IsCoords` gives it at `ν'` only).
`C₀` is the constant of `K't²g_m²` in `e.nustep`, chosen after `b` and before `θ` (it comes from the last bound of Lemma 8.9
(ii));
`C₁` is the constant independent of `A`, `K'` (and `K`), `C_A` independent of `K'`, `C₂` the constant of the expansion of
`ν_{m+1}`, which may depend on `K'` (line 2064). -/
def OneStep.partA.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
  ∃ C₀ > (0 : ℝ), ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∃ C₁ > (0 : ℝ), ∀ K : ℝ, 0 < K → ∀ A : ℝ, 1 ≤ A → ∃ C_A > (0 : ℝ), ∀ᶠ K' in atTop, ∃ C₂ > (0 : ℝ),
  ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
  ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
    InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
    let N' := levelSide Q b M (m + 1)
    let t := s.sched m
    let t' := s.sched (m + 1)
    let H' := rgStep b N' H
    let μ₀ := fun φ' : TorusField N' => conditionalLaw b (refQuad b m (b * N') ν t) φ'
    let V := stepV b m (b * N') ν t H
    let V₄ := quarticPart b m (b * N') ν t gm
    let 𝓔 := fun φ' : TorusField N' => H' φ' - refQuad b (m + 1) N' ν ((b : ℝ) ^ 2 * t) φ' - (∫ φ, V φ ∂μ₀ φ') +
      1 / 2 * jointCumulant (μ₀ φ') ![V₄, V₄]
    -- the domains
    (StepDomain b N' H ∧ (refCov b m (b * N') ν t).PosDef ∧ (refCov b (m + 1) N' ν ((b : ℝ) ^ 2 * t)).PosDef ∧
      (∀ φ', HasGibbsDensity (conditionalPotential b (refQuad b m (b * N') ν t) φ') ∧ Integrable V (μ₀ φ') ∧
        HasJointMoments (μ₀ φ') ![V₄, V₄]) ∧
      ContDiff ℝ 8 𝓔 ∧ 0 < -secondMoment (refInvDerivNu b (m + 1) N' ν ((b : ℝ) ^ 2 * t))) ∧
    -- e.error
    (∀ k : ℕ, 1 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k 𝓔 (C_A * (K' * gm ^ 3 + a * gm))) ∧
    -- e.higher
    (∀ k ∈ ({3, 4} : Finset ℕ), DerivBound (2 * ϱ') k H' (C₁ * gm)) ∧
    (∀ k : ℕ, 5 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k H' (C₁ * K' * gm ^ 2)) ∧
    -- the averages of the orders 4 and 6 exist at every stiffness
    (∀ ν'' ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ k ∈ ({4, 6} : Finset ℕ), ∀ xs : Fin k → TorusSite N',
      Integrable (fun φ' => derivEntry k H' φ' xs) (refLaw b (m + 1) N' ν'' t')) ∧
    -- unique coordinates with mass t_{m+1}, and the fitted equation of `H_{m+1}` (Step 2, used at line 2213)
    (∃! c : ℝ × ℝ × ℝ, IsCoords b (m + 1) N' θ t' H' c.1 c.2.1 c.2.2) ∧
    (∃ Ψ' : ℝ → ℝ, ContinuousOn Ψ' (Set.Icc (1 / 2) 2) ∧ ∀ ν'' ∈ Set.Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b (m + 1) N' t' H') (Ψ' ν'') (Set.Icc (1 / 2) 2) ν'' ∧ 1 / 2 ≤ Ψ' ν'') ∧
    -- the stiffness (e.nustep and its expansion) and the move of the averages with the stiffness
    ∀ ν' r' g' : ℝ, IsCoords b (m + 1) N' θ t' H' ν' r' g' →
      |ν' - ν| ≤ C_A * (gm ^ 2 + K' * gm ^ 3) + C₀ * K' * t ^ 2 * gm ^ 2 ∧
      |ν' - (ν + betaPrimeCoef b m N' ν t * gm ^ 2)| ≤ C₂ * (gm ^ 3 + t ^ 2 * gm ^ 2 + a * gm) ∧
      (∀ x y, |refAvgHessian b (m + 1) N' ν' t' H' x y - refAvgHessian b (m + 1) N' ν t' H' x y| ≤
        C₁ * gm * |ν' - ν| * env (2 * ϱ') 1 ![x, y]) ∧
      (∀ xs : Fin 4 → TorusSite N', |refAvgDeriv b (m + 1) N' ν' t' 4 H' xs - refAvgDeriv b (m + 1) N' ν t' 4 H' xs| ≤
        C₁ * K' * gm ^ 2 * |ν' - ν| * env (2 * ϱ') 1 xs) ∧
      ∀ xs : Fin 6 → TorusSite N', |refAvgDeriv b (m + 1) N' ν' t' 6 H' xs - refAvgDeriv b (m + 1) N' ν t' 6 H' xs| ≤
        C₁ * K' * gm ^ 2 * |ν' - ν| * env (2 * ϱ') 1 xs

/-- **Theorem 8.10, part (b)** (Step 4 of the proof, paper lines 2076–2080): the expansion of the coupling.

Paper: *`g_{m+1} = g_m - β_m g_m² + O(g_m³ + ag_m)`*, with `β_m` of `e.beta` at `ν = ν_m`, `t = t_m`.

Lean form: setting of the module docstring; `g_{m+1}` is the third coordinate of any coordinates of `H_{m+1}` (they exist and
are unique by part (a)); the constant may depend on `A` and `K'`. The step is defined and the denominator of `β_m` is positive
. -/
def OneStep.partB.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ K : ℝ, 0 < K → ∀ A : ℝ, 1 ≤ A → ∀ᶠ K' in atTop, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
  ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
    InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
    StepDomain b (levelSide Q b M (m + 1)) H ∧
    0 < tensorTotal (quarticProfile b (m + 1) (levelSide Q b M (m + 1)) ν ((b : ℝ) ^ 2 * s.sched m)) ∧
    ∀ ν' r' g' : ℝ, IsCoords b (m + 1) (levelSide Q b M (m + 1)) θ (s.sched (m + 1))
        (rgStep b (levelSide Q b M (m + 1)) H) ν' r' g' →
      |g' - (gm - betaCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) * gm ^ 2)| ≤ C * (gm ^ 3 + a * gm)

/-- **Proposition 8.11** (`p.quartic`, paper lines 2020–2026, proved in Step 4, lines 2076–2082).

Paper: *Under the hypotheses of Theorem 8.10,
`F_4^{(m+1)} = J_m^{(4)}F_4^{(m)} + ν_m⁴g_m²(N_m - (N̄_m/P̄_{m+1})P_{m+1}) + F` with `‖F‖ ≤ C(g_m³ + ag_m)`.*

Lean form: setting of the module docstring (the hypotheses of Theorem 8.10 only). `F_4^{(m)} = coordF4` of `H` with its
coordinates and mass `t_m`; `F_4^{(m+1)}` that of `H_{m+1}` with any of its coordinates (unique by part (a) of Theorem 8.10)
and mass `t_{m+1}`; `J_m`, `N_m`, `P_{m+1}` of the chain at `(ν_m, t_m)`; `‖·‖` is `norm4 ϱ'` (`e.norm4`). `F` is defined by
the identity. `C` may depend on `A` and `K'`.

The statement also concludes that `H_{m+1}` has coordinates, so that it is not void, and the entrywise bound from which the norm
bound is derived (line 2082: "with `|F| ≤ C(ε_* + g_m³)⟦1⟧_{ϱ'}` and `‖⟦1⟧_{ϱ'}‖ ≤ C`"), which Step 6 uses for `|F_4^{(m+1)}|`
(line 2100). There `ε_* = C_A(K'g_m³ + ag_m)` with `C_A` independent of `K'`: with `a ≤ Ag_m` the term `C_Aag_m ≤ C_AAg_m²` is
absorbed by `K'` large, which a constant depending on `K'` would not allow. -/
def QuarticStep.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ K : ℝ, 0 < K → ∀ A : ℝ, 1 ≤ A → ∃ C_A > (0 : ℝ), ∀ᶠ K' in atTop, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
  ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
    InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
    let N' := levelSide Q b M (m + 1)
    let t := s.sched m
    let H' := rgStep b N' H
    let P' := quarticProfile b (m + 1) N' ν ((b : ℝ) ^ 2 * t)
    let Nm := stepN b m N' ν t
    StepDomain b N' H ∧ 0 < tensorTotal P' ∧
    (∃ ν' r' g' : ℝ, IsCoords b (m + 1) N' θ (s.sched (m + 1)) H' ν' r' g') ∧
    ∀ ν' r' g' : ℝ, IsCoords b (m + 1) N' θ (s.sched (m + 1)) H' ν' r' g' →
      let F := fun xs : Fin 4 → TorusSite N' => coordF4 b (m + 1) N' (s.sched (m + 1)) H' ν' g' xs -
        contractJ b m N' ν t (coordF4 b m (b * N') t H ν gm) xs -
        ν ^ 4 * gm ^ 2 * (Nm xs - tensorTotal Nm / tensorTotal P' * P' xs)
      norm4 ϱ' F ≤ C * (gm ^ 3 + a * gm) ∧
      ∀ xs, |F xs| ≤ C_A * (K' * gm ^ 3 + a * gm) * env ϱ' 1 xs

/-- **Theorem 8.10, part (c)** (Steps 5–7 of the proof, paper lines 2084–2111).

Paper: *… `H_{m+1}` … is admissible of size `K√g_{m+1}` and has remainder at most `K'g_{m+1}²`. … `r_{m+1} = b²r_m +
O(g_m² + ag_m)`, where the constant in the last error does not depend on `K'`.*

Lean form: setting of the module docstring with `K` beyond a threshold (Step 7); `C_A` (the error of `r_{m+1}`) comes before
`K'`; the coordinates of `H_{m+1}` are any (unique by part (a)); the constants of Definition 7.3 are those of the setting. -/
def OneStep.partC.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ K in atTop, ∀ A : ℝ, 1 ≤ A → ∃ C_A > (0 : ℝ), ∀ᶠ K' in atTop, ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
  ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
    InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
    let N' := levelSide Q b M (m + 1)
    let H' := rgStep b N' H
    StepDomain b N' H ∧
    ∀ ν' r' g' : ℝ, IsCoords b (m + 1) N' θ (s.sched (m + 1)) H' ν' r' g' →
      |r' - (b : ℝ) ^ 2 * r| ≤ C_A * (gm ^ 2 + a * gm) ∧
      RemainderLE b (m + 1) N' ϱ' θ (s.sched (m + 1)) H' ν' r' g' (K' * g' ^ 2) ∧
      IsAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N' (K * Real.sqrt g') H'

/-- **Theorem 8.10** (`t.step`, paper lines 2007–2018): the conjunction of its three parts. -/
def OneStep.Stmt : Prop :=
  OneStep.partA.Stmt ∧ OneStep.partB.Stmt ∧ OneStep.partC.Stmt

end Phi44
