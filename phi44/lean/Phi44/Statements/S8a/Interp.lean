module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# One step of the reference with a perturbation, and cumulants of the perturbation: Lemmas 8.6 and 8.8

* `InterpolatedStep.Stmt` — Lemma 8.6 (`l.interp`, line 1871).
* `PerturbationCumulants.Stmt` — Lemma 8.8 (`l.cumbd`, line 1932).

**The setting of line 1855.** "`(n, θ')` is a stop, `m < n`, and `H_m` is in the window with an allowance `a ≤ A g_m`. We
use the chain at the stiffness `ν = ν_m` and the mass `t = t_m`." In Lean: the constants of Section 7.2 in the order of
Section 7 (`ϱ, κ, δ, Λ, ϱ'`, then `b` large and odd, then `θ, Λ', ς`, each "for all sufficiently small/large", with
`γ = κδ`), then the depth ratio `Q` (`IsDepthRatio`), then `K`, `A`, `K'`, then `g` small (line 1655); then the torus of depth
`M`, a stop `s`, a level `m < s.n`, an energy `H` at level `m` (side `b * N'`, `N' = levelSide Q b M (m + 1)`), its
coordinates `(ν, r, gm)` and an allowance `0 ≤ a ≤ A gm`, with `InWindow … (s.sched m) K K' g a H ν r gm`.

`E_s[·|φ']` (line 1867) is `conditionalLaw b (interpEnergy b m (b * N') ν t H s) φ'`; `var_s`, `cov_s`, `cum_s`
are `jointCumulant` of this law with two or three entries.

**Domains.** Both statements conclude `HasGibbsDensity` of every potential whose law they read and `HasJointMoments`
of every family whose cumulant they read (`S7b`); Lemma 8.6 also concludes `StepDomain b N' H`, so that `rgStep b N' H` is
the paper's `H_{m+1}`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace Phi44

/-- **Lemma 8.6** (`l.interp`, paper lines 1871–1883, proof 1821–1831; used at 1965–1991, 2028, 2155,
2467, 2473).

Paper: *Let `g` be sufficiently small depending on `A` and `K'`.
(i) `H_m` is admissible of size `K√g_m` with `ν` and `t` in (i) of Definition 7.3, and `½⟨φ, C_m⁻¹φ⟩ + sV` is a mixture for
`s ∈ [0, 1]`.
(ii) Up to additive constants, `H_{m+1}(φ') = ½⟨φ', C_{m+1}⁻¹φ'⟩ + E_0[V|φ'] - ½var_0(V|φ') + ∫_0^1 (1-s)²/2 cum_s(V,V,V|φ') ds`,
and `E_1[F|φ'] = E_0[F|φ'] - cov_0(F, V|φ') + ∫_0^1 (1-s) cum_s(F, V, V|φ') ds` for smooth `F` with derivatives of at most
exponential growth.
(iii) `∂^k E_0[F|φ'] = E_0[J_m^{(k)}∂^kF|φ']`, and the average of `∂^k E_0[F|φ']` is `J_m^{(k)}E[∂^kF(φ_m)]`.*

Form of the Lean statement.
* Setting of line 1855 (module docstring). `K > 0` and `K' > 0` are arbitrary; `g` is small depending on everything before.
* (i): `AdmBase` at `(ν, t)` with the size `K√gm`, and `IsMixture` with sizes at most `K√gm`, for every
  `s ∈ [0, 1]` (the mixture is up to an additive constant, as in Section 7).
* (ii): `H_{m+1} = rgStep b N' H`, `C_{m+1} = C_{m+1}(ν, b²t)`. "Up to additive constants": one constant for all `φ'`. The
  integrals over `s` are asserted to exist (interval integrability).
* The class of `F`. The paper writes "smooth `F` with derivatives of at most exponential growth" (line 1880), and Lemma 8.21
  applies (ii) and (iii) with `k = 3` to a smooth `F` of which only the derivatives up to the third are bounded (lines 2539, 2545).
  The proof reads no derivative of `F` in (ii) and those of order at most `k` in (iii). So (ii) is stated for continuous `F` of
  at most exponential growth (`HasExpGrowthDerivsThrough 0`), and (iii) at the order `k` for `HasExpGrowthDerivsThrough k`. Both
  classes contain the paper's (`HasExpGrowthDerivs.through`), so the statement is stronger.
* (ii) also states the two derivative formulas of line 1890, from which the paper derives it, and the first-order identity
  `E_1[F|φ'] = E_0[F|φ'] - ∫_0^1 cov_s(F, V|φ') ds`, which line 2539 uses ("by the interpolation of Lemma 8.6").
* (iii): `E_0[F|·]` is smooth, so that `∂^k` is the derivative; `J_m^{(k)}` is `contractJ`; the average is under
  `refLaw b (m+1) N' ν (b²t)`. The integrability of every integrand is a conclusion.
* Domains: module docstring; the covariances at both levels are positive definite. -/
def InterpolatedStep.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ K : ℝ, 0 < K → ∀ A : ℝ, 1 ≤ A → ∀ K' : ℝ, 0 < K' → ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
  ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
    InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
    let N' := levelSide Q b M (m + 1)
    let t := s.sched m
    let cst : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
    let μ := fun (u : ℝ) (φ' : TorusField N') => conditionalLaw b (interpEnergy b m (b * N') ν t H u) φ'
    let V := stepV b m (b * N') ν t H
    -- the domains
    (StepDomain b N' H ∧ (refCov b m (b * N') ν t).PosDef ∧ (refCov b (m + 1) N' ν ((b : ℝ) ^ 2 * t)).PosDef ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ φ', HasGibbsDensity (conditionalPotential b (interpEnergy b m (b * N') ν t H u) φ') ∧
        HasJointMoments (μ u φ') ![V, V, V]) ∧
    -- (i)
    (AdmBase cst b m (b * N') (K * Real.sqrt gm) H ν t ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, IsMixture cst b m (b * N') (K * Real.sqrt gm) (interpEnergy b m (b * N') ν t H u)) ∧
    -- (ii)
    ((∀ φ', IntervalIntegrable (fun u => jointCumulant (μ u φ') ![V, V, V]) volume 0 1) ∧
      (∃ c : ℝ, ∀ φ', rgStep b N' H φ' =
        refQuad b (m + 1) N' ν ((b : ℝ) ^ 2 * t) φ' + (∫ φ, V φ ∂μ 0 φ') - 1 / 2 * jointCumulant (μ 0 φ') ![V, V] +
          (∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / 2 * jointCumulant (μ u φ') ![V, V, V]) + c) ∧
      ∀ F : TorusField (b * N') → ℝ, HasExpGrowthDerivsThrough 0 F → ∀ φ',
        (∀ u ∈ Set.Icc (0 : ℝ) 1, HasJointMoments (μ u φ') ![F, V, V] ∧
          HasDerivWithinAt (fun u' => ∫ φ, F φ ∂μ u' φ') (-jointCumulant (μ u φ') ![F, V]) (Set.Icc 0 1) u ∧
          HasDerivWithinAt (fun u' => jointCumulant (μ u' φ') ![F, V]) (-jointCumulant (μ u φ') ![F, V, V])
            (Set.Icc 0 1) u) ∧
        IntervalIntegrable (fun u => jointCumulant (μ u φ') ![F, V]) volume 0 1 ∧
        ∫ φ, F φ ∂μ 1 φ' = (∫ φ, F φ ∂μ 0 φ') - ∫ u in (0 : ℝ)..1, jointCumulant (μ u φ') ![F, V] ∧
        IntervalIntegrable (fun u => jointCumulant (μ u φ') ![F, V, V]) volume 0 1 ∧
        ∫ φ, F φ ∂μ 1 φ' = (∫ φ, F φ ∂μ 0 φ') - jointCumulant (μ 0 φ') ![F, V] +
          ∫ u in (0 : ℝ)..1, (1 - u) * jointCumulant (μ u φ') ![F, V, V]) ∧
    -- (iii)
    ∀ (k : ℕ) (F : TorusField (b * N') → ℝ), HasExpGrowthDerivsThrough k F →
      (∀ φ', Integrable F (μ 0 φ')) ∧
      ContDiff ℝ ∞ (fun ψ => ∫ φ, F φ ∂μ 0 ψ) ∧
      (∀ xs : Fin k → TorusSite (b * N'), Integrable (fun φ => derivEntry k F φ xs) (refLaw b m (b * N') ν t)) ∧
      ∀ ys : Fin k → TorusSite N',
        (∀ φ', Integrable (fun φ => contractJ b m N' ν t (derivEntry k F φ) ys) (μ 0 φ') ∧
          derivEntry k (fun ψ => ∫ φ, F φ ∂μ 0 ψ) φ' ys = ∫ φ, contractJ b m N' ν t (derivEntry k F φ) ys ∂μ 0 φ') ∧
        Integrable (fun φ' => derivEntry k (fun ψ => ∫ φ, F φ ∂μ 0 ψ) φ' ys)
          (refLaw b (m + 1) N' ν ((b : ℝ) ^ 2 * t)) ∧
        ∫ φ', derivEntry k (fun ψ => ∫ φ, F φ ∂μ 0 ψ) φ' ys ∂refLaw b (m + 1) N' ν ((b : ℝ) ^ 2 * t) =
          contractJ b m N' ν t (refAvgDeriv b m (b * N') ν t k F) ys

/-- **Lemma 8.8** (`l.cumbd`, paper lines 1932–1939, proof 1877–1883).

Paper: *Let `g` be sufficiently small depending on `A` and `K'`. Let `2 ≤ l ≤ 3`, `1 ≤ k ≤ 8` and `s ∈ [0, 1]`, and let
`|∂F_j(φ)| + |∂²F_j(φ)| ≤ K_j⟦1⟧_{ϱ'}(·; φ)` for `j ≤ l` and all `φ`. Then
`|∂^k cum_s(F_1, …, F_l|φ')| ≤ C K_1 ⋯ K_l ⟦1⟧_{2ϱ'}(·; φ')`. For `Q_1`, `V_2`, `V_4`, `V_r` and `V` this bound on `F_j`
holds with
`K_j = C`, `C|r_m|`, `Cg_m`, `CK'g_m²` and `C_A g_m`, where `C_A` does not depend on `K'`.*

Form of the Lean statement.
* Setting of line 1855 (module docstring of the file).
* Constants: `C` after the setup (it may depend on `b`, line 1655) and before `A`, `K`, `K'`; `C_A` after `A` and before `K`,
  `K'`. The paper writes `C` for constants independent of `A` and `K'`; we also make both independent of `K`, which the proof
  gives (the cumulant bound of Proposition 7.11 depends only on `b` and the orders once the size is at most `ε_0`, and the
  bounds on `Q_1, V_2, V_4, V_r, V` do not involve `K`) and which Step 7 of the proof of Theorem 8.10 needs (line 2111: "`C`
  does not depend on `K`").
* `|∂F_j| + |∂²F_j| ≤ K_j⟦1⟧`: the two tensors have one and two indices; read as both bounds (`DerivBound … 1` and `… 2`).
  `F_j` is twice differentiable (`F_j` and its derivative are differentiable), which the paper's bounds presuppose; no continuity
  of `∂²F_j` is assumed, as in the class of local factors of Proposition 7.11 (`IsLocalFactor`), from which the bound follows.
  The conclusion asserts that the cumulant is a `C⁸` function of `φ'`, which comes from the law and not from the `F_j` (the
  exponent is linear in `φ'`), and that its law and moments exist (`HasGibbsDensity`, `HasJointMoments`).
* `V_2 = νr_mQ_1`, `V_4 = quarticPart`, `V_r = stepVr`, `V = stepV`. -/
def PerturbationCumulants.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∃ C > (0 : ℝ), ∀ A : ℝ, 1 ≤ A → ∃ C_A > (0 : ℝ),
  ∀ K : ℝ, 0 < K → ∀ K' : ℝ, 0 < K' → ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
  ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
    InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
    let N' := levelSide Q b M (m + 1)
    let t := s.sched m
    let μ := fun (u : ℝ) (φ' : TorusField N') => conditionalLaw b (interpEnergy b m (b * N') ν t H u) φ'
    (∀ l ∈ ({2, 3} : Finset ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ 8 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (F : Fin l → TorusField (b * N') → ℝ) (Kj : Fin l → ℝ),
        (∀ j, Differentiable ℝ (F j) ∧ Differentiable ℝ (fderiv ℝ (F j))) →
        (∀ j, DerivBound ϱ' 1 (F j) (Kj j)) → (∀ j, DerivBound ϱ' 2 (F j) (Kj j)) →
        (∀ φ', HasGibbsDensity (conditionalPotential b (interpEnergy b m (b * N') ν t H u) φ') ∧
          HasJointMoments (μ u φ') F) ∧
        ContDiff ℝ 8 (fun ψ => jointCumulant (μ u ψ) F) ∧
        ∀ (φ' : TorusField N') (ys : Fin k → TorusSite N'),
          |derivEntry k (fun ψ => jointCumulant (μ u ψ) F) φ' ys| ≤
            C * (∏ j, Kj j) * envGrowth (2 * ϱ') 1 ys φ') ∧
    (∀ i ∈ ({1, 2} : Finset ℕ),
      DerivBound ϱ' i (massQuad b m (b * N') ν t) C ∧
      DerivBound ϱ' i (fun φ => ν * r * massQuad b m (b * N') ν t φ) (C * |r|) ∧
      DerivBound ϱ' i (quarticPart b m (b * N') ν t gm) (C * gm) ∧
      DerivBound ϱ' i (stepVr b m (b * N') ν t r gm H) (C * K' * gm ^ 2) ∧
      DerivBound ϱ' i (stepV b m (b * N') ν t H) (C_A * gm))

end Phi44
