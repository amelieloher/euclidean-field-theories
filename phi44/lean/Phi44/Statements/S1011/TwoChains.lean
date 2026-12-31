module

public import Phi44.Defs.S1011.Chains
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 11.1 (`l.chains`, paper line 3456): two chains
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- Hypothesis (H1) of Lemma 11.1 for one energy (paper, line 3443): `H` is admissible of size at most `ε₀` with
`t ≤ b⁻²θ` in (i), or equals `½⟨φ, C_i⁻¹(ν, t)φ⟩` (up to an additive constant, which no law sees) with `ν ∈ [1/2, 2]` and
`t ∈ (0, b⁻²θ]`. -/
def IsChainEnergy (K : AdmConstants) (b : ℕ) [NeZero b] (i N : ℕ) [NeZero N] (ε₀ : ℝ) (H : TorusField N → ℝ) :
    Prop :=
  (∃ ε ≤ ε₀, IsStepAdmissible K b i N ε H) ∨
    ∃ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∃ t ∈ Set.Ioc (0 : ℝ) (K.θ / (b : ℝ) ^ 2), ∃ c : ℝ,
      ∀ φ, H φ = 1 / 2 * (φ ⬝ᵥ ((refCov b i N ν t)⁻¹ *ᵥ φ)) + c

/-- **Lemma 11.1** (`l.chains`, paper `phi44.tex` lines 3456–3473, proof 3407–3456, setting 3351–3384, *Two chains*).

Paper: *Let `𝖠` and `𝖡` satisfy (H1)–(H3), let `k ≤ i ≤ n`, and let `F` be a `C¹` function of the field at level `i` with
`‖F‖_⋆ < ∞`. The constants `C` may depend on `C_𝖧`. Then (e.twochains)
`|𝖣_iF| ≤ C (∑_{j=i}^{n-1} 2^{i-j} a_j + 2^{i-n}) ‖F‖_⋆`. If `i < n` and `V` is an even mixture of size at most `ε₀` at
level `i`, then (i) `‖E_V[F | ·]‖_⋆ ≤ ½‖F‖_⋆`; (ii) `|E_𝖠[F(φ_i) - E_V[F | φ_{i+1}]]| ≤ C a_i ‖F‖_⋆` if `V = H_i^𝖡`;
(iii) for a Wick product `F` as above [of degree at most four, at any sites, with respect to a covariance with entries at
most `C_𝖧`], and `𝖧, 𝖧'` satisfying the bound of (H3) with `a, a'` for `a_i`,
`‖cov_V(F, 𝖧 | ·)‖_⋆ ≤ C a` and `E_𝖠[|cum_V(F, 𝖧, 𝖧' | φ_{i+1})|] ≤ C a a'`.*
Hypotheses (lines 3443–3447), for `k ≤ i < n`: (H1) each of `H_i^𝖠, H_i^𝖡` is admissible of size at most `ε₀` with
`t ≤ b⁻²θ` in (i), or equals `½⟨φ, C_i⁻¹(ν, t)φ⟩` with `ν ∈ [1/2, 2]`, `t ≤ b⁻²θ`, where `ε₀` is that of Proposition 7.9;
(H2) `E_𝖠[e^{8|φ_i(x)|}] + E_𝖡[e^{8|φ_i(x)|}] ≤ C_𝖧` for all `x`, also if `i = n`; (H3) `𝖧_i = H_i^𝖠 - H_i^𝖡` satisfies
`|∂𝖧_i| + |∂²𝖧_i| ≤ a_i ⟦1⟧_{ϱ'/4}(·; φ)` for all `φ`. Line 3351: `b` is also larger than an absolute constant fixed in
this proof.

Form of the Lean statement.
* **Order of the constants** ("∃ absolute `b_min`; ∀ `b ≥ b_min`, `C_𝖧` ∃ `C`"): the constants
  of Section 7 in the order of `ConditionalLawBounds.Stmt` (`c₀, ϱ, γ/δ, δ, Λ, ζ, ϱ'`, each for all sufficiently small or
  large values), then `b` sufficiently large (`∀ᶠ b in atTop`, after the constants before `b`: "absolute"), then `ε₀`
  sufficiently small (the `ε₀` of Proposition 7.9 is any sufficiently small number), `θ ∈ (0, 1/2]`, `Λ'`, `ς`, then
  `C_𝖧`, then `C`. `C` depends on all of them and on nothing else (not on the torus, the levels, the chains, `F`, `a`).
* **Parts.** (i) and the first bound of (iii) concern one step only (a mixture `V` at level `m` and one conditional law);
  they are stated for every level `m` and every even side `N'` of the next level, which is what the proof gives (the chains
  do not enter). (e.twochains), (ii) and the second bound of (iii), which use the chains, are stated for chains on the
  levels `k ≤ i ≤ n` of the torus of depth `M ≥ n` and side `Q b^M` (`Q` even).
* **Chains** are given by their energies (`IsChain`, `Defs/Chains.lean`): the law of `φ_i` in `𝖠` is
  `gibbsLaw (HA i)`, the law given `φ_{i+1}` is `conditionalLaw b (toStep _ (HA i))`. `𝖣_iF = ∫ F d(gibbsLaw (HA i)) -
  ∫ F d(gibbsLaw (HB i))`; `E_𝖠[F(φ_i) - E_V[F | φ_{i+1}]] = ∫ F dA_i - ∫ 𝒫_V F dA_{i+1}` (the joint law of a chain).
* `‖F‖_⋆`: every bound holds for every admissible `𝖿` (`IsStarBound F 𝖿`) with `∑𝖿` in place of `‖F‖_⋆`; (i) and (iii)
  assert an admissible `𝖿'` for the new function, which includes that it is `C¹`. This is equivalent to the paper (the
  norm is an infimum), and (i) is slightly stronger (no `ε` of room).
* **Derivatives of `𝖧, 𝖧'` in (iii)**: the paper's `𝖧, 𝖧'` are smooth
  (differences of energies, line 3448) and the proof differentiates them (lines 3515–3523). `DerivBound` reads Lean's
  `iteratedFDeriv`, which is `0` where a function is not differentiable, so a step function would satisfy it with `a = 0` and
  make the bound false. The hypotheses `Differentiable ℝ 𝖧`, `Differentiable ℝ (fderiv ℝ 𝖧)` (and the same for `𝖧'`) say
  that the derivatives that `DerivBound` bounds exist; every use (differences of tuned energies) satisfies them. In (H3) the
  difference `H_i^𝖠 - H_i^𝖡` is smooth by (H1) (`IsRegularEnergy` in the admissible case, a quadratic form otherwise).
* **(H2)** is stated with lower integrals, so that it includes integrability. **(H3)**, "`|∂𝖧| + |∂²𝖧| ≤ a⟦1⟧(·; φ)`" for a
  one-index and a two-index tensor, is read as the two bounds (`DerivBound` with `k = 1, 2`), as
  Section 8 reads the analogous `|F_4| + |E[∂⁶H]|` (line 1700). In (H1) the Gaussian energy may differ from
  `½⟨φ, C_i⁻¹φ⟩` by a constant (a weaker hypothesis; the laws are the same).
* **Junk values.** The laws of the chains are read only where `IsChain` gives `HasGibbsDensity` and `StepDomain`
  (hypotheses: the paper's chains have these densities; the step domain is automatic). For a mixture `V`, (i) and (iii)
  conclude `StepDomain b N' V`, equivalently `HasGibbsDensity (conditionalPotential b V φ')` for every `φ'` (so every
  `conditionalLaw b V φ'` is a probability law with a density, `stepDomain_iff_hasGibbsDensity`), (i) the integrability of `F` under every conditional law (so `condExp` is
  `E_V[F | φ']`), the covariance and the cumulant `HasJointMoments` of their families (index sets `Fin 2`, `Fin 3`, nonempty;
  so Mathlib's `covariance` and `jointCumulant` are the paper's). (e.twochains) asserts the integrability of `F` under both
  laws, (ii) that of `F` under the conditional laws of `𝖡` and of `𝒫_{H_i^𝖡}F` under `𝖠`; the mean of `|cum|` in (iii) is a
  lower integral. All exponential moments: Proposition 7.9.
* "Even mixture of size at most `ε₀` at level `i`": `IsMixture` and `V(-φ) = V(φ)`.
* The Wick product "as above" (line 3453): `wickProduct Cv d xs` with `d ≤ 4`, any sites, `|Cv(x,y)| ≤ C_𝖧` (symmetric or
  not: the proof of (iii) uses only that `F` is a polynomial of degree at most four with coefficients bounded in terms of
  `C_𝖧`; every use has the symmetric `C_i(ν, t)`). -/
def TwoChains.Stmt : Prop :=
  ∀ᶠ _c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ _ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ, ∀ [NeZero b], Odd b → ∀ CH : ℝ, 0 < CH → ∃ C > (0 : ℝ),
    -- (i) and the first bound of (iii): one step from level `m` (side `b N'`) to level `m + 1` (side `N'`)
    (∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
      IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → (∀ φ, V (-φ) = V φ) →
        StepDomain b N' V ∧
        (∀ (F : TorusField (b * N') → ℝ) (f : TorusSite (b * N') → TorusSite (b * N') → ℝ), IsStarBound F f →
          (∀ φ', Integrable F (conditionalLaw b V φ')) ∧
          ∃ f' : TorusSite N' → TorusSite N' → ℝ, IsStarBound (condExp b V F) f' ∧ starSum f' ≤ starSum f / 2) ∧
        ∀ (Cv : TorusSite (b * N') → TorusSite (b * N') → ℝ), (∀ x y, |Cv x y| ≤ CH) →
        ∀ (d : ℕ), d ≤ 4 → ∀ (xs : Fin d → TorusSite (b * N')) (Hd : TorusField (b * N') → ℝ) (a : ℝ), 0 ≤ a →
          Differentiable ℝ Hd → Differentiable ℝ (fderiv ℝ Hd) →
          DerivBound (ϱ' / 4) 1 Hd a → DerivBound (ϱ' / 4) 2 Hd a →
          (∀ φ', HasGibbsDensity (conditionalPotential b V φ') ∧
            HasJointMoments (conditionalLaw b V φ') ![wickProduct Cv d xs, Hd]) ∧
          ∃ f' : TorusSite N' → TorusSite N' → ℝ,
            IsStarBound (fun φ' => covariance (wickProduct Cv d xs) Hd (conditionalLaw b V φ')) f' ∧
              starSum f' ≤ C * a) ∧
    -- (e.twochains), (ii) and the second bound of (iii): two chains on the levels `k ≤ i ≤ n ≤ M`
    ∀ (Q : ℕ) [NeZero Q], Even Q → ∀ (M k n : ℕ) (hnM : n ≤ M)
      (HA HB : (i : ℕ) → TorusField (levelSide Q b M i) → ℝ) (a : ℕ → ℝ),
      IsChain b Q M k n HA → IsChain b Q M k n HB →
      -- (H1)
      (∀ i, k ≤ i → i < n → IsChainEnergy ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b i (levelSide Q b M i) ε₀ (HA i) ∧
        IsChainEnergy ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b i (levelSide Q b M i) ε₀ (HB i)) →
      -- (H2)
      (∀ i, k ≤ i → i ≤ n → ∀ x,
        (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HA i)) +
          ∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HB i) ≤ ENNReal.ofReal CH) →
      -- (H3)
      (∀ i, k ≤ i → i < n → 0 ≤ a i ∧ DerivBound (ϱ' / 4) 1 (fun φ => HA i φ - HB i φ) (a i) ∧
        DerivBound (ϱ' / 4) 2 (fun φ => HA i φ - HB i φ) (a i)) →
      -- (e.twochains)
      (∀ i, k ≤ i → i ≤ n → ∀ (F : TorusField (levelSide Q b M i) → ℝ) (f), IsStarBound F f →
        Integrable F (gibbsLaw (HA i)) ∧ Integrable F (gibbsLaw (HB i)) ∧
        |(∫ φ, F φ ∂gibbsLaw (HA i)) - ∫ φ, F φ ∂gibbsLaw (HB i)| ≤
          C * (∑ j ∈ Finset.Ico i n, (1 / 2 : ℝ) ^ (j - i) * a j + (1 / 2 : ℝ) ^ (n - i)) * starSum f) ∧
      -- (ii)
      (∀ i, k ≤ i → ∀ hi : i < n, ∀ (F : TorusField (levelSide Q b M i) → ℝ) (f), IsStarBound F f →
        (∀ φ', Integrable (toStep (hi.trans_le hnM) F) (conditionalLaw b (toStep (hi.trans_le hnM) (HB i)) φ')) ∧
        Integrable (condExp b (toStep (hi.trans_le hnM) (HB i)) (toStep (hi.trans_le hnM) F))
          (gibbsLaw (HA (i + 1))) ∧
        |(∫ φ, F φ ∂gibbsLaw (HA i)) -
            ∫ φ', condExp b (toStep (hi.trans_le hnM) (HB i)) (toStep (hi.trans_le hnM) F) φ' ∂gibbsLaw (HA (i + 1))| ≤
          C * a i * starSum f) ∧
      -- (iii), second bound
      (∀ i, k ≤ i → i < n → ∀ V : TorusField (b * levelSide Q b M (i + 1)) → ℝ,
        IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b i (b * levelSide Q b M (i + 1)) ε₀ V → (∀ φ, V (-φ) = V φ) →
        ∀ (Cv : TorusSite (b * levelSide Q b M (i + 1)) → TorusSite (b * levelSide Q b M (i + 1)) → ℝ),
        (∀ x y, |Cv x y| ≤ CH) → ∀ (d : ℕ), d ≤ 4 → ∀ (xs : Fin d → TorusSite (b * levelSide Q b M (i + 1)))
        (Hd Hd' : TorusField (b * levelSide Q b M (i + 1)) → ℝ) (a₁ a₂ : ℝ), 0 ≤ a₁ → 0 ≤ a₂ →
        Differentiable ℝ Hd → Differentiable ℝ (fderiv ℝ Hd) →
        DerivBound (ϱ' / 4) 1 Hd a₁ → DerivBound (ϱ' / 4) 2 Hd a₁ →
        Differentiable ℝ Hd' → Differentiable ℝ (fderiv ℝ Hd') →
        DerivBound (ϱ' / 4) 1 Hd' a₂ → DerivBound (ϱ' / 4) 2 Hd' a₂ →
        (∀ φ', HasGibbsDensity (conditionalPotential b V φ') ∧
          HasJointMoments (conditionalLaw b V φ') ![wickProduct Cv d xs, Hd, Hd']) ∧
        ∫⁻ φ', ENNReal.ofReal |jointCumulant (conditionalLaw b V φ') ![wickProduct Cv d xs, Hd, Hd']|
            ∂gibbsLaw (HA (i + 1)) ≤ ENNReal.ofReal (C * a₁ * a₂))

end Phi44
