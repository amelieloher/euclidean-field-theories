module

public import Phi44.Defs.S1011.TwoTori
public import Phi44.Defs.S1011.Chains
public import Phi44.Defs.S1011.Domains

/-!
# Lemmas 11.5 (`l.twotori`, line 3605), 11.6 (`l.qdiff`, line 3639) and 11.7 (`l.cum`, line 3678)

Common form of the three statements.
* The tuned tori are those of any `T : TunedFlow D g`. `𝖠` is the tuned torus of depth `M`, `𝖡` that of depth
  `M - 1` read at the same levels (`Defs/TwoTori.lean`): `g_i = T.coup M i`, `ν_i = T.nu M i`, `g_i' = primeG T M i`,
  `ν_i' = primeNu T M i`, `𝗊_i = twoToriQ T M i`, `H_i^𝖡 = primeEnergy T M i`, `t_i = schedAt b M θ i` (also the mass of level
  `i` of `𝖡`), `ℓ_m = b^m`.
* Order: `ϱ'` small where it appears (before `κ` and `b` in the
  global order), the setup of the tuned tori (`TunedSetup.Eventually`: `κ`, `b` large and odd, `θ` small, the even ratio
  `Q`, `C̄` and `K'` large); then the power `c` and the constant `C`; then `g` small; then `T`, `m ≥ 1`, then `M₀` depending on
  `g` and `m`, then `M ≥ M₀`.
* A statement that reads `flowEnergy` or a law of a tuned torus concludes `FlowInDomain` for the tori it reads
  (depths `M` and `M - 1`); one that reads a Gaussian law or matrix at a stiffness `ν_m` of the torus concludes
  `ν_m ∈ [1/2, 2]` (then `C_i(ν_m, t)` is positive definite: background `ReferenceInvertible` of Section 7). The paper fixes one power `c` with `b^c ≤ 3/2` for
  the whole section (line 3424); each bound is monotone in `c`, so an existential `c` in each statement loses nothing (a user
  takes the least of the powers it meets).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- **Lemma 11.5** (`l.twotori`, paper `phi44.tex` lines 3605–3624, proof 3556–3566, *Two tori at the same levels*).

Paper: *Let `g` be sufficiently small, `m ≥ 1` and `M ≥ M₀(g, m)`. For `1 ≤ i ≤ 2m`,
(e.twocoord) `|ν_i - ν_i'| + |g_i - g_i'| ≤ C(g_i² + g_m³)`. For `m ≤ i ≤ 2m`, (e.twoflow) `g_i ≤ Cg_m`,
`|ν_i - ν_m| ≤ Cg_m`, `|𝗊_i| ≤ Cg_m²`, `|𝗊_{i+1} - 𝗊_i| ≤ C(g_m³ + ℓ_m^{-c})`. For `1 ≤ i ≤ 2m`, at the same stiffness
`ν ∈ [1/2, 2]` and the mass `t_i`, (e.twomatrix) `|(C_i⁻¹ - C'_{i-1}⁻¹)(x,y)| ≤ Cℓ_i^{-c}e^{-c_*|x-y|/2}`,
`|(J_i - J'_{i-1})(x,y)| ≤ Cℓ_i^{-c}e^{-c_*|x-by|/(2b)}`.*

Form.
* The primed matrices are those of level `i - 1` of the torus of side `L/b`, at the same `ν` and mass (line 789):
  `refCov b (i-1) N ν t_i`, `refJ b (i-1) N' ν t_i`, with `N = levelSide Q b M i`, `N' = levelSide Q b M (i + 1)`.
* **Rates in (e.twomatrix).** The rates `c_*/2` and `c_*/(2b)` are replaced by `ϱ'` and `ϱ'/b`, where `ϱ' ≤ c_*/2` is the
  rate of Definition 7.3 (line 3424): a weaker bound, and exactly the one the uses take ("since `ϱ' ≤ c_*/2`", lines 3658,
  3692, 3696, 3720; clause (i) of Definition 7.3 needs `⟦1⟧_{ϱ'}`). This avoids a second copy of the existential rate `c_*`.
* The conclusion also records `M > 2m + 1` (the choice of `M₀`, line 3628), which the users need for the levels `2m + 1`.
* `ℓ_i^{-c}` is `D.ell i ^ (-c)` (real power of `ℓ_i = b^i`). -/
def TwoToriSameLevels.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ T : TunedFlow D g, ∀ m : ℕ, 1 ≤ m → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      2 * m + 1 < M ∧
      -- (e.twocoord)
      (∀ i, 1 ≤ i → i ≤ 2 * m →
        |T.nu M i - primeNu T M i| + |T.coup M i - primeG T M i| ≤ C * (T.coup M i ^ 2 + T.coup M m ^ 3)) ∧
      -- (e.twoflow)
      (∀ i, m ≤ i → i ≤ 2 * m →
        T.coup M i ≤ C * T.coup M m ∧
        |T.nu M i - T.nu M m| ≤ C * T.coup M m ∧
        |twoToriQ T M i| ≤ C * T.coup M m ^ 2 ∧
        |twoToriQ T M (i + 1) - twoToriQ T M i| ≤ C * (T.coup M m ^ 3 + D.ell m ^ (-c))) ∧
      -- (e.twomatrix)
      (∀ i, 1 ≤ i → i ≤ 2 * m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y : TorusSite (D.levSide M i),
        |(refCov D.b i (D.levSide M i) ν (schedAt D.b M D.θ i))⁻¹ x y -
            (refCov D.b (i - 1) (D.levSide M i) ν (schedAt D.b M D.θ i))⁻¹ x y| ≤
          C * D.ell i ^ (-c) * Real.exp (-ϱ' * torusDist x y)) ∧
      ∀ i, 1 ≤ i → i ≤ 2 * m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        ∀ (x : TorusSite (D.b * D.levSide M (i + 1))) (y : TorusSite (D.levSide M (i + 1))),
          |refJ D.b i (D.levSide M (i + 1)) ν (schedAt D.b M D.θ i) x y -
              refJ D.b (i - 1) (D.levSide M (i + 1)) ν (schedAt D.b M D.θ i) x y| ≤
            C * D.ell i ^ (-c) * Real.exp (-ϱ' * torusDist x (scaleSite D.b y) / D.b)

/-- **Lemma 11.6** (`l.qdiff`, paper `phi44.tex` lines 3639–3645, proof 3577–3602, *The quartic part of the difference*).

Paper: *Let `g` be sufficiently small, `m ≥ 1` and `M ≥ M₀(g, m)`. For `m ≤ i ≤ 2m`,
`‖E_{ν_m}[∂⁴𝖧_i(φ_i)] - 6𝗊_iP_i‖ ≤ C(g_m³ + ℓ_m^{-c} + 2^{-m})`, where `P_i` is taken at the stiffness `ν_m`.*

Form. `𝖧_i = H_i^𝖠 - H_i^𝖡` with `H_i^𝖠 = flowEnergy b Q M λ_M g i` (`λ_M = T.lam M`) and `H_i^𝖡 = primeEnergy T M i`; `E_{ν_m}[∂⁴𝖧_i(φ_i)]` is
`refAvgDeriv b i N ν_m t_i 4 𝖧_i` (the mean under the Gaussian chain at stiffness `ν_m`, mass `t_i`), and the
integrability of its entries is part of the conclusion (no junk value). `P_i = quarticProfile b i N ν_m t_i`. The norm is
`e.norm4` (`norm4 ϱ'`, line 786). `FlowInDomain` at depths `M`, `M - 1` and `ν_m ∈ [1/2, 2]` are concluded,
and `2m + 1 < M` (the choice of `M₀` in Lemma 11.5, line 3627), so that the levels `i ≤ 2m` read at depth `M` and the
native levels `i - 1` read at depth `M - 1` exist and the tuned torus of depth `M - 1` has depth `≥ 1`. -/
def QuarticDifference.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ T : TunedFlow D g, ∀ m : ℕ, 1 ≤ m → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      2 * m + 1 < M ∧
      FlowInDomain D.b D.Q M (T.lam M) g ∧ FlowInDomain D.b D.Q (M - 1) (T.lam (M - 1)) g ∧
      T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      ∀ i, m ≤ i → i ≤ 2 * m →
      (∀ ys : Fin 4 → TorusSite (D.levSide M i),
        Integrable (fun φ => derivEntry 4 (fun ψ => flowEnergy D.b D.Q M (T.lam M) g i ψ - primeEnergy T M i ψ) φ ys)
          (refLaw D.b i (D.levSide M i) (T.nu M m) (schedAt D.b M D.θ i))) ∧
      norm4 ϱ' (fun ys =>
          refAvgDeriv D.b i (D.levSide M i) (T.nu M m) (schedAt D.b M D.θ i) 4
              (fun ψ => flowEnergy D.b D.Q M (T.lam M) g i ψ - primeEnergy T M i ψ) ys -
            6 * twoToriQ T M i * quarticProfile D.b i (D.levSide M i) (T.nu M m) (schedAt D.b M D.θ i) ys) ≤
        C * (T.coup M m ^ 3 + D.ell m ^ (-c) + (1 / 2 : ℝ) ^ m)

/-- **Lemma 11.7** (`l.cum`, paper `phi44.tex` lines 3678–3683, proof 3613–3685, *Cumulants at two consecutive levels*).

Paper: *Let `g` be sufficiently small, `m ≥ 1` and `M ≥ M₀(g, m)`. Then
`|cum₄(φ_m^{(M)}(0)) - cum₄(φ_{m-1}^{(M-1)}(0)) + 6𝗊_mI_m| ≤ C(g_m³ + ℓ_m^{-c} + 2^{-m})`*, with
`cum₄(U) = E[U⁴] - 3E[U²]²` (line 3582) and `I_m = ∑_x (J_{0,m}C_m)(x,0)⁴` at the stiffness `ν_m^{(M)}` and the mass `t_m`
(e.Am, line 3590).

Form. `φ_m^{(M)}(0)` is the value at the site `0` under `T.law M m`; `φ_{m-1}^{(M-1)}(0)` under `T.law (M-1) (m-1)`;
`cum₄` is `cum4` of these laws. The integrability of the fourth powers is part of the conclusion (no junk value; the second
moments follow). `I_m = latticeBlockIntegral b m N ν_m t_m` with `ν_m = T.nu M m`. `FlowInDomain` at depths
`M`, `M - 1` and `ν_m ∈ [1/2, 2]` are concluded, and `2m + 1 < M` (as in Lemma 11.5, line 3627), so that the level `m`
at depth `M` and the level `m - 1` at depth `M - 1 ≥ 1` exist. -/
def ConsecutiveCumulants.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ T : TunedFlow D g, ∀ m : ℕ, 1 ≤ m → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      2 * m + 1 < M ∧
      FlowInDomain D.b D.Q M (T.lam M) g ∧ FlowInDomain D.b D.Q (M - 1) (T.lam (M - 1)) g ∧
      T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      Integrable (fun φ : TorusField (D.levSide M m) => φ 0 ^ 4) (T.law M m) ∧
      Integrable (fun φ : TorusField (D.levSide (M - 1) (m - 1)) => φ 0 ^ 4) (T.law (M - 1) (m - 1)) ∧
      |cum4 (T.law M m) (fun φ => φ 0) - cum4 (T.law (M - 1) (m - 1)) (fun φ => φ 0) +
          6 * twoToriQ T M m * latticeBlockIntegral D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)| ≤
        C * (T.coup M m ^ 3 + D.ell m ^ (-c) + (1 / 2 : ℝ) ^ m)

end Phi44
