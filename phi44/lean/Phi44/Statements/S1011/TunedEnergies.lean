module

public import Phi44.Defs.S1011.Chains
public import Phi44.Defs.S1011.Domains
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 11.2 (`l.energies`, paper line 3529): the energies of the tuned torus, and Lemma 11.3 (`l.gauss`, line 3554) and
# Proposition 11.4 (`p.wick`, line 3568)
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- **Lemma 11.2, first part** (`l.energies`, e.Pdecay, paper `phi44.tex` lines 3531–3535, proof 3473–3474).

Paper: *Let `0 ≤ i ≤ M`. The quartic profile `P_i` of the Gaussian chain at stiffness `ν ∈ [1/2, 2]` satisfies
`|P_i(y₁,…,y₄)| + |∂_νP_i(y₁,…,y₄)| ≤ C exp(-(c_*/4) ∑_{j=2}^4 |y₁ - y_j|)`.*

Form. The split into two parts is the paper's (two displays with separate hypotheses: this one has no `g` and only the
reference; the second is about the tuned torus). The rate `c_*/4` (with `c_*` the rate of Proposition 7.1, an existential
of `GaussianReference.Stmt`) is written as an absolute rate `c > 0` chosen first; its uses only need it to exceed the rate
`ϱ'/2` of Section 7.2, which is chosen after it ("since `ϱ' ≤ c_*/2`", lines 3424, 3550). The mass is any `t ∈ (0, 1]` (the
Gaussian chain of the tuned torus has `t = t_i ≤ θ`); the proof (e.profile) holds for all of them. The torus is any even side
(the level `i` and its side `N`). `∂_ν` is `deriv`. `C` and `c` are absolute (before `b`). -/
def TunedEnergies.partProfile.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∀ (N : ℕ) [NeZero N], Even N → ∀ (i : ℕ), ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ ys : Fin 4 → TorusSite N,
        |quarticProfile b i N ν t ys| + |deriv (fun ν' => quarticProfile b i N ν' t ys) ν| ≤
          C * Real.exp (-c * (torusDist (ys 0) (ys 1) + torusDist (ys 0) (ys 2) + torusDist (ys 0) (ys 3)))

/-- **Lemma 11.2, second part** (`l.energies`, e.Hdiff, paper lines 3536–3540, proof 3476–3481).

Paper: *Let `g` be sufficiently small. At every field `φ` at level `i` of the tuned torus of depth `M` and for
`ν ∈ [3/4, 5/4]`, `|∂H_i(φ) - C_i⁻¹(ν, t_i)φ| + |H_i''(φ) - C_i⁻¹(ν, t_i)| ≤ C(g_i + |ν - ν_i|)⟦1⟧_{ϱ'/4}(·; φ)`.*

Form.
* The tuned tori are those of any `T : TunedFlow D g`: `H_i = flowEnergy b Q M λ_M g i` at `λ_M = T.lam M`;
  `ν_i = T.nu M i`, `g_i = T.coup M i`; `t_i = schedAt b M θ i`; `C_i⁻¹(ν, t_i) = (refCov b i N ν t_i)⁻¹` at the side
  `N = levelSide Q b M i` (invertible for `ν, t > 0`: background `ReferenceInvertible` of Section 7).
* "`|A| + |B| ≤ X⟦1⟧(·; φ)`" for a vector `A` and a matrix `B` is read as the two entrywise bounds (as in Lemma 11.1).
* The statement reads `flowEnergy`; it concludes `FlowInDomain` for the torus of depth `M` at `λ_M`.
* Order: `ϱ'` small (the rate of Section 7.2 that appears in
  the bound; before `κ` and `b` in the global order), the setup of the tuned tori (`TunedSetup.Eventually`: `κ`, `b` large
  and odd, `θ` small, the even ratio `Q`, `C̄`, `K'` large); then `C`, then `g` small; then `T`, the depth `M ≥ 1` (the tuned
  torus has `n = M ≥ 1`), `0 ≤ i ≤ M`, `ν`, `φ`. -/
def TunedEnergies.partHdiff.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (T : TunedFlow D g) (M i : ℕ), 1 ≤ M → i ≤ M →
      FlowInDomain D.b D.Q M (T.lam M) g ∧
      ∀ ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ φ : TorusField (D.levSide M i),
      (∀ x, |derivEntry 1 (flowEnergy D.b D.Q M (T.lam M) g i) φ ![x] -
          ((refCov D.b i (D.levSide M i) ν (schedAt D.b M D.θ i))⁻¹ *ᵥ φ) x| ≤
        C * (T.coup M i + |ν - T.nu M i|) * envGrowth (ϱ' / 4) 1 ![x] φ) ∧
      ∀ x y, |hessian (flowEnergy D.b D.Q M (T.lam M) g i) φ x y -
          (refCov D.b i (D.levSide M i) ν (schedAt D.b M D.θ i))⁻¹ x y| ≤
        C * (T.coup M i + |ν - T.nu M i|) * envGrowth (ϱ' / 4) 1 ![x, y] φ

/-- **Lemma 11.3** (`l.gauss`, paper `phi44.tex` lines 3554–3559, proof 3491–3496, *The Gaussian chain*).

Paper: *Let `g` be sufficiently small, let `0 ≤ j ≤ k ≤ M`, and let `F` be a `C¹` function of the field at level `k` of the
tuned torus of depth `M` with `‖F‖_⋆ < ∞`. Then `|E[F(φ_k)] - E_{ν_j}[F(φ_k)]| ≤ C(g_j + 2^{k-M})‖F‖_⋆`.*

Form.
* The tuned tori are those of any `T : TunedFlow D g`. `E[F(φ_k)]` is the mean under `T.law M k` (the law of
  `φ_k` on the tuned torus of depth `M`); `E_{ν_j}[F(φ_k)]` the mean under `refLaw b k N ν_j t_k` with `ν_j = T.nu M j` (the
  law of `φ_k` in the Gaussian chain at stiffness `ν_j` with the masses `t_i`, line 3439).
* `‖F‖_⋆` as in Lemma 11.1: the bound for every admissible `𝖿` (`IsStarBound F 𝖿`) with `∑𝖿` in place of `‖F‖_⋆`. The
  integrability of `F` under both laws is part of the conclusion (no junk values).
* `T.law M k` is `gibbsLaw` of `flowEnergy`: the statement concludes `FlowInDomain`. `refLaw` at `ν_j` is the
  paper's Gaussian law when `C_k(ν_j, t_k)` is positive definite (background `ReferenceInvertible`, for `ν_j, t_k > 0`): the
  statement concludes `ν_j ∈ [1/2, 2]` (Theorem 8.15 gives `|ν_j - 1| ≤ 1/4` on the tuned tori).
* Order: the setup (`TunedSetup.Eventually`), then `C` (independent of `j, k, M`),
  then `g`; `M ≥ 1` (tuned torus). -/
def GaussianChainComparison.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (T : TunedFlow D g) (M j k : ℕ), 1 ≤ M → j ≤ k → k ≤ M →
      FlowInDomain D.b D.Q M (T.lam M) g ∧ T.nu M j ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      ∀ (F : TorusField (D.levSide M k) → ℝ) (f), IsStarBound F f →
        Integrable F (T.law M k) ∧
        Integrable F (refLaw D.b k (D.levSide M k) (T.nu M j) (schedAt D.b M D.θ k)) ∧
        |(∫ φ, F φ ∂T.law M k) -
            ∫ φ, F φ ∂refLaw D.b k (D.levSide M k) (T.nu M j) (schedAt D.b M D.θ k)| ≤
          C * (T.coup M j + (1 / 2 : ℝ) ^ (M - k)) * starSum f

/-- **Proposition 11.4** (`p.wick`, paper `phi44.tex` lines 3568–3573, proof 3505–3507, *Wick moments at level `j`*).

Paper: *Let `g` be sufficiently small, `j ≥ 0` and `M ≥ M₀(g, j)`. For `d ∈ {2, 4}` and all sites `x_1, …, x_d`,
`|E[(φ_j(x_1)⋯φ_j(x_d))^⋄]| ≤ C g_j`*, with the Wick product with respect to `C_j(ν_j, t_j)` (line 3435).

Form. The tuned tori are those of any `T : TunedFlow D g`. The mean is under `T.law M j`, the Wick product is
`wickProduct (refCov b j N ν_j t_j) d xs` with `ν_j = T.nu M j`, `g_j = T.coup M j`; its integrability is part of the
conclusion. `FlowInDomain` and `ν_j ∈ [1/2, 2]` are concluded (as in Lemma 11.3). Order (
`p.wick`: `small(F); ∃C; ∀ j ≥ 0, Depth(g, j)`): the setup, `C`, `g`, `T`, then `j`, then `M₀` (depending on `g` and `j`),
then `M ≥ M₀`, `d`, the sites. The conclusion records `1 ≤ M` and `j ≤ M` (one takes `M₀ ≥ max(1, j)`, as the
paper's `M₀(g, j)` may be, line 3576): the tuned torus has depth `≥ 1` and the level `j` exists, so that `FlowInDomain`
covers the energy and the law at level `j` that the statement reads. -/
def WickMoments.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (T : TunedFlow D g) (j : ℕ), ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      1 ≤ M ∧ j ≤ M ∧
      FlowInDomain D.b D.Q M (T.lam M) g ∧ T.nu M j ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      ∀ d : ℕ, (d = 2 ∨ d = 4) → ∀ xs : Fin d → TorusSite (D.levSide M j),
        Integrable (wickProduct (refCov D.b j (D.levSide M j) (T.nu M j) (schedAt D.b M D.θ j)) d xs) (T.law M j) ∧
        |∫ φ, wickProduct (refCov D.b j (D.levSide M j) (T.nu M j) (schedAt D.b M D.θ j)) d xs φ ∂T.law M j| ≤
          C * T.coup M j

end Phi44
