module

public import Phi44.Defs.S1314.Setup
public import Phi44.Defs.S12.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 14.1 (`t.ratio2`) and Lemma 14.4 (`l.twograd`)
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Theorem 14.1** (`t.ratio2`, paper lines 5066–5078, proofs 5021–5042 and 5248–5279, "Stiffness and mobility at a finite
length").

Paper: "For every sufficiently small `g`, as `m → ∞` and uniformly for `ℓ_m ≤ R ≤ ℓ_{m+1}`,
(e.ratio2nu) `1 − ν(R)/ν_∞ = g_m/(48π²) + o(g_m)` and (e.ratio2eta) `1 − η_∞/η(R) = (log(4/3)/(8π²)) g_m + o(g_m)`."

Lean form and differences.
* `ν(R) = dynStiffnessAt φ P R`, `η(R) = dynMobilityAt φ P R` (complex as (e.AR) is written, so that Proposition 1.3
  reads them directly), for every solution of the critical dynamics; `g_m = T.critG m`, the couplings of the critical flow.
* `ν_∞ = stiffness g` and `η_∞ = criticalMobility g`, the objects of Part I, so that the proof of Proposition 1.3 (line 5361)
  uses this statement as it stands. The proof here reads them through Section 10 (`ν_∞` of Proposition 9.5 is the stiffness of
  Theorem A, proof of Theorem A) and `MobilityEqLimit.Stmt` (`η_∞^{-1} = lim α_R(0)`).
* "as `m → ∞`, uniformly in `R`, `= c g_m + o(g_m)`": for every `ε > 0` there is `m₀` such that for `m ≥ m₀` and `R` in the
  band the difference is at most `ε g_m`. Order: the setup, `g` small, then `ε`, `m₀(g, ε)`.
* ADDED: `CriticalObjectsWellDefined g` and `η_∞ > 0` (so `stiffness g`, `criticalMobility g`
  are the paper's numbers and nonzero), and `SymbolWellDefined φ P R` for every `R > 0` (so `ν(R)`, `η(R)` are the paper's
  and `η(R) ≠ 0`), as in Proposition 1.3 (`Phi44.FiniteLengthStiffnessMobility.Stmt`), which reads this statement. The proof
  takes them from `Analyticity.Stmt`, `MobilityEqLimit.Stmt` and `FlowStiffnessEq.Stmt`; the bridge from `T.critNu`,
  `T.critG` to `stiffness g` and to Proposition 9.5 is `FlowStiffnessEq.Stmt` (Section 10) and `CriticalFlow.Stmt`
  (Section 9), both stated over `TunedFlow`. -/
def FiniteLengthRatio.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
    CriticalObjectsWellDefined g ∧ 0 < criticalMobility g ∧ ∀ T : TunedFlow D g,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    (∀ R : ℝ, 0 < R → SymbolWellDefined φ P R) ∧
    ∀ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
      ‖1 - dynStiffnessAt φ P R / (stiffness g : ℂ) - ((T.critG m / (48 * Real.pi ^ 2) : ℝ) : ℂ)‖ ≤ ε * T.critG m ∧
      ‖1 - (criticalMobility g : ℂ) / dynMobilityAt φ P R -
          ((Real.log (4 / 3) / (8 * Real.pi ^ 2) * T.critG m : ℝ) : ℂ)‖ ≤ ε * T.critG m

/-- **Lemma 14.4** (`l.twograd`, paper lines 5238–5245, proof 5167–5244, "Two gradients at fixed coupling"; second version,
of the paper).

Paper (setting, lines 5228–5236): "We fix an integer `k ≥ 1`. For `m ≥ 2k` and `ℓ_m ≤ R ≤ ℓ_{m+1}` let `j = m − k`,
`σ = ℓ_j²R^{-2}` and `R' = ℓ_{m−2k}`. … `F := g_m^{-1}(W_R/α_R − W_{R'}/α_{R'})`, and `∂F = g_m^{-1}(∂Z_R/α_R − ∂Z_{R'}/α_{R'})`. …
For fixed `k`, a quantity is negligible if, uniformly in `ℓ_m ≤ R ≤ ℓ_{m+1}` and in the function `z` below, it tends to zero as
`M → ∞` and then `m → ∞`." Lemma: "Let `g` be sufficiently small, independently of the integer `k ≥ 1`. Let `z` be a real
function of `φ_j`, invariant under shifts and orthogonal to `Y_j`, with `‖z‖ ≤ 1`, and let `f = (−ℒ_j^⊥ + η_∞^{-1}σ)^{-1}z` and
`v = ∂_jf`. Then, up to a negligible quantity, `√σ |⟨v, 𝒟_{j,ᾱ}F⟩| ≤ C√(1+k) b^{−k/2}` with `ᾱ = η_∞^{-1}`, and `C` does not
depend on `k`."

Lean form.
* Order: the setup, `∃ C` (independent of `k`), `g` small (independently of `k`), then `k ≥ 1`, then the
  negligible quantity: `∀ ε > 0, ∃ m₀(g, k, ε), ∀ m ≥ m₀, ∃ M₀(g, k, m, ε), ∀ M ≥ M₀`, uniformly in `R` and `z`: the bound holds
  up to `ε`. The hypotheses `m ≥ 2k` and `j ≤ M` are automatic for `m₀ ≥ 2k`, `M₀ ≥ m`.
* On the tuned torus at `p = 0`: `X = wave 0`, the responses `Z_R` any family with `IsResponseFamily` (unique), `W_R`, `α_R` as
  in Section 12; `g_m = T.coup M m` ("on a tuned torus they are the coordinates of the torus", line 5064).
* `η_∞^{-1}` is that of the critical field, `dynInverseMobility φ P` for a solution of the critical dynamics.
* `z` real, in the sector of `Y_j = wave 0` (invariant under shifts) and orthogonal to it (`sectorPerp`, which contains
  `z ∈ L²`; so does `IsFormResolvent`), `‖z‖² ≤ 1`; `f` and `v = Gf` by `IsFormResolvent` with the rate
  `η_∞^{-1}σ`; `𝒟_{j,ᾱ}F` is `gradDifference`, applied to `F` with its gradient `∂F`; `⟨v, 𝒟F⟩` is the inner
  product of `L²` of the law of `φ_j`.
* ADDED: the denominators of `F` are the paper's: `g_m > 0` (Theorem 8.15) and
  `α_R, α_{R'} ≥ 1` ((e.gradZ) of Lemma 12.4, lines 5230–5232). -/
def TwoGradients.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ k : ℕ, 1 ≤ k → ∀ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * k ≤ m → ∃ M₀ : ℕ, ∀ M ≥ M₀, 1 ≤ M → ∀ hj : m - k ≤ M,
    ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
      IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
    ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
      let μ := T.gibbs M
      let μj := T.law M (m - k)
      let σ := D.ell (m - k) ^ 2 / R ^ 2
      let R' := D.ell (m - 2 * k)
      let αR := responseCoeff μ (wave 0) (Z R)
      let αR' := responseCoeff μ (wave 0) (Z R')
      let F : TorusField (D.side M) → ℂ := fun ψ => ((T.coup M m)⁻¹ : ℂ) *
        (nonlinearResponse μ (wave 0) (Z R) ψ / αR - nonlinearResponse μ (wave 0) (Z R') ψ / αR')
      let GF : TorusField (D.side M) → TorusSite (D.side M) → ℂ := fun ψ x => ((T.coup M m)⁻¹ : ℂ) *
        (G R ψ x / αR - G R' ψ x / αR')
      0 < T.coup M m ∧ 1 ≤ αR ∧ 1 ≤ αR' ∧
      ∀ (z f : TorusField (D.levSide M (m - k)) → ℂ)
        (Gf : TorusField (D.levSide M (m - k)) → TorusSite (D.levSide M (m - k)) → ℂ),
        (∀ ψ, (z ψ).im = 0) → z ∈ sectorPerp μj 0 → sqNorm μj z ≤ 1 →
        IsFormResolvent μj (sectorPerp μj 0) (dynInverseMobility φ P * σ) z f Gf →
        Real.sqrt σ * ‖l2InnerField μj Gf
            ((depthChain D.b D.Q M (T.lam M) g).gradDifference (m - k) hj (dynInverseMobility φ P) F GF)‖ ≤
          C * Real.sqrt (1 + k) * (D.b : ℝ) ^ (-(k : ℝ) / 2) + ε

end Phi44
