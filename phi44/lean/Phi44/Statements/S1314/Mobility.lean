module

public import Phi44.Defs.S1314.Setup
public import Phi44.Defs.S12.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 13.9 (`l.momenta`), Lemma 13.10 (`l.cubic`), Theorem 13.11 (`t.mobility`)

Notation as in `InfVol.lean`; on the tuned torus as in `Source.lean`. `I₀ = 18 log(4/3)/(4π)⁴` (e.I0, line 4762) is
`cubicIntegral`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- `I₀ = 18 log(4/3)/(4π)⁴` (e.I0, paper line 4760): the cubic integral of the Gaussian field and the Wick cube. -/
noncomputable def cubicIntegral : ℝ := 18 * Real.log (4 / 3) / (4 * Real.pi) ^ 4

/-- **Lemma 13.9** (`l.momenta`, paper lines 4732–4738, proof 4664–4680, "Small momenta").

Paper: "At `λ_c`, for every `m ≥ 0`, `ℓ_m ≤ R ≤ ℓ_{m+1}` and `ω(p) ≤ R^{-2}`, `|α_R(p) − α_R(0)| ≤ Cg_m²(1 + |log g_m|)`."

Lean form. Order: the setup, `∃ C`, `g` small; `g_m` the couplings of the critical flow (`T.critG`). `p` is any
real momentum (`α_R` is `2π`-periodic in `p`). -/
def SmallMomenta.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ m : ℕ, ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)), ∀ p : Fin 4 → ℝ, latticeSymbol p ≤ (R ^ 2)⁻¹ →
      |alphaSymbol φ P R p - alphaSymbol φ P R 0| ≤ C * T.critG m ^ 2 * (1 + |Real.log (T.critG m)|)

/-- **Lemma 13.10** (`l.cubic`, paper lines 4765–4771, proof 4697–4805, "The cubic integral"; second version of
the paper).

Paper: "For every `ε > 0` there is `s₀ > 0`, and for every `s₁ ∈ (0, s₀]` there is `δ = δ(ε, s₁) > 0`, with the following
property. On every tuned torus and at every level `j` with `g_j ≤ δ` and `M ≥ M₀(ε, s₁, g, j)`, the functions
`f_s = (−ℒ_j^⊥ + s)^{-1}𝓕_j` at `p = 0` satisfy `|s/g_j² ‖f_s‖² − I₀| ≤ ε` for all `s ∈ [s₁, s₀]`."

Lean form. The global smallness of `g` ("Throughout, `g` is sufficiently small", line 4445) is a threshold `g₀` chosen after the
setup and before `ε`, so that `s₀` and `δ` do not depend on `g` (as in the paper). `g_j = T.coup M j` is the coupling of the
torus. `𝓕_j` is `source` at the momentum index `0`; `(−ℒ_j^⊥ + s)^{-1}𝓕_j` is any `f` with `IsFormResolvent` on the
sector of `Y_j` orthogonal to `Y_j` (as in `ResponseStep.Stmt`; it is unique). `‖f_s‖²` is the squared norm in `L²` of the law of
`φ_j`. The hypotheses `1 ≤ M` and `j ≤ M` are automatic for `M₀ ≥ max(j, 1)`.
ADDED (for non-vacuity): `g_j > 0` (the division by `g_j²`), the source lies in the sector of `Y_j`
orthogonal to `Y_j` (`sectorPerp`, which contains `𝓕_j ∈ L²`, by (S4)–(S5) and line 4789), and the resolvent `f_s` exists, so
that the bound is not read on an empty class (used at lines 4909 and 5354, where the solution itself is used). The last two
are also `SourceResolvent.Stmt` of Section 12, from which the proof takes them. -/
def CubicIntegral.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ g₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ s₀ > (0 : ℝ), ∀ s₁ ∈ Set.Ioc 0 s₀, ∃ δ > (0 : ℝ),
    ∀ g ∈ Set.Ioo 0 g₀, ∀ T : TunedFlow D g, ∀ j : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, 1 ≤ M → ∀ hj : j ≤ M,
      T.coup M j ≤ δ → ∀ s ∈ Set.Icc s₁ s₀,
      let μj := T.law M j
      let S := sectorPerp μj (foldMomentum (0 : TorusSite (D.side M)))
      let z := (depthChain D.b D.Q M (T.lam M) g).source 0 j hj
      0 < T.coup M j ∧ z ∈ S ∧
      (∃ (f : TorusField (D.levSide M j) → ℂ) (Gf : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
        IsFormResolvent μj S s z f Gf) ∧
      ∀ (f : TorusField (D.levSide M j) → ℂ) (Gf : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
        IsFormResolvent μj S s z f Gf → |s / T.coup M j ^ 2 * (sqNorm μj f).toReal - cubicIntegral| ≤ ε

/-- **Theorem 13.11, first part** (`t.mobility`, paper lines 4885–4896, proof 4820–4847, "Mobility").

Paper: "At `λ_c` the limit `η_∞^{-1} := lim_{R→∞} α_R(0)` exists. For every `m ≥ 0`, `ℓ_m ≤ R ≤ ℓ_{m+1}` and `ω(p) ≤ R^{-2}`,
`|η_∞^{-1} − α_R(p)| ≤ Cg_m`."

Lean form. `η_∞^{-1}` is `dynInverseMobility = sup_R α_R(0)`; the statement asserts that `α_R(0)` increases (proof, line 4901)
and converges to it, which is the paper's definition by the limit. Order: the setup, `∃ C`, `g` small. The identification of
`η_∞` with `criticalMobility g` of Part I is `MobilityEqLimit.Stmt`. -/
def Mobility.partBound.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    MonotoneOn (fun R => alphaSymbol φ P R 0) (Set.Ioi 0) ∧
    Tendsto (fun R => alphaSymbol φ P R 0) atTop (𝓝 (dynInverseMobility φ P)) ∧
    ∀ m : ℕ, ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)), ∀ p : Fin 4 → ℝ, latticeSymbol p ≤ (R ^ 2)⁻¹ →
      |dynInverseMobility φ P - alphaSymbol φ P R p| ≤ C * T.critG m

/-- **Theorem 13.11, second part** (`t.mobility`, paper lines 4892–4895, e.alphazero): "As `g ↓ 0`, uniformly in `m ≥ 0` and
`ℓ_m ≤ R ≤ ℓ_{m+1}`, `η_∞^{-1} − α_R(0) = (log(4/3)/(8π²) + o(1)) g_m`."

Lean form: after the setup, for every `ε > 0` and `g` small depending on `ε`,
`|η_∞^{-1} − α_R(0) − log(4/3)/(8π²) g_m| ≤ ε g_m` for all `m` and `R` in the band. -/
def Mobility.partExpansion.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ ε > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ m : ℕ, ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
      |dynInverseMobility φ P - alphaSymbol φ P R 0 - Real.log (4 / 3) / (8 * Real.pi ^ 2) * T.critG m| ≤
        ε * T.critG m

/-- **Theorem 13.11** (`t.mobility`, paper lines 4885–4896): the conjunction of its two parts. -/
def Mobility.Stmt : Prop := Mobility.partBound.Stmt ∧ Mobility.partExpansion.Stmt

end Phi44
