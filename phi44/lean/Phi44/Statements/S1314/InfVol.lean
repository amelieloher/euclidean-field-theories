module

public import Phi44.Defs.S1314.Setup
public import Phi44.Defs.S1011.Spectral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 13.7 (`l.infvol`, infinite volume) and Lemma 13.8 (`l.analytic`, analyticity)

`ℤ⁴` objects of a solution `φ` of the critical dynamics (`IsCriticalLangevin`): `𝒜_R(p) = dynSymbol φ P R p`
(Part I), `𝒜_∞ = symbolAtInfinity` (`inf_R 𝒜_R`), `α_R(p) = alphaSymbol`, `‖W_R(p)‖² = responseSqNormZ4`
(`Phi44.Defs.S1314.Symbol`). Torus objects at the momentum index `k` of the tuned torus of depth `M` (`T : TunedFlow D g`):
`𝒜^M_R = torusDynSymbol` of a stationary torus solution, and, for a response family `(A, Z, G)` of the wave `X = wave k`,
`α^M_R = responseCoeff` and `‖W^M_R‖² = sqNorm (nonlinearResponse …)`. The momentum of the torus in the Brillouin
zone is `torusMomentumBZ k ∈ (−π, π]⁴`; `|p| = euclidNorm p`, `ω = latticeSymbol` (Part I; the same function as
`omegaSymbol` of Section 7), `g_m = T.critG m` on `ℤ⁴`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Lemma 13.7, limits** (`l.infvol`, paper lines 4675–4682, proof 4608–4634).

Paper: "Let `R > 0` and `p ∈ [−π, π]⁴`, and let `p_M → p` be momenta of the tuned tori. As `M → ∞`, at the momenta `p_M` of the
tori, `𝒜_R → 𝒜_R(p)`, `α_R → α_R(p)` and `‖W_R‖² → ‖W_R(p)‖² := (R³/2) ∂α_R(p)/∂R`. The limits are continuous in `p`,
`𝒜_∞ = 1/Ĝ` almost everywhere, and `𝒜_∞(0) = 0`."

Lean form and differences.
* The definitions of line 4550 that this lemma makes meaningful are ADDED as conclusions: `𝒜_R(p)` is real, `≥ R^{-2}`, and
  decreases in `R` (line 4549: "`𝒜_R(p)` is the limit of torus values and increases with `R^{-2}`"), so that `𝒜_∞ = inf_R 𝒜_R`
  is the limit; `α_R(p)` is differentiable in `R` (the derivative in the definition of `‖W_R(p)‖²` exists, Step 2).
* "The limits are continuous in `p`": `𝒜_R`, `α_R`, `‖W_R‖²` for each `R > 0`, and `𝒜_∞` (the limit of `‖X‖^{-2}`, Step 2).
* `𝒜_∞ = 1/Ĝ` a.e. on `[−π, π]⁴`, for every version `Ĝ` of the spectral density (`IsCriticalSpectralDensity`),
  with `Ĝ > 0` a.e. there (so that `1/Ĝ` is not the junk inverse of `0`; the proof gives `Ĝ𝒜_∞ = 1`).
* ADDED: on `ℤ⁴`, `1/𝒜_R(p)` (`dynSymbolInv`) is real and positive and the integrand of
  (e.AR) is integrable on `(0,∞)`, so `dynSymbol` is the paper's `𝒜_R(p)` (fields of `Phi44.SymbolWellDefined`; the
  integrability is also in `KernelZ4.Stmt`, the limit defining `ν(R)` in `Analyticity.Stmt`).
* ADDED (proof, Step 2, line 4698; used in the proof of Theorem D, line 4958): `‖X‖^{-2} → 𝒜_∞(p)` at the momenta `p_M`.
* The torus solutions start from the Gibbs measure of the tuned torus and are taken for `M ≥ 1` (the tuned mass is defined
  there); responses are any families with `IsResponseFamily`. -/
def InfiniteVolume.partLimits.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    -- the torus quantities converge
    (∀ p ∈ brillouinZone, ∀ ks : ∀ M, TorusSite (D.side M),
      Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p) → ∀ R : ℝ, 0 < R →
      (∀ (Ωs : ℕ → Type) [∀ M, MeasurableSpace (Ωs M)] (Ps : ∀ M, Measure (Ωs M)) [∀ M, IsProbabilityMeasure (Ps M)]
        (ξs : ∀ M, (ℝ × TorusSite (D.side M) → ℝ) → Ωs M → ℝ) (φs : ∀ M, ℝ → Ωs M → TorusField (D.side M)),
        (∀ M, 1 ≤ M → IsTorusLangevinSolution (D.side M) (T.lam M) g (T.gibbs M) (ξs M) (φs M) (Ps M)) →
        Tendsto (fun M => torusDynSymbol (φs M) (Ps M) R (ks M)) atTop (𝓝 (dynSymbol φ P R p))) ∧
      Tendsto (fun M => ((sqNorm (T.gibbs M) (wave (ks M))).toReal)⁻¹) atTop (𝓝 (symbolAtInfinity φ P p)) ∧
      ∀ (A : ℕ → ℝ → ℝ) (Z : ∀ M, ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → IsResponseFamily (T.gibbs M) (wave (ks M)) (waveCoeff (ks M)) (A M) (Z M) (G M)) →
        Tendsto (fun M => responseCoeff (T.gibbs M) (wave (ks M)) (Z M R)) atTop (𝓝 (alphaSymbol φ P R p)) ∧
        Tendsto (fun M => (sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave (ks M)) (Z M R))).toReal) atTop
          (𝓝 (responseSqNormZ4 φ P R p))) ∧
    -- the symbol on `ℤ⁴`: real, bounded below, monotone, its limit `𝒜_∞`, and the derivative of `α_R`
    (∀ (p : Fin 4 → ℝ) (R : ℝ), 0 < R →
      IntegrableOn (dynLaplaceIntegrand φ P R p) (Set.Ioi 0) ∧
      (dynSymbolInv φ P R p).im = 0 ∧ 0 < (dynSymbolInv φ P R p).re ∧
      (dynSymbol φ P R p).im = 0 ∧ (R ^ 2)⁻¹ ≤ (dynSymbol φ P R p).re ∧
      (∀ R' : ℝ, R ≤ R' → (dynSymbol φ P R' p).re ≤ (dynSymbol φ P R p).re) ∧
      DifferentiableAt ℝ (fun r => alphaSymbol φ P r p) R) ∧
    (∀ p : Fin 4 → ℝ, Tendsto (fun R => (dynSymbol φ P R p).re) atTop (𝓝 (symbolAtInfinity φ P p))) ∧
    -- continuity in `p`
    (∀ R : ℝ, 0 < R → Continuous (fun p => dynSymbol φ P R p) ∧ Continuous (fun p => alphaSymbol φ P R p) ∧
      Continuous (fun p => responseSqNormZ4 φ P R p)) ∧
    Continuous (symbolAtInfinity φ P) ∧
    -- `𝒜_∞ = 1/Ĝ` and `𝒜_∞(0) = 0`
    (∀ Ghat : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g Ghat →
      ∀ᵐ p ∂(volume.restrict brillouinZone), 0 < Ghat p ∧ symbolAtInfinity φ P p = (Ghat p)⁻¹) ∧
    symbolAtInfinity φ P 0 = 0

/-- **Lemma 13.7, bounds at `λ_c`** (`l.infvol`, paper lines 4681–4682 and 4709): "The bounds on `‖W_R‖` and `α_R` in
Lemma 12.4, Theorems 12.10 and 13.5 and Corollary 13.6 hold at `λ_c`."

Lean form: the bounds written out for `‖W_R(p)‖² = responseSqNormZ4` and `α_R(p) = alphaSymbol`, with the couplings `g_m` of the
critical flow: (e.entry) `‖W_R‖ ≤ CgR²`, `‖W_R‖ ≤ (R/R')²‖W_{R'}‖`; (e.increment), right inequality,
`0 ≤ α_R − α_{R'} ≤ ((R/R')² − 1)‖W_{R'}‖²/R'²` (the left one, `‖∂Z_R − ∂Z_{R'}‖² ≤ α_R − α_{R'}`, involves `Z_R`, which has no
`ℤ⁴` counterpart in the paper; its consequence `α_R ≥ α_{R'}` is kept); (e.gradZ) `1 ≤ α_R ≤ 1 + Cg²R²`, same remark; (e.cbound)
`‖W_R‖ ≤ Cg_mR`, `α_R ≤ 1 + Cg` for `ω(p) ≤ ℓ_m^{-2}`, `ℓ_m ≤ R ≤ ℓ_{m+1}`; Theorem 13.5 at `p ≠ 0`, `i = i(p)`, `m ≥ i`;
(e.Wall) for every `p`. One constant `C` (the maximum), after the setup and before `g`. Norms compared squared. -/
def InfiniteVolume.partBounds.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ p ∈ brillouinZone,
      -- e.entry, e.increment, e.gradZ
      (∀ R R' : ℝ, 0 < R' → R' ≤ R →
        responseSqNormZ4 φ P R p ≤ (C * g * R ^ 2) ^ 2 ∧
        responseSqNormZ4 φ P R p ≤ (R / R') ^ 4 * responseSqNormZ4 φ P R' p ∧
        alphaSymbol φ P R' p ≤ alphaSymbol φ P R p ∧
        alphaSymbol φ P R p - alphaSymbol φ P R' p ≤ ((R / R') ^ 2 - 1) * responseSqNormZ4 φ P R' p / R' ^ 2 ∧
        1 ≤ alphaSymbol φ P R p ∧ alphaSymbol φ P R p - 1 ≤ C * g ^ 2 * R ^ 2) ∧
      -- e.cbound and e.Wall
      (∀ m : ℕ, ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
        responseSqNormZ4 φ P R p ≤ (C * T.critG m * R) ^ 2 ∧
        (latticeSymbol p ≤ (D.ell m ^ 2)⁻¹ → alphaSymbol φ P R p ≤ 1 + C * g)) ∧
      -- Theorem 13.5
      (p ≠ 0 → ∀ m : ℕ, momentumLevel D.b (euclidNorm p) ≤ m →
        responseSqNormZ4 φ P (D.ell m) p ≤
          (C * T.critG (momentumLevel D.b (euclidNorm p)) *
            (D.b : ℝ) ^ (-(D.kap * ((m : ℝ) - momentumLevel D.b (euclidNorm p)) / 2)) * D.ell m) ^ 2)

/-- **Lemma 13.7** (`l.infvol`, paper lines 4675–4682): the conjunction of its two parts. -/
def InfiniteVolume.Stmt : Prop := InfiniteVolume.partLimits.Stmt ∧ InfiniteVolume.partBounds.Stmt

/-- The tube `|Im z| < r` in `ℂ⁴`. -/
def imTube (r : ℝ) : Set (Fin 4 → ℂ) := {z | euclidNorm (fun k => (z k).im) < r}

/-- **Lemma 13.8** (`l.analytic`, paper lines 4712–4715, proof 4641–4649, "Analyticity").

Paper: "There is `c ∈ (0, 1)` such that, for every `R > 0`, the function `1/(R²𝒜_R)` of the critical field extends analytically
to `|Im p| < c/max(R, 1)`, where it is at most `2` in absolute value. The function `𝒜_R` is real analytic and has the
symmetries of the lattice."

Lean form. "Extends analytically" is `∃ f` analytic on the open tube, equal to `1/(R²𝒜_R(p))` at real `p`, bounded by `2`.
`c` is chosen before `g` (it is absolute in the proof: `2∑_k(cosh q'_k − 1) ≤ 1/(2R²)` for `|q'| ≤ c/max(R, 1)`), which is
stronger than "throughout `g` small". "Real analytic": `p ↦ Re 𝒜_R(p)` is analytic on `ℝ⁴` (`𝒜_R` is real by Lemma 13.7). The
symmetries of the lattice: permutations and sign changes of the coordinates (the `2π`-periodicity holds by definition).
ADDED: `SymbolWellDefined φ P R` of Part I for every `R > 0`: the conditions under which
`dynSymbol`, `dynMobilityAt` and `dynStiffnessAt` are the paper's objects at `R`, in particular the existence of the limit that
defines `ν(R)` (e.nuR, line 223), which follows from the analyticity and the symmetries (line 221: "`𝒜_R` is analytic with the
symmetries of the lattice (Lemma 13.8)"). The earlier fields are stated in Lemmas 13.3 and 13.7, so no statement before this one
reads the limit (no cycle). -/
def Analyticity.Stmt : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ R : ℝ, 0 < R →
      SymbolWellDefined φ P R ∧
      (∃ f : (Fin 4 → ℂ) → ℂ, AnalyticOnNhd ℂ f (imTube (c / max R 1)) ∧
        (∀ z ∈ imTube (c / max R 1), ‖f z‖ ≤ 2) ∧
        ∀ p : Fin 4 → ℝ, f (fun k => (p k : ℂ)) = ((R : ℂ) ^ 2 * dynSymbol φ P R p)⁻¹) ∧
      AnalyticOnNhd ℝ (fun p => (dynSymbol φ P R p).re) Set.univ ∧
      ∀ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ), (∀ k, s k = 1 ∨ s k = -1) → ∀ p : Fin 4 → ℝ,
        dynSymbol φ P R (fun k => s k * p (σ k)) = dynSymbol φ P R p

end Phi44
