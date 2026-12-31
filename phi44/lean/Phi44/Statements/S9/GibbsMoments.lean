module

public import Phi44.Defs.S9.FiniteVolume
public import Mathlib.Topology.Compactness.Compact

/-!
# Lemma 9.1 (`l.moment`, paper line 2719): moments
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Lemma 9.1** (`l.moment`, paper `phi44.tex` lines 2719–2726, proof 2656–2672, *Moments*).

Paper: "Let `Ω ⊆ ℝ²` be compact. Consider the Gibbs measure in a finite set `U` with exterior spins bounded by `ρ`, or on a
torus, with `(λ_x, h_x) ∈ Ω` and `s_xy ∈ [0,1]`. Then for every finite set `V ⊆ U`, with `C = C(g, Ω)`,
`E[exp(∑_{y∈V} φ²(y))] ≤ exp(C|V| + ρ² ∑_{y∈V} 2^{-d(y)})`, where on a torus `U` is the torus and the term with `ρ` is absent.
If `U_k ↑ ℤ⁴` with `ρ_k² 2^{-d_k(0)} → 0`, or if the tori grow, and if `s_xy = 1` and `(λ_x, h_x) = (λ_k, h_k) → (λ, h)`, then a
subsequence converges locally with all moments to a tempered Gibbs measure at `(λ, h)`." Line 2627: `g > 0` is arbitrary.

Differences of form, with reasons.
* `C` is chosen after `g` and `Ω` and before everything else: it does not depend on `U`, `V`,
  `ρ`, the exterior spins, the torus or the individual data in `Ω`.
* The site data are given at every site (`SiteData.IsIn`); only those of `U` and of the bonds touching `U` enter. The mean of
  `exp(∑φ²)` is an `∫⁻`, so the bound includes integrability.
* "exterior spins bounded by `ρ`": at the exterior neighbours of `U` (`ExteriorBoundedBy`), the only exterior spins that enter.
* The energy is that of `Phi44.dataLocalEnergy`, which differs from the paper's (line 2701) by a function of the exterior spins
  only (module docstring of `Phi44.Defs.S9.FiniteVolume`); the Gibbs measures are the same.
* `U_k ↑ ℤ⁴` is weakened to: every site lies in `U_k` for all large `k` (monotonicity is not used by the proof, line 2740), so
  the statement is stronger. At uniform data the Gibbs measure in `U_k` is `specification g λ_k h_k U_k η_k` of Part I
  (`dataSpecification_uniform`).
* "the tori grow": sides `N_k + 1 → ∞` (every sequence of positive sides has this form); the torus measures are read on `ℤ⁴`
  through `periodize` (line 2705).
* "a subsequence": `∃ φs` strictly increasing.
* The Gibbs measures `dataSpecification`, `dataTorusGibbs` are normalised literal formulas; the bounds assert that
  they are probability measures (finite positive normaliser), so that the bound on the `∫⁻` is not that of the zero measure.
  The limits are tested by `ConvergesLocallyWithMoments`, which contains the integrability of the tested functions. -/
def GibbsMoments.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ Ω : Set (ℝ × ℝ), IsCompact Ω → ∃ C : ℝ,
    -- the bound in a finite set
    (∀ D : SiteData Site, D.IsIn Ω → ∀ U V : Finset Site, V ⊆ U → ∀ (ρ : ℝ) (η : Field), ExteriorBoundedBy U η ρ →
      IsProbabilityMeasure (dataSpecification g D U η) ∧
      ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ y ∈ V, φ y ^ 2)) ∂dataSpecification g D U η ≤
        ENNReal.ofReal (Real.exp (C * V.card + ρ ^ 2 * ∑ y ∈ V, (2⁻¹ : ℝ) ^ distToExterior U y))) ∧
    -- the bound on a torus
    (∀ (N : ℕ) [NeZero N] (D : SiteData (TorusSite N)), D.IsIn Ω → ∀ V : Finset (TorusSite N),
      IsProbabilityMeasure (dataTorusGibbs N g D) ∧
      ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ y ∈ V, φ y ^ 2)) ∂dataTorusGibbs N g D ≤
        ENNReal.ofReal (Real.exp (C * V.card))) ∧
    -- limits in growing finite sets
    (∀ (lam h : ℝ) (lamk hk ρk : ℕ → ℝ) (Uk : ℕ → Finset Site) (ηk : ℕ → Field),
      (∀ x, ∀ᶠ k in atTop, x ∈ Uk k) → (∀ k, ExteriorBoundedBy (Uk k) (ηk k) (ρk k)) →
      Tendsto (fun k => ρk k ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (Uk k) 0) atTop (𝓝 0) →
      Tendsto lamk atTop (𝓝 lam) → Tendsto hk atTop (𝓝 h) →
      ∃ (φs : ℕ → ℕ) (γ : Measure Field), StrictMono φs ∧ IsTemperedGibbs g lam h γ ∧
        ConvergesLocallyWithMoments
          (fun k => specification g (lamk (φs k)) (hk (φs k)) (Uk (φs k)) (ηk (φs k))) γ) ∧
    -- limits on growing tori
    ∀ (lam h : ℝ) (lamk hk : ℕ → ℝ) (Nk : ℕ → ℕ), Tendsto Nk atTop atTop →
      Tendsto lamk atTop (𝓝 lam) → Tendsto hk atTop (𝓝 h) →
      ∃ (φs : ℕ → ℕ) (γ : Measure Field), StrictMono φs ∧ IsTemperedGibbs g lam h γ ∧
        ConvergesLocallyWithMoments
          (fun k => torusLaw (Nk (φs k) + 1) (torusGibbsField (Nk (φs k) + 1) (lamk (φs k)) g (hk (φs k)))) γ

end Phi44
