module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.P1.Critical
public import Phi44.Defs.S1011.Spectral

/-!
# Theorem 9.4 (`t.crit`, paper line 2858): the critical point, part A (the infinite-volume claims)
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Theorem 9.4, part A** (`t.crit`, paper `phi44.tex` lines 2858–2870, proof 2800–2834, *The critical point*): the claims
that do not mention the tori. Part B (`Phi44.TunedTori.Stmt`, file `TunedTori.lean`) contains (i) and the convergence of the
tuned tori in (iv).

Paper: "There is `λ_c = λ_c(g) = −3g G₀(0) + O(g²)` with the following properties. (i) `λ_M → λ_c` as `M → ∞`. (ii) The
tempered Gibbs measure is unique for `λ ≥ λ_c`, and the spontaneous magnetisation is positive for `λ < λ_c`. (iii)
`χ(λ) < ∞` if and only if `λ > λ_c`. (iv) The Gibbs measures on the tuned tori converge locally, with all moments, to the
tempered Gibbs measure at `λ_c`, which is mixing. (v) Its two-point function is `G(x) = (2π)^{-4} ∫_{[-π,π]⁴} e^{ip·x} Ĝ(p) dp`,
where for almost every `p`, `c/ω(p) ≤ Ĝ(p) ≤ 1/ω(p)`." Section 9 holds for `g` sufficiently small (lines 2799–2801).

Differences of form, with reasons.
* `λ_c` is `criticalMass g = inf {λ : χ(λ) < ∞}` of Part I, not an existential (rule 3: one object for Theorems A–E and
  Sections 10–14). The paper defines `λ_c = sup {λ : ∂_h^+ p(λ, 0) > 0}` (line 2884); by (iii) the two numbers agree, and (iii)
  determines `λ_c` (`criticalMass_eq_of_iff`).
* "the tempered Gibbs measure at `λ_c`" is `criticalLaw g`, the free state at `λ_c` (Part I); the proof shows that it is the
  free state (line 2901). It is stated that this measure is a tempered Gibbs measure at `λ_c`, translation invariant (proof,
  line 2889; used by Sections 10–13) and mixing (`IsMixing`, line 2905).
* "the spontaneous magnetisation is positive" (as in Theorem A of Part I): a largest tempered Gibbs measure exists,
  and `∫ φ(0) dγ > 0` for every one (there is exactly one, Lemma 9.2). A positive Bochner integral contains integrability.
* (v): `Ĝ` is a version of the spectral density in the sense of Section 10 (`IsCriticalSpectralDensity`: integrable on
  `[-π, π]⁴`, `2π`-periodic, with Fourier coefficients `G(x)`), so that the statements of Section 10 apply to it. The bounds
  hold almost everywhere on `ℝ⁴` (equivalent, by periodicity). `ω` is `latticeSymbol`.
* Asserted for the `g` concerned (the parts of `CriticalObjectsWellDefined g` that Section 9 proves; the limit
  `ν_∞` of that structure is Section 10's): the specifications are probability measures (line 2703); the free state exists at
  every mass, with convergence of all moments (line 2748), so `freeState`, `susceptibility` and `criticalLaw` are the paper's
  objects (with (iii) the `sInf` is that of `(λ_c, ∞)`); `1/ω` is integrable on `[-π, π]⁴`, so `G₀(0) = latticeGreen 0` is
  not a junk integral.
* "uniqueness" is `∃!`; `χ` is `susceptibility g` in `ℝ≥0∞`.
* Order of the constants: the proof uses the constants fixed in
  Sections 7–9 (setup `F`: the constants of Definition 7.3, `b`, `θ`, `Λ'`, `ς`, `L/ℓ_M`, `K`, `A`, `K'`); since none of them
  appears in the claims, they are chosen inside the proof, and only `g₀`, `C` (of `O(g²)`) and `c` are existential, all chosen
  before `g`. -/
def CriticalPoint.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    -- D8: the literal objects are the paper's
    (∀ (lam h : ℝ) (U : Finset Site) (η : Field), IsProbabilityMeasure (specification g lam h U η)) ∧
    (∀ lam : ℝ, IsFreeState g lam (freeState g lam)) ∧
    IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone ∧
    -- `λ_c = −3gG₀(0) + O(g²)`
    |criticalMass g - (-3 * g * latticeGreen 0)| ≤ C * g ^ 2 ∧
    -- (ii)
    (∀ lam : ℝ, criticalMass g ≤ lam → ∃! γ : Measure Field, IsTemperedGibbs g lam 0 γ) ∧
    (∀ lam : ℝ, lam < criticalMass g →
      (∃ γ : Measure Field, IsLargestTemperedGibbs g lam γ) ∧
      ∀ γ : Measure Field, IsLargestTemperedGibbs g lam γ → 0 < ∫ φ, φ 0 ∂γ) ∧
    -- (iii)
    (∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam) ∧
    -- (iv), the limit
    IsTemperedGibbs g (criticalMass g) 0 (criticalLaw g) ∧ IsTranslationInvariant (criticalLaw g) ∧
    IsMixing (criticalLaw g) ∧
    -- (v)
    ∃ Ghat : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g Ghat ∧
      ∀ᵐ p : Fin 4 → ℝ, c / latticeSymbol p ≤ Ghat p ∧ Ghat p ≤ 1 / latticeSymbol p

end Phi44
