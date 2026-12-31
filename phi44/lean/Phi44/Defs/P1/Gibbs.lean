module

public import Phi44.Defs.P1.LatticeOps
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Gibbs measures of the `φ⁴` model on `ℤ⁴`

Paper `paper/phi44.tex`, lines 76 (`e.gibbs`), 95–99, 2629–2633, 2676, 2684, 2695.

* `localEnergy g λ h U φ`: the energy of the spins in a finite set `U`, including their bonds with the exterior neighbours
  (line 2703): `∑_{bonds b touching U} ½(∇φ)_b² + ∑_{x∈U} (λ/2 φ(x)² + g/4 φ(x)⁴ − hφ(x))`. Every bond `{x, x+e_k}` with an
  end in `U` is counted once. This differs from the paper's convention of line 2701 (on-site `(8+λ)φ²/2`, bonds `−φ(x)φ(y)`) by
  a function of the exterior spins only, which cancels in the normalisation.
* `specification g λ h U η`: the Gibbs measure in `U` with exterior spins `η` (line 2703), a measure on `Field` which equals `η`
  off `U` and has density `∝ exp(−localEnergy)` on `ℝ^U`. A literal formula, total: it is the zero measure when the normaliser
  is `0` or `∞` (for instance `g = 0`, `λ = −9`). It is always a finite measure (`specification_isFiniteMeasure`, proved), and
  a probability measure exactly when the normaliser is finite and positive; every statement that reads it asserts this
  (`Phi44.CriticalObjectsWellDefined`, background `Phi44.SpecificationIsProbability.Stmt`).
* `IsGibbs`: the DLR equations `μ γ_U = μ` for every finite `U` (line 2703, Georgii, Remark 1.24 for proper kernels).
* `IsTempered`: averages of `φ²` over the balls `siteBall r` (`r ∈ ℕ`) centred at the origin are a.s. bounded (line 113).
  Integer radii suffice: balls of radii in `[r, r+1)` have comparable numbers of sites.
* `boxGibbs g λ n`: the Gibbs measure in `box n` with zero exterior spins, at zero field; `boxGibbsFinite` is the same as an
  element of `FiniteMeasure Field`, which carries the topology of weak convergence.
* `freeState g λ`: the free state, "the limit of the Gibbs measures in boxes with zero exterior spins" (line 113), defined
  literally as that limit: `limUnder atTop` of `boxGibbsFinite g λ` in `FiniteMeasure Field` (weak convergence; on
  `ℝ^{ℤ⁴}` with the product topology this is convergence of the finite-dimensional laws, the paper's "converge locally").
  No choice of a characterised object: the limit of a named sequence (ruling 2(a)). That the limit exists, and that the
  convergence holds with all moments (`IsFreeState`, line 2705), is the background statement `Phi44.FreeStateExists.Stmt`
  and is asserted by every statement that reads `freeState` (`Phi44.CriticalObjectsWellDefined`).
* `susceptibility g λ = χ(λ) = ∑_x E[φ(0)φ(x)]` in the free state (line 115), in `ℝ≥0∞`: a sum of nonnegative terms in
  `ℝ≥0∞` always exists, and is `⊤` exactly when the paper's `χ(λ)` is infinite (no junk value `0` of a divergent `tsum`). The
  terms are `ENNReal.ofReal` of the correlations, which are nonnegative (Griffiths–Ginibre; background
  `Phi44.FreeStateCorrelationsNonnegative.Stmt`), so nothing is clipped.
* `StochasticLE` (line 2767) and `IsLargestTemperedGibbs`: the largest tempered Gibbs measure `γ⁺` (line 117, Lemma 9.2) is
  defined by a property, so it is NOT a Lean object (ruling 2(b)): statements quantify over every `γ` with
  `IsLargestTemperedGibbs g λ γ`, and existence and uniqueness are `Phi44.PlusStateExistsUnique.Stmt`. The spontaneous
  magnetisation `γ⁺[φ(0)]` is written `∫ φ, φ 0 ∂γ` for such `γ`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- The field equal to `ζ` on `U` and to `η` off `U`. -/
def glue (U : Finset Site) (ζ : U → ℝ) (η : Field) : Field :=
  fun x => if hx : x ∈ U then ζ ⟨x, hx⟩ else η x

/-- The energy of the spins in the finite set `U`, with their bonds to the exterior neighbours (lines 76, 2701–2703), at mass
`λ`, coupling `g` and external field `h`. The bond `{x, x + e_k}` is counted at `x` if `x ∈ U`, and at `x + e_k` if only
`x + e_k ∈ U`. -/
def localEnergy (g lam h : ℝ) (U : Finset Site) (φ : Field) : ℝ :=
  ∑ x ∈ U, ((∑ k, (latticeGrad k φ x ^ 2 / 2 +
      if x - unitVec k ∈ U then 0 else latticeGrad k φ (x - unitVec k) ^ 2 / 2)) +
    lam / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - h * φ x)

/-- The Boltzmann weight `exp(−H_U)` of the spins `ζ` in `U` with exterior `η`. -/
def boltzmannWeight (g lam h : ℝ) (U : Finset Site) (η : Field) (ζ : U → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-localEnergy g lam h U (glue U ζ η)))

/-- The Gibbs measure in the finite set `U` with exterior spins `η` (line 2703): the law on `Field` equal to `η` off `U`, whose
spins in `U` have the density `exp(−H_U)/Z` with respect to Lebesgue measure on `ℝ^U`. The zero measure if `Z ∈ {0, ∞}`;
statements that read it assert `0 < Z < ∞`. -/
def specification (g lam h : ℝ) (U : Finset Site) (η : Field) : Measure Field :=
  (∫⁻ ζ, boltzmannWeight g lam h U η ζ)⁻¹ •
    (volume.withDensity (boltzmannWeight g lam h U η)).map fun ζ => glue U ζ η

theorem measurable_glue (U : Finset Site) (η : Field) : Measurable fun ζ : U → ℝ => glue U ζ η := by
  refine Measurable.of_eval fun x => ?_
  unfold glue
  by_cases hx : x ∈ U
  · simp only [hx, dite_true]; exact measurable_pi_apply _
  · simp only [hx, dite_false]; exact measurable_const

private theorem ennreal_inv_mul_le_one (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ht
  · simp
  rw [ENNReal.inv_mul_cancel h0 ht]

/-- The specification is always a finite measure (of mass `1`, or `0` if the normaliser is `0` or `∞`). -/
instance specification_isFiniteMeasure (g lam h : ℝ) (U : Finset Site) (η : Field) :
    IsFiniteMeasure (specification g lam h U η) := by
  refine ⟨?_⟩
  unfold specification
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue U η) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ennreal_inv_mul_le_one _).trans_lt ENNReal.one_lt_top

/-- A Gibbs measure (DLR) of the `φ⁴` specification at mass `λ`, coupling `g`, field `h`: a probability measure with
`μ(A) = ∫ γ_U(η)(A) dμ(η)` for every finite `U` and measurable `A`. -/
def IsGibbs (g lam h : ℝ) (μ : Measure Field) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (U : Finset Site) (A : Set Field), MeasurableSet A → μ A = ∫⁻ η, specification g lam h U η A ∂μ

/-- Tempered (line 113): almost surely the averages of `φ²(x)` over the balls centred at the origin are bounded. -/
def IsTempered (μ : Measure Field) : Prop :=
  ∀ᵐ φ ∂μ, ∃ C : ℝ, ∀ r : ℕ, ∑ x ∈ siteBall r, φ x ^ 2 ≤ C * (siteBall r).card

/-- A tempered Gibbs measure at `(λ, h)`. -/
def IsTemperedGibbs (g lam h : ℝ) (μ : Measure Field) : Prop := IsGibbs g lam h μ ∧ IsTempered μ

/-- The Gibbs measure in `box n` with zero exterior spins, at zero field. -/
def boxGibbs (g lam : ℝ) (n : ℕ) : Measure Field := specification g lam 0 (box n) 0

/-- `boxGibbs g λ n` as a finite measure (an element of `FiniteMeasure Field`, with the topology of weak convergence). -/
def boxGibbsFinite (g lam : ℝ) (n : ℕ) : FiniteMeasure Field :=
  ⟨boxGibbs g lam n, specification_isFiniteMeasure g lam 0 (box n) 0⟩

/-- The spins of `φ` in the finite set `s`. -/
def restrictTo (s : Finset Site) (φ : Field) : s → ℝ := fun x => φ x

/-- `F` is bounded by a polynomial. -/
def PolyBounded {s : Finset Site} (F : (s → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ z, |F z| ≤ C * (1 + ∑ i, |z i|) ^ k

/-- Laws of fields converge locally with all moments (line 2705): for every continuous function `F` of finitely many spins
bounded by a polynomial, `F` is integrable (under the limit, and eventually along the sequence) and `E_n[F] → E[F]`. -/
def ConvergesLocallyWithMoments (μ : ℕ → Measure Field) (ν : Measure Field) : Prop :=
  ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → PolyBounded F →
    Integrable (fun φ => F (restrictTo s φ)) ν ∧
    (∀ᶠ n in atTop, Integrable (fun φ => F (restrictTo s φ)) (μ n)) ∧
    Tendsto (fun n => ∫ φ, F (restrictTo s φ) ∂μ n) atTop (𝓝 (∫ φ, F (restrictTo s φ) ∂ν))

/-- `ν` is a probability measure to which the Gibbs measures in boxes with zero exterior spins converge locally with all
moments (line 113, lines 2705 and 2748). -/
def IsFreeState (g lam : ℝ) (ν : Measure Field) : Prop :=
  IsProbabilityMeasure ν ∧ ConvergesLocallyWithMoments (boxGibbs g lam) ν

/-- The free state (line 113): the limit, for the weak convergence of finite measures on `Field = ℝ^{ℤ⁴}`, of the Gibbs
measures in the boxes `[-n,n]⁴` with zero exterior spins, at zero field. A literal limit (junk value of `limUnder` if it does
not exist); its existence, and the convergence with all moments, is `Phi44.FreeStateExists.Stmt`, asserted by the statements
that read it. -/
def freeState (g lam : ℝ) : Measure Field :=
  ((limUnder atTop (boxGibbsFinite g lam) : FiniteMeasure Field) : Measure Field)

/-- If the box Gibbs measures converge weakly to `ν`, then `ν` is the free state. -/
theorem freeState_eq_of_tendsto {g lam : ℝ} {ν : FiniteMeasure Field}
    (h : Tendsto (boxGibbsFinite g lam) atTop (𝓝 ν)) : freeState g lam = ν := by
  unfold freeState
  rw [h.limUnder_eq]

/-- The susceptibility `χ(λ) = ∑_{x∈ℤ⁴} E[φ(0)φ(x)]` in the free state (line 115), in `ℝ≥0∞`. The sum of nonnegative terms
always exists in `ℝ≥0∞`; it is `⊤` when the paper's sum is infinite. The correlations of the free state are nonnegative
(`Phi44.FreeStateCorrelationsNonnegative.Stmt`), so `ENNReal.ofReal` clips nothing. -/
def susceptibility (g lam : ℝ) : ℝ≥0∞ :=
  ∑' x : Site, ENNReal.ofReal (∫ φ, φ 0 * φ x ∂freeState g lam)

/-- The stochastic order (line 2767): `μ ≤ ν` if the mean of every bounded continuous increasing function of finitely many
spins is smaller under `μ`. -/
def StochasticLE (μ ν : Measure Field) : Prop :=
  ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → Monotone F → (∃ C, ∀ z, |F z| ≤ C) →
    ∫ φ, F (restrictTo s φ) ∂μ ≤ ∫ φ, F (restrictTo s φ) ∂ν

/-- `γ` is the largest tempered Gibbs measure at mass `λ` and zero field for the stochastic order (lines 117, 2756). Not
turned into an object (ruling 2(b)): statements quantify over every such `γ`. -/
def IsLargestTemperedGibbs (g lam : ℝ) (γ : Measure Field) : Prop :=
  IsTemperedGibbs g lam 0 γ ∧ ∀ γ', IsTemperedGibbs g lam 0 γ' → StochasticLE γ' γ

end Phi44
