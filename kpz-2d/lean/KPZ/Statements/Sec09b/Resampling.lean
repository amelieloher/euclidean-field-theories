module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lemma 8.8 and Lemma 8.9 of Section 8

Both lemmas are pure probability; they are stated on an arbitrary probability space.

* Lemma 8.8 is stated for `ℝ≥0∞`-valued variables (the paper's `X_{j,k} ≥ 0`; a real
  nonnegative family is used through `ENNReal.ofReal`, which has the same `L^q` norms), so that the
  infinite sum and the maximum over a finite, possibly empty, index set need no junk conventions.
* Lemma 8.9 is stated in the abstract form its proof uses: the resampled masses `M̃_i`, together
  with the unchanged restricted masses `M'_i`, have the same joint law as `(M_i, M'_i)`. In the
  paper's setting this follows from the splicing of noises (`ξ̃ = ξ` on `𝒮`, `ξ̃ = ξ'` off `𝒮`, with
  `ξ'` an independent copy, is again a white noise independent of `𝓗`) together with "`M'_i`
  depends on `ξ` only through its restriction to `𝒮`" (so `M̃'_i = M'_i`). This step is not
  formalized, and no other proof uses the lemma. Norms are extended (`eLpNorm`), with
  `0 · ∞ = 0`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 8.8** (Chaining):
"Let `α, B ≥ 1`, `1 ≤ p < ∞`, `p' = p + α²` and `r₀ > 0`. For `j ≥ 0` let `X_{j,k} ≥ 0`,
`k ∈ 𝒥_j`, satisfy `|𝒥_j| ≤ B 2^{αj}`, `‖X_{j,k}‖_{p'} ≤ B 2^{-j/α} r₀`. Then
`‖∑_j max_k X_{j,k}‖_p ≤ C(α,B,p) r₀`, where the maximum over the empty set is zero."

Differences of form:
* `X_{j,k}` takes values in `ℝ≥0∞` (more general than nonnegative reals); the maximum is
  `Finset.sup` (`= 0` on the empty set), the sum is `tsum` in `ℝ≥0∞`;
* the index sets are `Finset`s `𝒥 j` of an arbitrary type `ι`;
* added: each `X_{j,k}` is a.e.-measurable (automatic in the paper, where every random variable is
  measurable; Minkowski's inequality in Lean needs it);
* `C` depends on `α, B, p` only and is chosen before `r₀` and the probability space. -/
def Chaining.Stmt : Prop :=
  ∀ α B p : ℝ, 1 ≤ α → 1 ≤ B → 1 ≤ p →
    ∃ C : ℝ, ∀ r₀ : ℝ, 0 < r₀ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ι : Type) (𝒥 : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ≥0∞),
        (∀ j, ∀ k ∈ 𝒥 j, AEMeasurable (X j k) P) →
        (∀ j : ℕ, ((𝒥 j).card : ℝ) ≤ B * (2 : ℝ) ^ (α * j)) →
        (∀ j : ℕ, ∀ k ∈ 𝒥 j, eLpNorm (X j k) (ENNReal.ofReal (p + α ^ 2)) P ≤
          ENNReal.ofReal (B * (2 : ℝ) ^ (-((j : ℝ) / α)) * r₀)) →
        eLpNorm (fun ω => ∑' j, (𝒥 j).sup fun k => X j k ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * r₀)

/-- **Lemma 8.9** (Resampling):
"Let `𝓗` be a σ-field independent of `ξ` and `𝒮 ⊆ ℝ × 𝕋_l` measurable. Let `ξ'` be a copy of `ξ`
independent of `σ(𝓗, ξ)`, and set `ξ̃ = ξ` on `𝒮` and `ξ̃ = ξ'` off `𝒮`. For `i ≤ n` let
`0 < M'_i ≤ M_i` be functions of `𝓗` and `ξ`, where `M'_i` depends on `ξ` only through its
restriction to `𝒮`. Let `U = ∑_i ± log M_i`, let `Ũ` be the same function of `𝓗` and `ξ̃`, and let
`φ_i = E[1 - M'_i/M_i]`. Then `‖U - Ũ‖₂ ≤ 4 ∑_i φ_i^{1/2} + 2 (4 ∑_i φ_i)^{1/4} ‖U‖₄`."

Differences of form:
* abstract form (module doc): `M̃_i` is the resampled `M_i`, and the hypothesis is that the family
  `((M̃_i, M'_i))_i` has the same joint law as `((M_i, M'_i))_i`; the paper's setting gives it by
  the splicing of noises (not formalized). The proof uses only this
  ("resampling preserves the law");
* the signs `±` are coefficients `σ_i` with `|σ_i| ≤ 1` (more general), and the indices are
  `Fin n`;
* `0 < M'_i ≤ M_i` holds almost surely;
* added: `M_i, M'_i, M̃_i` are a.e.-measurable (automatic in the paper; without it `Measure.map`
  would be `0` and the law hypothesis empty);
* extended norms (`eLpNorm`), `0 · ∞ = 0` (with real norms the statement
  needs `U ∈ L⁴`; with extended norms it holds as printed). -/
def Resampling.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (M M' Mt : Fin n → Ω → ℝ) (σ : Fin n → ℝ),
    (∀ i, AEMeasurable (M i) P) → (∀ i, AEMeasurable (M' i) P) →
    (∀ i, AEMeasurable (Mt i) P) →
    (∀ i, ∀ᵐ ω ∂P, 0 < M' i ω ∧ M' i ω ≤ M i ω) →
    P.map (fun ω i => (M i ω, M' i ω)) = P.map (fun ω i => (Mt i ω, M' i ω)) →
    (∀ i, |σ i| ≤ 1) →
    let U : Ω → ℝ := fun ω => ∑ i, σ i * Real.log (M i ω)
    let Ut : Ω → ℝ := fun ω => ∑ i, σ i * Real.log (Mt i ω)
    let φ : Fin n → ℝ := fun i => ∫ ω, (1 - M' i ω / M i ω) ∂P
    eLpNorm (U - Ut) 2 P ≤
      ENNReal.ofReal (4 * (∑ i, Real.sqrt (φ i))) +
        ENNReal.ofReal (2 * (4 * (∑ i, φ i)) ^ (1 / 4 : ℝ)) * eLpNorm U 4 P

end KPZ
