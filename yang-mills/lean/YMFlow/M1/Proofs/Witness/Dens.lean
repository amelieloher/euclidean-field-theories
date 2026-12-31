module

public import YMFlow.M1.Proofs.Witness.GauAvg
public import YMFlow.M1.Proofs.Witness.Abstract
public import Mathlib.Probability.Moments.Covariance
import YMFlow.Lib.Misc.Misc04

/-!
# Witness: integrals against a density, and covariances of bounded functions
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Witness

open MeasureTheory ProbabilityTheory YMFlow YMFlow.InfVol

variable {N : ℕ}

/-- The covariance of two bounded measurable functions. -/
theorem covariance_bdd {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {C : ℝ} (hfC : ∀ u, |f u| ≤ C)
    (hgC : ∀ u, |g u| ≤ C) :
    covariance f g P = ∫ u, f u * g u ∂P - (∫ u, f u ∂P) * ∫ u, g u ∂P := by
  have h1 : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hfC u)
  have h2 : MemLp g 2 P := MemLp.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hgC u)
  rw [covariance_eq_sub h1 h2]
  rfl

/-- The integral against `ρ · m` of a function, `ρ` measurable (a negative part is cut off). -/
theorem integral_withDensity_real {X : Type*} [MeasurableSpace X] {m : Measure X} {ρ : X → ℝ}
    (hρ : Measurable ρ) {F : X → ℝ} :
    ∫ u, F u ∂(m.withDensity fun u => ENNReal.ofReal (ρ u)) = ∫ u, max (ρ u) 0 * F u ∂m := by
  rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal', smul_eq_mul]

theorem transfer_bound {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {ρ₁ ρ₂ : X → ℝ} (h1 : Measurable ρ₁) (h2 : Measurable ρ₂) {M : ℝ}
    (hM1 : ∀ u, |ρ₁ u| ≤ M) (hM2 : ∀ u, |ρ₂ u| ≤ M) {δ : ℝ}
    (hδ : ∀ u, |max (ρ₁ u) 0 - max (ρ₂ u) 0| ≤ δ) {c : ℝ} {F : X → ℝ} (hF : Measurable F)
    (hF2 : ∀ u, 0 ≤ F u ∧ F u ≤ c) :
    |∫ u, F u ∂(m.withDensity fun u => ENNReal.ofReal (ρ₁ u)) -
      ∫ u, F u ∂(m.withDensity fun u => ENNReal.ofReal (ρ₂ u))| ≤ c * δ := by
  have hi : ∀ {ρ : X → ℝ}, Measurable ρ → (∀ u, |ρ u| ≤ M) →
      Integrable (fun u => max (ρ u) 0 * F u) m := fun {ρ} hρ hM =>
    integrable_of_abs_le ((hρ.max measurable_const).mul hF) (M * c) fun u => by
      rw [abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_nonneg (hF2 u).1]
      have h0 : 0 ≤ M := (abs_nonneg _).trans (hM u)
      have : max (ρ u) 0 ≤ M := max_le ((le_abs_self _).trans (hM u)) h0
      exact mul_le_mul this (hF2 u).2 (hF2 u).1 h0
  rw [integral_withDensity_real h1, integral_withDensity_real h2, ← integral_sub (hi h1 hM1)
    (hi h2 hM2)]
  refine abs_integral_le_integral_abs.trans ?_
  have hint : Integrable (fun u => |max (ρ₁ u) 0 * F u - max (ρ₂ u) 0 * F u|) m :=
    ((hi h1 hM1).sub (hi h2 hM2)).abs
  calc ∫ u, |max (ρ₁ u) 0 * F u - max (ρ₂ u) 0 * F u| ∂m ≤ ∫ _, c * δ ∂m := by
        refine integral_mono hint (integrable_const _) fun u => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (hF2 u).1]
        have := hδ u
        have h0 : 0 ≤ δ := (abs_nonneg _).trans this
        calc |max (ρ₁ u) 0 - max (ρ₂ u) 0| * F u ≤ δ * c :=
              mul_le_mul this (hF2 u).2 (hF2 u).1 h0
          _ = c * δ := mul_comm _ _
    _ = c * δ := by simp

theorem marginal_L1 {Y Y₀ : Finset (Link ℤ)} (ι : ↥Y₀ → ↥Y) (hι : Function.Injective ι)
    {p : (↥Y → SU N) → ℝ} (hp : Measurable p) {M : ℝ} (hp0 : ∀ u, 0 ≤ p u ∧ p u ≤ M)
    {ψ : (↥Y₀ → SU N) → ℝ} (hψ : Measurable ψ) {C : ℝ} (hψ0 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ C) :
    ∫ u, ψ (u ∘ ι) ∂((haarY N Y).withDensity fun u => ENNReal.ofReal (p u)) ≤
      M * ∫ u, ψ u ∂haarY N Y₀ := by
  haveI := isProbabilityMeasure_haarSU N
  have hm : Measurable fun u : ↥Y → SU N => u ∘ ι :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hψι : Measurable fun u : ↥Y → SU N => ψ (u ∘ ι) := hψ.comp hm
  have hint : Integrable (fun u : ↥Y → SU N => ψ (u ∘ ι)) (haarY N Y) :=
    integrable_of_abs_le hψι C fun u => by rw [abs_of_nonneg (hψ0 _).1]; exact (hψ0 _).2
  rw [integral_withDensity_real hp]
  have e : ∫ u, ψ u ∂haarY N Y₀ = ∫ u, ψ (u ∘ ι) ∂haarY N Y := by
    have h := Lib.Misc.pi_map_comp_injective (haarSU N) ι hι
    have := integral_map (μ := haarY N Y) hm.aemeasurable (f := ψ) hψ.aestronglyMeasurable
    unfold haarY at this ⊢
    rw [h] at this
    exact this
  rw [e, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
    (hint.const_mul M) (Filter.Eventually.of_forall fun u => ?_)
  · exact mul_nonneg (le_max_right _ _) (hψ0 _).1
  · beta_reduce
    rw [max_eq_left (hp0 u).1]
    exact mul_le_mul_of_nonneg_right (hp0 u).2 (hψ0 _).1

end YMFlow.M1.Witness
