module

public import Phi44Eps.Defs.P1b.HeatBath
public import Phi44Eps.Proofs.Foundations.HeatBath.Law
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.S5.Signs.SignSum
import Mathlib.Probability.Moments.Variance

/-!
# Conditional means given the Ising spins, and a bound for the heat-bath form

Paper `paper/phi44eps.tex`, lines 9422–9437, for the proof of Lemma A.3(i). Let `τ` map the product of the law `μ` of the spins and of the law `ν` of the noise to the law `μ'` of the observation.
* `sq_mean_le`: Jensen's inequality `𝔼[E[f(η) | φ]²] ≤ 𝔼[f(η)²]`.
* `heatBathForm_le_of_flip`: if the square of the change of `F` by a flip at `x` is at most `c (Aₓ + Aₓ')`, with the values of `Aₓ ≥ 0` before and after the flip, then `𝓗(F) ≤ c ∑ₓ 𝔼[Aₓ]`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ToIsing

section Mean

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] {μ : Measure A} {ν : Measure B} {μ' : Measure E} {τ : A × B → E}

/-- For almost every `φ` a function in `L²` is in `L²` as a function of the noise. -/
theorem ae_memLp_slice [SFinite μ] [SFinite ν] (hτ : MeasurePreserving τ (μ.prod ν) μ') {f : E → ℝ} (hf : MemLp f 2 μ') : ∀ᵐ φ ∂μ, MemLp (fun z => f (τ (φ, z))) 2 ν := by
  have h1 := hf.comp_measurePreserving hτ
  filter_upwards [h1.integrable_sq.prod_right_ae, h1.aestronglyMeasurable.prodMk_left] with φ h2 h3
  exact (memLp_two_iff_integrable_sq h3).2 h2

/-- The mean of an integrable function of `η` is the mean of its conditional mean. -/
theorem integral_slice [SFinite μ] [SFinite ν] (hτ : MeasurePreserving τ (μ.prod ν) μ') {f : E → ℝ} (hf : Integrable f μ') :
    ∫ φ, ∫ z, f (τ (φ, z)) ∂ν ∂μ = ∫ η, f η ∂μ' := by
  have h1 := hτ.integrable_comp_of_integrable hf
  have h4 : AEStronglyMeasurable f ((μ.prod ν).map τ) := by
    rw [hτ.map_eq]
    exact hf.aestronglyMeasurable
  rw [← hτ.map_eq, integral_map hτ.measurable.aemeasurable h4]
  exact (integral_prod _ h1).symm

/-- Jensen's inequality for the conditional mean. -/
theorem sq_mean_le [SFinite μ] [IsProbabilityMeasure ν] (hτ : MeasurePreserving τ (μ.prod ν) μ') {f : E → ℝ} (hf : MemLp f 2 μ') :
    ∫ φ, (∫ z, f (τ (φ, z)) ∂ν) ^ 2 ∂μ ≤ ∫ η, f η ^ 2 ∂μ' := by
  have h1 := hf.comp_measurePreserving hτ
  have hi : Integrable (fun φ => ∫ z, f (τ (φ, z)) ^ 2 ∂ν) μ := h1.integrable_sq.integral_prod_left
  have hle : ∀ᵐ φ ∂μ, (∫ z, f (τ (φ, z)) ∂ν) ^ 2 ≤ ∫ z, f (τ (φ, z)) ^ 2 ∂ν := by
    filter_upwards [ae_memLp_slice hτ hf] with φ hφ
    have h2 := variance_nonneg (fun z => f (τ (φ, z))) ν
    rw [variance_eq_sub hφ] at h2
    simpa using h2
  have hm : AEStronglyMeasurable (fun φ => ∫ z, f (τ (φ, z)) ∂ν) μ := h1.aestronglyMeasurable.integral_prod_right'
  have hi' : Integrable (fun φ => (∫ z, f (τ (φ, z)) ∂ν) ^ 2) μ := hi.mono' (hm.pow 2) (hle.mono fun φ h => by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  exact (integral_mono_ae hi' hi hle).trans_eq (integral_slice hτ (f := fun η => f η ^ 2) hf.integrable_sq)

end Mean

section Flip

open HeatBath

variable {X : Type*} [Fintype X] [DecidableEq X] {b : ℝ} {J : Matrix X X ℝ}

/-- The conditional variance of one spin: `E[(f - R f)²] = E[p (1 - p) Δ²]`. -/
private theorem sum_sub_resample_sq (hJ : J.IsSymm) (h : X → ℝ) (x : X) (f : (X → Bool) → ℝ) :
    ∑ σ, gibbs b J h σ * (f σ - resample b J h x f σ) ^ 2 =
      ∑ σ, gibbs b J h σ * (plusProb b J h x σ * (1 - plusProb b J h x σ) * (f (Function.update σ x true) - f (Function.update σ x false)) ^ 2) := by
  rw [sum_split x, sum_split x fun σ => gibbs b J h σ * _]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [resample_update, plusProb_update_self, Function.update_idem]
  have h1 := gibbs_update_true (b := b) h hJ x σ
  have h2 := gibbs_update_false (b := b) h hJ x σ
  rw [show resample b J h x f σ = plusProb b J h x σ * f (Function.update σ x true) + (1 - plusProb b J h x σ) * f (Function.update σ x false) from rfl]
  set p := plusProb b J h x σ
  set g₁ := gibbs b J h (Function.update σ x true)
  set g₂ := gibbs b J h (Function.update σ x false)
  set Δ := f (Function.update σ x true) - f (Function.update σ x false) with hΔ
  have e1 : f (Function.update σ x true) - (p * f (Function.update σ x true) + (1 - p) * f (Function.update σ x false)) = (1 - p) * Δ := by rw [hΔ]; ring
  have e2 : f (Function.update σ x false) - (p * f (Function.update σ x true) + (1 - p) * f (Function.update σ x false)) = -(p * Δ) := by rw [hΔ]; ring
  rw [e1, e2]
  linear_combination (1 - p) ^ 2 * Δ ^ 2 * h1 + p ^ 2 * Δ ^ 2 * h2

/-- **A bound for the heat-bath form** by the changes under the flips (lines 9424–9430). -/
theorem heatBathForm_le_of_flip (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) {F : (X → ℝ) → ℝ} (hF : Measurable F) {c : ℝ} (hc : 0 ≤ c) {A : X → (X → ℝ) → ℝ} (hA : ∀ x φ, 0 ≤ A x φ)
    (hle : ∀ x (σ : X → Bool), (F (spinField b (Function.update σ x true)) - F (spinField b (Function.update σ x false))) ^ 2 ≤
      c * (A x (spinField b (Function.update σ x true)) + A x (spinField b (Function.update σ x false)))) :
    heatBathForm (ferroLaw ⊤ b J h) F ≤ c * ∑ x, ∫ φ, A x φ ∂ferroLaw ⊤ b J h := by
  rw [heatBathForm_eq hb hJ h hF, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sum_sub_resample_sq hJ, integral_law]
  have h1 : ∑ σ, gibbs b J h σ * A x (spinField b σ) = ∑ σ, gibbs b J h σ * resample b J h x (fun σ => A x (spinField b σ)) σ := by
    have h2 := sum_gibbs_resample_symm (b := b) h hJ x (fun _ => 1) fun σ => A x (spinField b σ)
    rw [resample_of_forall b J h x fun _ _ => rfl] at h2
    simpa only [one_mul] using h2
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hp0 := plusProb_nonneg b J h x σ
  have hp1 := sub_nonneg.2 (plusProb_le_one b J h x σ)
  rw [mul_left_comm c]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hle x σ) (mul_nonneg hp0 hp1)).trans ?_) (gibbs_pos b J h σ).le
  rw [resample]
  set p := plusProb b J h x σ
  have a1 := mul_nonneg hc (mul_nonneg (mul_nonneg hp0 hp0) (hA x (spinField b (Function.update σ x true))))
  have a2 := mul_nonneg hc (mul_nonneg (mul_nonneg hp1 hp1) (hA x (spinField b (Function.update σ x false))))
  nlinarith only [a1, a2]

end Flip

end Phi44Eps.Proofs.ToIsing
