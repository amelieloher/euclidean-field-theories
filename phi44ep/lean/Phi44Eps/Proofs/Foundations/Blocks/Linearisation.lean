module

public import Phi44Eps.Defs.Core.Ferromagnet
public import Phi44Eps.Proofs.Foundations.Blocks.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The Gaussian linearisation for one block of signs

Let `σ` be `N` signs with the couplings `1/N`, and `η > 0`. The sum of `η ∑ σ(a)` and an independent Gaussian variable with the variance `Nη²` has the density
proportional to `profile (v/(Nη)) ^ N` (`conv_blockLaw`). For the square `S²/(2N)` in the weight cancels that in the exponent of the Gaussian density with the mean `ηS`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.Blocks

/-- The couplings `1/N` between `N` signs. -/
@[expose] noncomputable def couplings (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun _ _ => (N : ℝ)⁻¹

/-- The law of `η ∑ σ(a)` for `N` signs with the couplings `1/N`. -/
@[expose] noncomputable def blockLaw (N : ℕ) (η : ℝ) : Measure ℝ :=
  (ferroLaw ⊤ 1 (couplings N) 0).map fun σ => η * ∑ a, σ a

private noncomputable def signs (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => singleSpin ⊤ 1

private theorem partition_def {X : Type*} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroPartition g b J h = ∫⁻ φ, ENNReal.ofReal (Real.exp (ferroExponent J h φ)) ∂Measure.pi fun _ => singleSpin g b := by
  unfold ferroPartition ferroMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private theorem lintegral_ferroLaw {X : Type*} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {H : (X → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ φ, H φ ∂ferroLaw g b J h =
      (ferroPartition g b J h)⁻¹ * ∫⁻ φ, ENNReal.ofReal (Real.exp (ferroExponent J h φ)) * H φ ∂Measure.pi fun _ => singleSpin g b := by
  unfold ferroLaw ferroMeasure
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (by unfold ferroExponent; fun_prop) hH]
  rfl

private theorem sfinite_signs (N : ℕ) : SigmaFinite (signs N) := by unfold signs; infer_instance

private theorem exponent_eq (N : ℕ) (σ : Fin N → ℝ) : ferroExponent (couplings N) 0 σ = (∑ a, σ a) ^ 2 / (2 * N) := by
  have h : ∑ x, ∑ y, (N : ℝ)⁻¹ * σ x * σ y = (N : ℝ)⁻¹ * (∑ a, σ a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  simp only [ferroExponent, couplings, h, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  ring

/-- The Laplace transform of the sum of `N` free signs. -/
private theorem lintegral_exp_signs (N : ℕ) (u : ℝ) :
    ∫⁻ σ, ENNReal.ofReal (Real.exp (u * ∑ a, σ a)) ∂signs N = ENNReal.ofReal ((2 * Real.cosh u) ^ N) := by
  have hi : Integrable (fun s : ℝ => Real.exp (u * s)) (singleSpin ⊤ 1) := by
    rw [singleSpin_top]
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  have h1 : ∫ s, Real.exp (u * s) ∂singleSpin ⊤ 1 = 2 * Real.cosh u := by
    rw [singleSpin_top, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac, Real.cosh_eq]
    simp
    ring
  have h2 : ∀ σ : Fin N → ℝ, Real.exp (u * ∑ a, σ a) = ∏ a, Real.exp (u * σ a) := fun σ => by rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h2]
  rw [signs, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun _ => hi) (Filter.Eventually.of_forall fun σ => by positivity),
    integral_fintype_prod_eq_pow (fun s : ℝ => Real.exp (u * s)), h1, Fintype.card_fin]

private theorem weight_mul_pdf {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) (S v : ℝ) :
    Real.exp (S ^ 2 / (2 * N)) * gaussianPDFReal (η * S) (N * η ^ 2).toNNReal v =
      (√(2 * Real.pi * (N * η ^ 2)))⁻¹ * Real.exp (-((v / (N * η)) ^ 2 / 2)) ^ N * Real.exp (v / (N * η) * S) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity), ← Real.exp_nat_mul, mul_left_comm, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add,
    ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The common constant of the numerator and the denominator. -/
private noncomputable def const (N : ℕ) (η : ℝ) : ℝ := (√(2 * Real.pi * (N * η ^ 2)))⁻¹ * 2 ^ N

private theorem lintegral_weight {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ σ, ENNReal.ofReal (Real.exp ((∑ a, σ a) ^ 2 / (2 * N))) * ∫⁻ y, G (η * ∑ a, σ a + y) ∂gaussianReal 0 (N * η ^ 2).toNNReal ∂signs N =
      ENNReal.ofReal (const N η) * ∫⁻ v, ENNReal.ofReal (profile (v / (N * η)) ^ N) * G v := by
  have := sfinite_signs N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (N * η ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hinner : ∀ x : ℝ, ∫⁻ y, G (x + y) ∂gaussianReal 0 (N * η ^ 2).toNNReal = ∫⁻ v, gaussianPDF x (N * η ^ 2).toNNReal v * G v := by
    intro x
    rw [← lintegral_map hG (measurable_const_add x), gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ hs,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hG]
    rfl
  let c : ℝ → ℝ := fun v => (√(2 * Real.pi * (N * η ^ 2)))⁻¹ * Real.exp (-((v / (N * η)) ^ 2 / 2)) ^ N
  have hc : ∀ v, 0 ≤ c v := fun v => by positivity
  have h1 : ∀ σ : Fin N → ℝ, ENNReal.ofReal (Real.exp ((∑ a, σ a) ^ 2 / (2 * N))) * ∫⁻ y, G (η * ∑ a, σ a + y) ∂gaussianReal 0 (N * η ^ 2).toNNReal =
      ∫⁻ v, ENNReal.ofReal (c v) * ENNReal.ofReal (Real.exp (v / (N * η) * ∑ a, σ a)) * G v := by
    intro σ
    rw [hinner, ← lintegral_const_mul _ (by have := measurable_gaussianPDF (η * ∑ a, σ a) (N * η ^ 2).toNNReal; fun_prop)]
    refine lintegral_congr fun v => ?_
    rw [← mul_assoc, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le, weight_mul_pdf hN hη, ENNReal.ofReal_mul (hc v)]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by have := continuous_profile.measurable; fun_prop)]
  refine lintegral_congr fun v => ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_exp_signs, ← ENNReal.ofReal_mul (hc v), ← mul_assoc,
    ← ENNReal.ofReal_mul (by unfold const; positivity)]
  congr 2
  simp only [c, const, profile, mul_pow]
  ring

private theorem partition_eq {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    ferroPartition ⊤ 1 (couplings N) 0 = ENNReal.ofReal (const N η) * ∫⁻ v, ENNReal.ofReal (profile (v / (N * η)) ^ N) := by
  have h := lintegral_weight hN hη (G := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [← h, partition_def]
  simp_rw [exponent_eq]
  rfl

private theorem const_pos {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) : 0 < const N η := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold const
  positivity

/-- **The linearisation.** -/
theorem conv_blockLaw {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    (blockLaw N η) ∗ (gaussianReal 0 (N * η ^ 2).toNNReal) = densityLaw fun v => profile (v / (N * η)) ^ N := by
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hm : Measurable fun x => ∫⁻ y, G (x + y) ∂gaussianReal 0 (N * η ^ 2).toNNReal := by fun_prop
  have hp := continuous_profile.measurable
  have hA := const_pos hN hη
  rw [Measure.lintegral_conv hG, blockLaw, lintegral_map hm (by fun_prop), lintegral_ferroLaw _ _ _ _ (by fun_prop), densityLaw, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG, partition_eq hN hη]
  simp only [Pi.mul_apply, exponent_eq]
  have h := lintegral_weight hN hη hG
  rw [signs] at h
  rw [h, smul_eq_mul, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hA).ne') (Or.inl ENNReal.ofReal_ne_top), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The block law is a probability measure if the density is integrable. -/
theorem isProbabilityMeasure_blockLaw {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hi : Integrable fun v => profile (v / (N * η)) ^ N) :
    IsProbabilityMeasure (blockLaw N η) := by
  have h := lintegral_density_ne ((continuous_profile.comp (continuous_id.div_const _)).pow N) (fun v => pow_pos (profile_pos _) N) hi
  have hA := const_pos hN hη
  have : IsProbabilityMeasure (ferroLaw ⊤ 1 (couplings N) 0) := by
    refine ferroLaw_isProbabilityMeasure ?_ ?_ <;> rw [partition_eq hN hη]
    · exact mul_ne_zero (ENNReal.ofReal_pos.2 hA).ne' h.1
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.2
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 this

end Phi44Eps.Proofs.Blocks
