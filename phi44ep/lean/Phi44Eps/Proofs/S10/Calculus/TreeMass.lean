module

public import Phi44Eps.Defs.S10.SignedConfigurations
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The convolution of signed measures, and the moments of the law of a tree

Preparations for Lemma 10.6 (ii) of the paper (lines 3572 and 3604–3612): the variation of a convolution, the splitting of the first edge off a tree, and the bound
`∫ (1 + max_i |v_i|)^400 d|ρ|(v) ≤ ∏ ‖η_e‖₁` for the law `ρ` of the displacements of the other edges.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelNorm

private theorem enorm_mul_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

section Conv

variable {G : Type*} [Add G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- The variation of a convolution is at most the convolution of the variations. -/
public theorem lintegral_variation_conv_le (α ρ : SignedMeasure G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(signedConv α ρ).variation ≤ ∫⁻ x, ∫⁻ y, f (x + y) ∂ρ.variation ∂α.variation := by
  have := isFiniteMeasure_variation α
  have := isFiniteMeasure_variation ρ
  have h2 : Measurable fun p : G × G => p.1 + p.2 := measurable_add
  have h1 : (signedConv α ρ).variation ≤ (α.variation.prod ρ.variation).map fun p => p.1 + p.2 := by
    refine VectorMeasure.variation_map_le.trans (Measure.map_mono ?_ h2)
    refine VectorMeasure.variation_prod_le.trans fun s => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' enorm_mul_le_one
  refine (lintegral_mono' h1 le_rfl).trans_eq ?_
  rw [lintegral_map hf h2]
  exact lintegral_prod _ (hf.comp h2).aemeasurable

/-- The integral of a bounded function against a convolution. -/
public theorem enorm_integral_conv_le (α ρ : SignedMeasure G) {f : G → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ‖∫ᵛ x, f x ∂•(signedConv α ρ)‖ₑ ≤ ∫⁻ y, ‖∫ᵛ x, f (x + y) ∂•α‖ₑ ∂ρ.variation := by
  have := isFiniteMeasure_variation α
  have := isFiniteMeasure_variation ρ
  have h2 : Measurable fun p : G × G => p.1 + p.2 := measurable_add
  have hi : Integrable (fun p : G × G => f (p.1 + p.2)) (α.variation.prod ρ.variation) :=
    Integrable.of_bound (hf.comp h2).aestronglyMeasurable B (Filter.Eventually.of_forall fun p => hB _)
  rw [signedConv, VectorMeasure.integral_map h2 hf.aestronglyMeasurable hi.prod_vectorMeasure, VectorMeasure.integral_prod_smul_symm hi]
  exact VectorMeasure.enorm_integral_le_lintegral_enorm.trans (mul_le_of_le_one_left' enorm_mul_le_one)

end Conv

variable {m : ℕ}

/-- The weight `(1 + max_i |v_i|)^400` of the displacements. -/
@[irreducible] public def shiftWeight (y : Fin m → Space) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖y‖) ^ 400)

public theorem shiftWeight_eq (y : Fin m → Space) : shiftWeight y = ENNReal.ofReal ((1 + ‖y‖) ^ 400) := by rw [shiftWeight]

public theorem measurable_shiftWeight : Measurable (shiftWeight : (Fin m → Space) → ℝ≥0∞) := by
  simp only [funext shiftWeight_eq]
  exact ((continuous_const.add continuous_norm).pow 400).measurable.ennreal_ofReal

private theorem shiftWeight_add_le (x y : Fin m → Space) : shiftWeight (x + y) ≤ shiftWeight x * shiftWeight y := by
  rw [shiftWeight_eq, shiftWeight_eq, shiftWeight_eq, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
  have h1 := norm_add_le x y
  have h2 := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  linarith only [h1, h2]

private theorem shiftWeight_edgeShift_le (I : Finset (Fin m)) (v : Space) : shiftWeight (edgeShift I v) ≤ ENNReal.ofReal ((1 + ‖v‖) ^ 400) := by
  rw [shiftWeight_eq]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_)) _)
  unfold edgeShift
  split_ifs
  · exact le_rfl
  · simp

/-- The first edge of a tree is split off. -/
public theorem treeMeasure_succ {n : ℕ} (I : Fin (n + 1) → Finset (Fin m)) (η : Fin (n + 1) → SignedMeasure Space) :
    treeMeasure I η = signedConv ((η 0).map (edgeShift (I 0))) (treeMeasure (fun e : Fin n => I e.succ) fun e => η e.succ) := by
  simp only [treeMeasure, List.ofFn_succ, List.foldr_cons]

/-- The moment of order 400 of the displacements in a tree (line 3612). -/
public theorem lintegral_shiftWeight_tree_le {n : ℕ} (I : Fin n → Finset (Fin m)) (η : Fin n → SignedMeasure Space) :
    ∫⁻ y, shiftWeight y ∂(treeMeasure I η).variation ≤ ∏ e, displacementNormOne (η e).variation := by
  induction n with
  | zero =>
    have h : treeMeasure I η = VectorMeasure.dirac 0 1 := by simp [treeMeasure]
    rw [h, VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ measurable_shiftWeight, shiftWeight_eq]
    simp
  | succ n ih =>
    rw [treeMeasure_succ, Fin.prod_univ_succ]
    refine (lintegral_variation_conv_le _ _ measurable_shiftWeight).trans ?_
    have h1 : ∫⁻ x, shiftWeight x ∂((η 0).map (edgeShift (I 0))).variation ≤ displacementNormOne (η 0).variation := by
      refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
      rw [lintegral_map measurable_shiftWeight (measurable_edgeShift _)]
      exact lintegral_mono fun v => shiftWeight_edgeShift_le _ v
    calc _ ≤ ∫⁻ x, shiftWeight x * ∏ e : Fin n, displacementNormOne (η e.succ).variation ∂((η 0).map (edgeShift (I 0))).variation := by
          refine lintegral_mono fun x => ?_
          refine (lintegral_mono fun y => shiftWeight_add_le x y).trans ?_
          rw [lintegral_const_mul _ measurable_shiftWeight]
          exact mul_le_mul_right (ih _ _) _
      _ ≤ _ := by
          rw [lintegral_mul_const _ measurable_shiftWeight]
          exact mul_le_mul_left h1 _

end Phi44Eps.Proofs.KernelNorm
