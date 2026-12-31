module

public import Phi44Eps.Defs.S9.Chain
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The standard Gaussian law on `ℝ^X`

The law `centredGaussian S` is the image of the product of the laws `N(0,1)` under the root of `S`, so that a singular `S` makes no difficulty. The product has the density `c e^{-|w|²/2}`. This gives
the integration by parts and the formula for a shift, both for the standard law; they are used for `centredGaussian S` in `ByParts.lean` and `Shift.lean` (paper `paper/phi44eps.tex`, lines 6371, 7327, 8688).
The exponential moments come from Fernique's theorem.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.GaussianParts

/-- The product of the laws `N(0,1)`. -/
public noncomputable abbrev stdG (X : Type*) [Fintype X] : Measure (X → ℝ) := Measure.pi fun _ => gaussianReal 0 1

public theorem centredGaussian_eq_map {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) : centredGaussian S = (stdG X).map (fun w => CFC.sqrt S *ᵥ w) := by
  rw [centredGaussian, multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, zero_add, ofLp_toEuclideanCLM]

public theorem measurable_mulVec {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix Y X ℝ) : Measurable fun w : X → ℝ => A *ᵥ w :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

public instance instIsProbabilityMeasureCentredGaussian {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) : IsProbabilityMeasure (centredGaussian S) := by
  rw [centredGaussian_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_mulVec _).aemeasurable).2 inferInstance

public theorem sqrt_transpose {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S :=
  Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian

public theorem sqrt_mul_sqrt {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) : CFC.sqrt S * CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S hS.nonneg

/-! ### Exponential moments -/

/-- A centred Gaussian field has all exponential moments. -/
public theorem integrable_exp_norm {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (C : ℝ) : Integrable (fun z => Real.exp (C * ‖z‖)) (centredGaussian S) := by
  have hG : IsGaussian (centredGaussian S) := by
    rw [centredGaussian]
    exact inferInstanceAs (IsGaussian ((multivariateGaussian 0 S).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ))))
  obtain ⟨c, hc, hi⟩ := hG.exists_integrable_exp_sq
  refine (hi.const_mul (Real.exp (C ^ 2 / (4 * c)))).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have h : C ^ 2 / (4 * c) + c * ‖z‖ ^ 2 - C * ‖z‖ = c * (‖z‖ - C / (2 * c)) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg hc.le (sq_nonneg (‖z‖ - C / (2 * c)))]

/-- A measurable function which is at most `A e^{C|z|}` is square integrable. -/
public theorem memLp_two_of_exp_bound {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) {f : (X → ℝ) → ℝ} (hf : Measurable f) (A C : ℝ) (h : ∀ z, |f z| ≤ A * Real.exp (C * ‖z‖)) :
    MemLp f 2 (centredGaussian S) := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (((integrable_exp_norm S (2 * C)).const_mul (A ^ 2)).mono' (hf.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, show 2 * C * ‖z‖ = C * ‖z‖ + C * ‖z‖ by ring, Real.exp_add]
  calc |f z| ^ 2 ≤ (A * Real.exp (C * ‖z‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h z) 2
    _ = _ := by ring

/-- `|⟨a, z⟩| ≤ |a|₁ |z|_∞`. -/
public theorem abs_dotProduct_le {X : Type*} [Fintype X] (a z : X → ℝ) : |a ⬝ᵥ z| ≤ (∑ x, |a x|) * ‖z‖ := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z x) (abs_nonneg _)

public theorem measurable_dotProduct {X : Type*} [Fintype X] (a : X → ℝ) : Measurable fun z : X → ℝ => a ⬝ᵥ z := by
  unfold dotProduct
  fun_prop

public theorem memLp_dotProduct {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (a : X → ℝ) : MemLp (fun z => a ⬝ᵥ z) 2 (centredGaussian S) := by
  refine memLp_two_of_exp_bound S (measurable_dotProduct a) (∑ x, |a x|) 1 fun z => (abs_dotProduct_le a z).trans ?_
  gcongr
  linarith [Real.add_one_le_exp (1 * ‖z‖)]

/-! ### The density -/

private theorem pi_withDensity_real {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hi : ∀ i, Integrable (f i)) (hp : ∀ i z, 0 ≤ f i z) :
    Measure.pi (fun i => volume.withDensity (fun z => ENNReal.ofReal (f i z))) = (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  let μ (i : ι) := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (f i z))
  have (i : ι) : IsFiniteMeasure (μ i) := ⟨by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hi i) (Filter.Eventually.of_forall (hp i))]
    exact ENNReal.ofReal_lt_top⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  have hi' : Integrable (fun x : ι → ℝ => ∏ i, f i (x i)) (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) := Integrable.fintype_prod (f := f) fun i => (hi i).restrict
  have he : (volume : Measure (ι → ℝ)).restrict (Set.pi Set.univ s) = Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hp i (x i)), integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal (hi i).restrict (Filter.Eventually.of_forall (hp i))]
  · exact fun i _ => integral_nonneg (hp i)

/-- The density `e^{-|w|²/2}`, without its constant. -/
private noncomputable def weight {X : Type*} [Fintype X] (w : X → ℝ) : ℝ := Real.exp (-(w ⬝ᵥ w) / 2)

private theorem weight_measurable {X : Type*} [Fintype X] : Measurable (weight : (X → ℝ) → ℝ) := by
  unfold weight dotProduct
  fun_prop

private theorem stdG_density (X : Type*) [Fintype X] : ∃ c : ℝ, 0 < c ∧ stdG X = (volume : Measure (X → ℝ)).withDensity (fun x => ENNReal.ofReal (c * weight x)) := by
  let a := (√(2 * Real.pi))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨a ^ Fintype.card X, pow_pos ha _, ?_⟩
  have hg : (fun _ : X => gaussianReal 0 1) = fun _ => volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    funext fun _ => gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [stdG, hg, pi_withDensity_real _ (fun _ => integrable_gaussianPDFReal _ _) (fun _ => gaussianPDFReal_nonneg _ _)]
  congr 1
  funext x
  congr 1
  have he (z : ℝ) : gaussianPDFReal 0 1 z = a * Real.exp (-(z ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    norm_num [a, mul_comm, div_eq_mul_inv]
  simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, weight, dotProduct, ← Finset.sum_div, ← Finset.sum_neg_distrib, pow_two]

/-- Integrals for the standard law are integrals with the weight `e^{-|w|²/2}`. -/
private theorem stdG_integral (X : Type*) [Fintype X] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (X → ℝ) → ℝ, (Integrable f (stdG X) ↔ Integrable fun w => f w * weight w) ∧ ∫ w, f w ∂stdG X = c * ∫ w, f w * weight w := by
  obtain ⟨c, hc, h⟩ := stdG_density X
  have hw (w : X → ℝ) : 0 ≤ c * weight w := mul_nonneg hc.le (Real.exp_pos _).le
  have hm : Measurable fun w : X → ℝ => ENNReal.ofReal (c * weight w) := (weight_measurable.const_mul c).ennreal_ofReal
  have ht : ∀ᵐ w : X → ℝ, ENNReal.ofReal (c * weight w) < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (f : (X → ℝ) → ℝ) : (fun w => (ENNReal.ofReal (c * weight w)).toReal • f w) = fun w => c * (f w * weight w) := by
    funext w
    rw [ENNReal.toReal_ofReal (hw w), smul_eq_mul]
    ring
  refine ⟨c, hc, fun f => ⟨?_, ?_⟩⟩
  · rw [h, integrable_withDensity_iff_integrable_smul' hm ht, he, integrable_const_mul_iff hc.ne'.isUnit]
  · rw [h, integral_withDensity_eq_integral_toReal_smul hm ht, he, integral_const_mul]

/-- **Integration by parts for the standard law.** -/
public theorem stdG_byParts {X : Type*} [Fintype X] (b : X → ℝ) (G : (X → ℝ) → ℝ) (hG : Differentiable ℝ G) (h₀ : Integrable G (stdG X)) (h₁ : Integrable (fun w => (b ⬝ᵥ w) * G w) (stdG X))
    (h₂ : Integrable (fun w => fderiv ℝ G w b) (stdG X)) : ∫ w, (b ⬝ᵥ w) * G w ∂stdG X = ∫ w, fderiv ℝ G w b ∂stdG X := by
  obtain ⟨c, hc, h⟩ := stdG_integral X
  have hd (w : X → ℝ) : HasFDerivAt weight (-(weight w) • ∑ x, w x • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)) w := by
    have hs : HasFDerivAt (fun w : X → ℝ => w ⬝ᵥ w) (∑ x, (w x • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ) + w x • ContinuousLinearMap.proj x)) w :=
      HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_apply x w).mul (hasFDerivAt_apply x w)
    refine ((hs.neg.mul_const (1 / 2)).exp.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    · ext v
      simp only [weight, Finset.sum_add_distrib, _root_.smul_apply, _root_.neg_apply, _root_.add_apply, Pi.neg_apply, smul_eq_mul]
      rw [show -(w ⬝ᵥ w) * (1 / 2) = -(w ⬝ᵥ w) / 2 by ring]
      ring
    · simp only [weight, Pi.neg_apply]
      congr 1
      ring
  have hv (w : X → ℝ) : fderiv ℝ weight w b = -((b ⬝ᵥ w) * weight w) := by
    rw [(hd w).fderiv]
    simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
    simp_rw [mul_comm (w _)]
    ring
  rw [(h _).2, (h _).2]
  congr 1
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b) (f := G) (g := weight) ((h _).1.1 h₂)
    (by simp only [hv]; exact ((h _).1.1 h₁).neg.congr (Filter.Eventually.of_forall fun w => by simp only [Pi.neg_apply]; ring)) ((h _).1.1 h₀) (fun w _ => hG w) (fun w _ => (hd w).differentiableAt)
  rw [← neg_eq_iff_eq_neg, ← integral_neg] at hp
  rw [← hp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [hv]
  ring

/-- **The shift of the standard law.** -/
public theorem stdG_shift {X : Type*} [Fintype X] (b : X → ℝ) (f : (X → ℝ) → ℝ) :
    ∫ w, f (w + b) ∂stdG X = ∫ w, f w * Real.exp (b ⬝ᵥ w - (b ⬝ᵥ b) / 2) ∂stdG X := by
  obtain ⟨c, hc, h⟩ := stdG_integral X
  rw [(h _).2, (h _).2, ← integral_add_right_eq_self (fun w => f w * Real.exp (b ⬝ᵥ w - (b ⬝ᵥ b) / 2) * weight w) b]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [weight, mul_assoc, ← Real.exp_add]
  congr 2
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w b]
  ring

end Phi44Eps.Proofs.GaussianParts
