module

public import Phi44Eps.Statements.Foundations.FndB.HeatBathIsing
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Moments.Variance

/-!
# The change of a Gaussian mean along a segment

`GaussianSegment.Stmt` (paper `paper/phi44eps.tex`, lines 9428–9437). The derivative of `w ↦ E[u(m + w S δ_x + ζ)]` is `E^w[(S∂u)(x)]`. By the mean value theorem the difference of the means at `±√b`
is `2√b E^w[(S∂u)(x)]` for some `|w| < √b`; so its square is at most `4b E^w[(S∂u)(x)²]`. The density at `w` is `e^{wζ(x) - w²S(x,x)/2}`, at most `e^{bS(x,x)/2}` times the sum of the densities at `±√b`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped MatrixOrder Topology ContDiff

namespace Phi44Eps.Proofs

open GaussianParts

/-- The formula of Cameron and Martin in the direction of a coordinate. -/
private theorem shift_single {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (x : X) (w : ℝ) {f : (X → ℝ) → ℝ} (hf : Measurable f) :
    ∫ z, f (w • (S *ᵥ Pi.single x 1) + z) ∂centredGaussian S = ∫ z, f z * Real.exp (w * z x - w ^ 2 * S x x / 2) ∂centredGaussian S := by
  have hR := (measurable_mulVec (CFC.sqrt S)).aemeasurable (μ := stdG X)
  have h₁ : Measurable fun z : X → ℝ => f (w • (S *ᵥ Pi.single x 1) + z) := hf.comp (measurable_const_add _)
  have h₂ : Measurable fun z : X → ℝ => f z * Real.exp (w * z x - w ^ 2 * S x x / 2) := by fun_prop
  rw [centredGaussian_eq_map, integral_map hR h₁.aestronglyMeasurable, integral_map hR h₂.aestronglyMeasurable]
  have h := stdG_shift (CFC.sqrt S *ᵥ (w • Pi.single x 1)) fun w => f (CFC.sqrt S *ᵥ w)
  have hq : (w • Pi.single x (1 : ℝ)) ⬝ᵥ (S *ᵥ (w • Pi.single x (1 : ℝ))) = w ^ 2 * S x x := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, single_one_dotProduct, mulVec_single_one, col_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp only [mulVec_add, sqrt_mulVec_sqrt hS, sqrt_dotProduct, hq] at h
  simp only [mulVec_smul, smul_dotProduct, single_one_dotProduct, smul_eq_mul, add_comm (CFC.sqrt S *ᵥ _) (w • _)] at h
  exact h

/-- The densities at `|w| ≤ r` are at most those at `± r`. -/
private theorem exp_segment_le {w r a : ℝ} (h₁ : -r ≤ w) (h₂ : w ≤ r) (t : ℝ) (ha : 0 ≤ a) :
    Real.exp (w * t - w ^ 2 * a / 2) ≤ Real.exp (r ^ 2 * a / 2) * (Real.exp (r * t - r ^ 2 * a / 2) + Real.exp (-r * t - (-r) ^ 2 * a / 2)) := by
  have h0 : 0 ≤ w ^ 2 * a / 2 := by positivity
  rw [mul_add, ← Real.exp_add, ← Real.exp_add, neg_sq, add_sub_cancel, add_sub_cancel]
  rcases le_total 0 t with ht | ht
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_right h₂ ht, h0]
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
    linarith only [mul_le_mul_of_nonpos_right h₁ ht, h0]

private theorem integrable_density {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (x : X) (w : ℝ) {g : (X → ℝ) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z => g z * Real.exp (w * z x - w ^ 2 * S x x / 2)) (centredGaussian S) := by
  refine Integrable.mono' ((integrable_exp_norm S |w|).const_mul (C * Real.exp (|w ^ 2 * S x x / 2|))) (by fun_prop) (Eventually.of_forall fun z => ?_)
  have h2 : w * z x ≤ |w| * ‖z‖ := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z x) (abs_nonneg _))
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_assoc, ← Real.exp_add]
  refine mul_le_mul (hC z) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((abs_nonneg _).trans (hC z))
  linarith only [neg_abs_le (w ^ 2 * S x x / 2), h2]

/-- The means at `|w| ≤ r` of a nonnegative function against those at `± r`. -/
private theorem mean_segment_le {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (x : X) {w r : ℝ} (h₁ : -r ≤ w) (h₂ : w ≤ r) {g : (X → ℝ) → ℝ}
    (hg : Measurable g) (hg₀ : ∀ z, 0 ≤ g z) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∫ z, g (w • (S *ᵥ Pi.single x 1) + z) ∂centredGaussian S ≤ Real.exp (r ^ 2 * S x x / 2) *
      (∫ z, g (r • (S *ᵥ Pi.single x 1) + z) ∂centredGaussian S + ∫ z, g (-r • (S *ᵥ Pi.single x 1) + z) ∂centredGaussian S) := by
  have hi (w : ℝ) := integrable_density S x w hg hC
  rw [shift_single hS x w hg, shift_single hS x r hg, shift_single hS x (-r) hg, ← integral_add (hi r) (hi (-r)), ← integral_const_mul]
  refine integral_mono (hi w) (((hi r).add (hi (-r))).const_mul _) fun z => ?_
  refine (mul_le_mul_of_nonneg_left (exp_segment_le h₁ h₂ (z x) hS.diag_nonneg) (hg₀ z)).trans_eq ?_
  ring

/-- The derivative of the mean along a line. -/
private theorem hasDerivAt_mean {X : Type*} [Fintype X] (μ : Measure (X → ℝ)) [IsProbabilityMeasure μ] {u : (X → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) {C C' : ℝ} (hC : ∀ η, ‖u η‖ ≤ C) (m s : X → ℝ)
    (hC' : ∀ η, ‖fderiv ℝ u η s‖ ≤ C') (w : ℝ) :
    HasDerivAt (fun w : ℝ => ∫ z, u (m + w • s + z) ∂μ) (∫ z, fderiv ℝ u (m + w • s + z) s ∂μ) w := by
  have hp (w : ℝ) : Continuous fun z : X → ℝ => m + w • s + z := continuous_const.add continuous_id
  have hD : Continuous fun η => fderiv ℝ u η s := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w z => u (m + w • s + z)) (F' := fun w z => fderiv ℝ u (m + w • s + z) s) (bound := fun _ => C') univ_mem
    (Eventually.of_forall fun w => (hu.continuous.comp (hp w)).aestronglyMeasurable) ?_ (hD.comp (hp w)).aestronglyMeasurable
    (Eventually.of_forall fun z w _ => hC' _) (integrable_const _) (Eventually.of_forall fun z w _ => ?_)).2
  · exact Integrable.of_bound (hu.continuous.comp (hp w)).aestronglyMeasurable C (Eventually.of_forall fun z => hC _)
  · have h1 : HasDerivAt (fun w : ℝ => m + w • s + z) s w := by
      simpa using (((hasDerivAt_id w).smul_const s).const_add m).add_const z
    exact ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt w h1

private theorem sq_mean_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
  have h1 := variance_nonneg f μ
  rw [variance_eq_sub (MemLp.of_bound hf C (Eventually.of_forall hC))] at h1
  exact sub_nonneg.1 h1

private theorem mulVec_gradient {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : Sᵀ = S) (u : (X → ℝ) → ℝ) (x : X) (η : X → ℝ) :
    (S *ᵥ spinGradient u η) x = fderiv ℝ u η (S *ᵥ Pi.single x 1) := by
  rw [← dotProduct_spinGradient, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_single_one]

/-- **The change of a Gaussian mean along a segment.** -/
public theorem gaussianSegment : GaussianSegment.Stmt := by
  intro X _ _ S m x b hS hb u
  have hsym : Sᵀ = S := isHermitian_iff_isSymm.mp hS.isHermitian
  have hu : ContDiff ℝ 1 u.1 := u.2.1.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := u.2.2.exists_bound_of_continuous hu.continuous
  obtain ⟨K, hK⟩ := (u.2.2.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv one_ne_zero)
  simp only [mulVec_gradient hsym]
  generalize hs : S *ᵥ Pi.single x 1 = s
  have hC' (η : X → ℝ) : ‖fderiv ℝ u.1 η s‖ ≤ K * ‖s‖ := ((fderiv ℝ u.1 η).le_opNorm s).trans (mul_le_mul_of_nonneg_right (hK η) (norm_nonneg _))
  have hD : Continuous fun η => fderiv ℝ u.1 η s := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd := hasDerivAt_mean (centredGaussian S) hu hC m s hC'
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  obtain ⟨w, hw, hmv⟩ := exists_hasDerivAt_eq_slope _ _ (show -√b < √b by linarith only [hsb]) (fun w _ => (hd w).continuousAt.continuousWithinAt) fun w _ => hd w
  have hdiff : ∫ z, u.1 (m + √b • s + z) ∂centredGaussian S - ∫ z, u.1 (m + -√b • s + z) ∂centredGaussian S =
      2 * √b * ∫ z, fderiv ℝ u.1 (m + w • s + z) s ∂centredGaussian S := by
    rw [hmv]
    field_simp
    ring
  have hcs := sq_mean_le (centredGaussian S) (f := fun z => fderiv ℝ u.1 (m + w • s + z) s) (hD.comp (continuous_const.add continuous_id)).aestronglyMeasurable fun z => hC' _
  have hcomp := mean_segment_le hS.posSemidef x hw.1.le hw.2.le (g := fun z => fderiv ℝ u.1 (m + z) s ^ 2) ((hD.comp (continuous_const.add continuous_id)).pow 2).measurable
    (fun z => sq_nonneg _) (C := (K * ‖s‖) ^ 2) fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC' _) 2
  simp only [hs, Real.sq_sqrt hb.le, ← add_assoc] at hcomp
  rw [hdiff, mul_pow, mul_pow, Real.sq_sqrt hb.le]
  refine (mul_le_mul_of_nonneg_left (hcs.trans hcomp) (by positivity)).trans_eq ?_
  ring

end Phi44Eps.Proofs
