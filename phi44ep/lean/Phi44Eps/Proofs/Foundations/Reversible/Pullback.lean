module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith

/-!
# The change of variables `u = Bᵀ y`

The diffusion with the energy `U` and the mobility `Bᵀ B` is `u = Bᵀ y`, where `y` is the diffusion with the
energy `Ψ(y) = U(Bᵀ y)` and the mobility `1` on the Euclidean space `ℝ^X`: `∇Ψ(y) = B ∂U(Bᵀ y)`, so
`dy = -∇Ψ(y) dt + √2 dW` gives `du = -Bᵀ B ∂U(u) dt + √2 Bᵀ dW`. Here: `Ψ` is of class `C²`, its Hessian is
bounded below, `e^{-Ψ}` is integrable, and the law `e^{-U}` corresponds to the normalised law of `Ψ`.

Background for paper `paper/phi44eps.tex`, lines 5673, 6137, 7574, 8104.
-/

open MeasureTheory InnerProductSpace
open scoped Matrix Gradient ENNReal

namespace Phi44Eps.Proofs.Reversible

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The map `y ↦ Bᵀ y` from the Euclidean space to the fields. -/
@[expose] public noncomputable def pull (B : Matrix X X ℝ) : EuclideanSpace ℝ X →L[ℝ] (X → ℝ) :=
  (Matrix.toLin' Bᵀ).toContinuousLinearMap ∘L (PiLp.continuousLinearEquiv 2 ℝ fun _ : X => ℝ).toContinuousLinearMap

/-- The inverse map `φ ↦ (Bᵀ)⁻¹ φ`. -/
@[expose] public noncomputable def push (B : Matrix X X ℝ) : (X → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : X => ℝ).symm.toContinuousLinearMap ∘L (Matrix.toLin' (Bᵀ)⁻¹).toContinuousLinearMap

public theorem pull_apply (B : Matrix X X ℝ) (y : EuclideanSpace ℝ X) : pull B y = Bᵀ *ᵥ WithLp.ofLp y := rfl

public theorem push_apply (B : Matrix X X ℝ) (φ : X → ℝ) : push B φ = WithLp.toLp 2 ((Bᵀ)⁻¹ *ᵥ φ) := rfl

public theorem pull_push {B : Matrix X X ℝ} (hB : IsUnit B.det) (φ : X → ℝ) : pull B (push B φ) = φ := by
  rw [pull_apply, push_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose]),
    Matrix.one_mulVec]

public theorem push_transpose_mulVec {B : Matrix X X ℝ} (hB : IsUnit B.det) (v : X → ℝ) :
    push B (Bᵀ *ᵥ v) = WithLp.toLp 2 v := by
  rw [push_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
    Matrix.one_mulVec]

omit [DecidableEq X] in
private theorem inner_toLp (v : X → ℝ) (y : EuclideanSpace ℝ X) : ⟪WithLp.toLp 2 v, y⟫_ℝ = v ⬝ᵥ WithLp.ofLp y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem fderiv_eq_dotProduct (U : (X → ℝ) → ℝ) (φ v : X → ℝ) : fderiv ℝ U φ v = spinGradient U φ ⬝ᵥ v := by
  have hv : (∑ x : X, v x • Pi.single x (1 : ℝ)) = v := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, spinGradient]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The gradient of `U(Bᵀ y)` is `B ∂U(Bᵀ y)`. -/
public theorem gradient_pull (B : Matrix X X ℝ) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) :
    ∇ (fun y => U (pull B y)) = fun y => WithLp.toLp 2 (B *ᵥ spinGradient U (pull B y)) := by
  funext y
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  have h := ((hU.differentiable (by norm_num)) (pull B y)).hasFDerivAt.comp y (pull B).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [toDual_apply_apply, inner_toLp]
  change fderiv ℝ U (pull B y) (pull B v) = _
  rw [fderiv_eq_dotProduct, pull_apply B v, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

public theorem contDiff_pull (B : Matrix X X ℝ) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 2 fun y => U (pull B y) := hU.comp (pull B).contDiff

private theorem spinGradient_contDiff {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) : ContDiff ℝ 1 (spinGradient U) :=
  contDiff_pi.mpr fun _ => (hU.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)

private theorem fderiv_spinGradient {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (φ d : X → ℝ) :
    fderiv ℝ (spinGradient U) φ d = (spinHessian U φ)ᵀ *ᵥ d := by
  funext y
  have hy := fderiv_eq_dotProduct (fun ψ => spinGradient U ψ y) φ d
  have h : fderiv ℝ (spinGradient U) φ d y = fderiv ℝ (fun ψ => spinGradient U ψ y) φ d := by
    have h1 := ((spinGradient_contDiff hU).differentiable one_ne_zero φ).hasFDerivAt
    have h2 := (hasFDerivAt_pi'.1 h1 y).fderiv
    rw [h2]
    rfl
  rw [h, hy]
  rfl

/-- The Hessian of `U(Bᵀ y)` is bounded below. -/
public theorem exists_hess_pull (B : Matrix X X ℝ) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hK : ∃ K : ℝ, HessianBoundedBelow (-K • (1 : Matrix X X ℝ)) U) :
    ∃ K : ℝ, ∀ y v : EuclideanSpace ℝ X, -K * ‖v‖ ^ 2 ≤ ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ := by
  obtain ⟨K, hK⟩ := hK
  let T : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ X :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : X => ℝ).symm.toContinuousLinearMap ∘L pull B
  refine ⟨max K 0 * ‖T‖ ^ 2, fun y v => ?_⟩
  let L : (X → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : X => ℝ).symm.toContinuousLinearMap ∘L (Matrix.toLin' B).toContinuousLinearMap
  let d := pull B v
  have hder : HasFDerivAt (fun y => WithLp.toLp 2 (B *ᵥ spinGradient U (pull B y)))
      (L ∘L (fderiv ℝ (spinGradient U) (pull B y) ∘L pull B)) y :=
    L.hasFDerivAt.comp y
      ((((spinGradient_contDiff hU).differentiable one_ne_zero) (pull B y)).hasFDerivAt.comp y (pull B).hasFDerivAt)
  have he : ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ = d ⬝ᵥ (spinHessian U (pull B y) *ᵥ d) := by
    rw [Energy.hess, gradient_pull B hU, hder.fderiv]
    change ⟪v, WithLp.toLp 2 (B *ᵥ fderiv ℝ (spinGradient U) (pull B y) d)⟫_ℝ = _
    rw [fderiv_spinGradient hU, real_inner_comm, inner_toLp, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    change d ⬝ᵥ _ = _
    rw [Matrix.dotProduct_transpose_mulVec]
  have h := (hK (pull B y)).dotProduct_mulVec_nonneg d
  change 0 ≤ d ⬝ᵥ ((spinHessian U (pull B y) - (-K • (1 : Matrix X X ℝ))) *ᵥ d) at h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    neg_mul, sub_neg_eq_add] at h
  have hd : d ⬝ᵥ d = ‖T v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (inner_toLp d (T v)).symm
  have hT : ‖T v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2
  have h1 : K * ‖T v‖ ^ 2 ≤ max K 0 * (‖T‖ ^ 2 * ‖v‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hT (le_max_right _ _))
  rw [he, neg_mul, mul_assoc]
  rw [hd] at h
  linarith only [h, h1]

/-- The law `e^{-U}` corresponds to the normalised law of `U(Bᵀ y)`, whose density is integrable. -/
public theorem gibbs_pull {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hp : IsProbabilityMeasure (gibbsMeasure U)) :
    Integrable (fun y => Real.exp (-U (pull B y))) ∧
      (gibbsMeasure U).map (push B) = Energy.gibbs fun y => U (pull B y) := by
  let F : EuclideanSpace ℝ X → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-U (pull B y)))
  have hc : Continuous fun y => Real.exp (-U (pull B y)) :=
    Real.continuous_exp.comp (hU.continuous.comp (pull B).continuous).neg
  have hF : Measurable F := hc.measurable.ennreal_ofReal
  have hpm : Measurable (push B) := (push B).continuous.measurable
  have hdet : ((Bᵀ)⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv']
    exact inv_ne_zero hB.ne_zero
  let c : ℝ≥0∞ := ENNReal.ofReal |((Bᵀ)⁻¹).det⁻¹|
  have hc0 : c ≠ 0 := by
    simpa only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos] using inv_ne_zero hdet
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol : (volume : Measure (X → ℝ)).map (push B) = c • volume := by
    have h1 : (push B : (X → ℝ) → EuclideanSpace ℝ X) = WithLp.toLp 2 ∘ Matrix.toLin' (Bᵀ)⁻¹ := rfl
    rw [h1, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable
      (Matrix.toLin' (Bᵀ)⁻¹).continuous_of_finiteDimensional.measurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Measure.map_smul,
      (PiLp.volume_preserving_toLp X).map_eq]
    exact (PiLp.continuous_toLp 2 _).measurable.aemeasurable
  have hmap (A : Set (EuclideanSpace ℝ X)) (hA : MeasurableSet A) :
      (gibbsMeasure U).map (push B) A = c * ∫⁻ y in A, F y := by
    rw [Measure.map_apply hpm hA, gibbsMeasure, withDensity_apply _ (hpm hA)]
    have h : ∀ φ : X → ℝ, ENNReal.ofReal (Real.exp (-U φ)) = F (push B φ) := fun φ => by
      simp only [F, pull_push hB]
    simp_rw [h]
    rw [← setLIntegral_map hA hF hpm, hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hone : c * ∫⁻ y, F y = 1 := by
    have h := hmap Set.univ MeasurableSet.univ
    rw [Measure.map_apply hpm MeasurableSet.univ, Set.preimage_univ, measure_univ, Measure.restrict_univ] at h
    exact h.symm
  have hlt : ∫⁻ y, F y ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top hc0] at hone
    exact ENNReal.top_ne_one hone
  have hint : Integrable fun y => Real.exp (-U (pull B y)) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact lt_top_iff_ne_top.2 hlt
  refine ⟨hint, Measure.ext fun A hA => ?_⟩
  have hZ : ENNReal.ofReal (∫ y, Real.exp (-U (pull B y))) = ∫⁻ y, F y :=
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => (Real.exp_pos _).le)
  have hZpos : 0 < ∫ y, Real.exp (-U (pull B y)) := integral_exp_pos hint
  have hci : (∫⁻ y, F y)⁻¹ = c := (ENNReal.eq_inv_of_mul_eq_one_left hone).symm
  rw [hmap A hA, Energy.gibbs, tilted_apply' _ _ hA]
  simp_rw [ENNReal.ofReal_div_of_pos hZpos, hZ, div_eq_mul_inv, hci]
  rw [lintegral_mul_const _ hF, mul_comm]

end Phi44Eps.Proofs.Reversible
