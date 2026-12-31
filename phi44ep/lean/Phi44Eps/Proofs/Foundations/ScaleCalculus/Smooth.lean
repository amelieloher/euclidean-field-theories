module

public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Ito
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian means of measurable functions

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881). The law of `B w`, for a standard Gaussian vector `w`, depends only on `B Bᵀ`, and covariances add
(`integral_mean_mean`). For an invertible covariance the mean `∫ H(k + B w)` of a measurable function `H` is smooth in `k`, and its first two derivatives grow as slowly as `H`
(`smooth_mean`): with `ℓ = (B Bᵀ)⁻¹` the derivative is `∫ (ℓH)(k + Bw) - ℓ(k) ∫ H(k + Bw)`, a combination of means of the same kind.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix MatrixOrder Topology ContDiff

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

variable {X : Type*} [Fintype X]

/-! ### The law depends on the covariance only -/

private theorem stdG_char (a : X → ℝ) : ∫ w, Complex.exp (((∑ z, a z * w z : ℝ) : ℂ) * Complex.I) ∂stdG X = Complex.exp (-(((∑ z, a z * a z : ℝ) : ℂ)) / 2) := by
  have h (w : X → ℝ) : Complex.exp (((∑ z, a z * w z : ℝ) : ℂ) * Complex.I) = ∏ z, Complex.exp ((a z : ℂ) * (w z : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum, ← Finset.sum_mul]
    push_cast
    rfl
  simp only [h]
  rw [integral_fintype_prod_eq_prod (fun z (y : ℝ) => Complex.exp ((a z : ℂ) * (y : ℂ) * Complex.I))]
  have h1 (z : X) : ∫ y : ℝ, Complex.exp ((a z : ℂ) * (y : ℂ) * Complex.I) ∂gaussianReal 0 1 = Complex.exp (-((a z : ℂ) * (a z : ℂ)) / 2) := by
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    simp
    ring
  simp only [h1]
  rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  push_cast
  rfl

private theorem dual_mulVec [DecidableEq X] (L : StrongDual ℝ (X → ℝ)) (B : Matrix X X ℝ) (w : X → ℝ) :
    L (B *ᵥ w) = ∑ z, (Bᵀ *ᵥ fun x => L (Pi.single x 1)) z * w z := by
  have h (v : X → ℝ) : L v = ∑ x, v x * L (Pi.single x 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring

private theorem sum_sq_eq [DecidableEq X] (B : Matrix X X ℝ) (l : X → ℝ) : ∑ z, (Bᵀ *ᵥ l) z * (Bᵀ *ᵥ l) z = l ⬝ᵥ ((B * Bᵀ) *ᵥ l) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rfl

/-- The sum of independent Gaussian vectors with the covariances `B₁B₁ᵀ` and `B₂B₂ᵀ`. -/
private theorem map_add_eq [DecidableEq X] {B₁ B₂ C : Matrix X X ℝ} (h : B₁ * B₁ᵀ + B₂ * B₂ᵀ = C * Cᵀ) :
    ((stdG X).prod (stdG X)).map (fun p => B₁ *ᵥ p.1 + B₂ *ᵥ p.2) = (stdG X).map fun w => C *ᵥ w := by
  have m₁ : Measurable fun p : (X → ℝ) × (X → ℝ) => B₁ *ᵥ p.1 + B₂ *ᵥ p.2 := ((measurable_mulVec B₁).comp measurable_fst).add ((measurable_mulVec B₂).comp measurable_snd)
  have i1 : IsFiniteMeasure (((stdG X).prod (stdG X)).map fun p => B₁ *ᵥ p.1 + B₂ *ᵥ p.2) := inferInstance
  have i2 : IsFiniteMeasure ((stdG X).map fun w => C *ᵥ w) := inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : Continuous fun v : X → ℝ => Complex.exp ((L v : ℂ) * Complex.I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map m₁.aemeasurable hL.aestronglyMeasurable, integral_map (measurable_mulVec C).aemeasurable hL.aestronglyMeasurable]
  have e (p : (X → ℝ) × (X → ℝ)) : Complex.exp ((L (B₁ *ᵥ p.1 + B₂ *ᵥ p.2) : ℂ) * Complex.I) =
      Complex.exp ((L (B₁ *ᵥ p.1) : ℂ) * Complex.I) * Complex.exp ((L (B₂ *ᵥ p.2) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, map_add]
    push_cast
    rw [add_mul]
  simp only [e]
  rw [integral_prod_mul (fun w => Complex.exp ((L (B₁ *ᵥ w) : ℂ) * Complex.I)) fun w => Complex.exp ((L (B₂ *ᵥ w) : ℂ) * Complex.I)]
  simp only [dual_mulVec, stdG_char, sum_sq_eq, ← h, Matrix.add_mulVec, dotProduct_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Covariances add. -/
theorem integral_mean_mean [DecidableEq X] {B₁ B₂ C : Matrix X X ℝ} (h : B₁ * B₁ᵀ + B₂ * B₂ᵀ = C * Cᵀ) {f : (X → ℝ) → ℝ} (hf : Measurable f)
    (hi : Small (univ : Set Unit) fun _ => f) (k : X → ℝ) :
    ∫ w, ∫ w', f (k + B₁ *ᵥ w + B₂ *ᵥ w') ∂stdG X ∂stdG X = ∫ w, f (k + C *ᵥ w) ∂stdG X := by
  have m₁ : Measurable fun p : (X → ℝ) × (X → ℝ) => B₁ *ᵥ p.1 + B₂ *ᵥ p.2 := ((measurable_mulVec B₁).comp measurable_fst).add ((measurable_mulVec B₂).comp measurable_snd)
  have mf : Measurable fun v => f (k + v) := hf.comp (measurable_const_add k)
  obtain ⟨M, hM⟩ := MatBdd.const C
  have h1 : Integrable (fun v => f (k + v)) ((stdG X).map fun w => C *ᵥ w) :=
    (integrable_map_measure mf.aestronglyMeasurable (measurable_mulVec C).aemeasurable).2 (hi.integrable_shift (t := ()) hM (mem_univ _) hf k)
  rw [← map_add_eq h, integrable_map_measure mf.aestronglyMeasurable m₁.aemeasurable] at h1
  have h2 := integral_prod _ h1
  simp only [Function.comp_def, ← add_assoc] at h2
  rw [← h2]
  have h3 := integral_map (φ := fun p : (X → ℝ) × (X → ℝ) => B₁ *ᵥ p.1 + B₂ *ᵥ p.2) (μ := (stdG X).prod (stdG X)) m₁.aemeasurable mf.aestronglyMeasurable
  rw [map_add_eq h, integral_map (measurable_mulVec C).aemeasurable mf.aestronglyMeasurable] at h3
  simp only [← add_assoc] at h3
  exact h3.symm

/-- The law of `B w` is the centred Gaussian law with the covariance `B Bᵀ`. -/
theorem centredGaussian_eq_map_root [DecidableEq X] {B S : Matrix X X ℝ} (h : B * Bᵀ = S) : centredGaussian S = (stdG X).map fun w => B *ᵥ w := by
  have hS : S.PosSemidef := by
    rw [← h]
    simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have h1 : CFC.sqrt S * (CFC.sqrt S)ᵀ + (0 : Matrix X X ℝ) * (0 : Matrix X X ℝ)ᵀ = B * Bᵀ := by rw [sqrt_transpose, sqrt_mul_sqrt hS, h, zero_mul, add_zero]
  have h2 : CFC.sqrt S * (CFC.sqrt S)ᵀ + (0 : Matrix X X ℝ) * (0 : Matrix X X ℝ)ᵀ = CFC.sqrt S * (CFC.sqrt S)ᵀ := by rw [zero_mul, add_zero]
  rw [centredGaussian_eq_map, ← map_add_eq h1, map_add_eq h2]

/-! ### Smoothness -/

section Smooth

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The factor `(S⁻¹k)(x)`. -/
private noncomputable def slopeAt (S : Matrix X X ℝ) (x : X) (k : X → ℝ) : ℝ := (S⁻¹ *ᵥ k) x

private theorem slopeAt_eq (S : Matrix X X ℝ) (x : X) : slopeAt S x = fun k => form (S⁻¹ x) k := by
  funext k
  rw [form_apply]
  rfl

private theorem small_slopeAt (S : Matrix X X ℝ) (x : X) : Small (univ : Set Unit) fun _ => slopeAt S x := by
  have h : Small (univ : Set Unit) fun _ (k : X → ℝ) => ∑ y, S⁻¹ x y * k y := Small.sum _ fun y _ => (Small.const _).mul (Small.coord y)
  exact h

private theorem small_slopeAt_mul (S : Matrix X X ℝ) (x : X) {H : (X → ℝ) → ℝ} (sH : Small (univ : Set Unit) fun _ => H) :
    Small (univ : Set Unit) fun _ k => slopeAt S x k * H k := (small_slopeAt S x).mul sH

private theorem hasFDerivAt_mean_measurable {B : Matrix X X ℝ} (hB : (B * Bᵀ).PosDef) {H : (X → ℝ) → ℝ} (hH : Measurable H) (sH : Small (univ : Set Unit) fun _ => H) (k : X → ℝ) :
    HasFDerivAt (fun k => ∫ w, H (k + B *ᵥ w) ∂stdG X)
      (form fun x => ∫ w, slopeAt (B * Bᵀ) x (k + B *ᵥ w) * H (k + B *ᵥ w) ∂stdG X - slopeAt (B * Bᵀ) x k * ∫ w, H (k + B *ᵥ w) ∂stdG X) k := by
  set S := B * Bᵀ with hS
  obtain ⟨M, hM⟩ := MatBdd.const B
  have hl : centredGaussian S = (stdG X).map fun w => B *ᵥ w := centredGaussian_eq_map_root rfl
  have e (f : (X → ℝ) → ℝ) (hf : Measurable f) : ∫ z, f z ∂centredGaussian S = ∫ w, f (B *ᵥ w) ∂stdG X := by
    rw [hl, integral_map (measurable_mulVec B).aemeasurable hf.aestronglyMeasurable]
  have ms (x : X) : Measurable (slopeAt S x) := by
    rw [slopeAt_eq]
    exact (form _).continuous.measurable
  have hm (k : X → ℝ) : Measurable fun z => H (k + z) := hH.comp (measurable_const_add k)
  have h2 (k : X → ℝ) : MemLp (fun z => H (k + z)) 2 (centredGaussian S) := by
    rw [memLp_two_iff_integrable_sq (hm k).aestronglyMeasurable, hl, integrable_map_measure ((hm k).pow_const 2).aestronglyMeasurable (measurable_mulVec B).aemeasurable]
    exact (sH.pow 2).integrable_shift (t := ()) hM (mem_univ _) (hH.pow_const 2) k
  have h := gaussianShift X S H hB hH h2 k
  have hu : (fun k => ∫ z, H (k + z) ∂centredGaussian S) = fun k => ∫ w, H (k + B *ᵥ w) ∂stdG X := funext fun k => e _ (hm k)
  simp only [hu] at h
  refine (h 0).1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [← dotProduct_spinGradient, (h v).2.1, form_apply]
  have ml : Measurable fun z : X → ℝ => v ⬝ᵥ (S⁻¹ *ᵥ z) := (measurable_dotProduct v).comp (measurable_mulVec _)
  rw [e (fun z => v ⬝ᵥ (S⁻¹ *ᵥ z) * H (k + z)) (ml.mul (hm k))]
  have i0 : Integrable (fun w => H (k + B *ᵥ w)) (stdG X) := sH.integrable_shift (t := ()) hM (mem_univ _) hH k
  have i1 (x : X) : Integrable (fun w => slopeAt S x (k + B *ᵥ w) * H (k + B *ᵥ w)) (stdG X) :=
    ((small_slopeAt S x).mul sH).integrable_shift (t := ()) hM (mem_univ _) ((ms x).mul hH) k
  have e1 (x : X) : (∫ w, slopeAt S x (k + B *ᵥ w) * H (k + B *ᵥ w) ∂stdG X - slopeAt S x k * ∫ w, H (k + B *ᵥ w) ∂stdG X) * v x =
      ∫ w, (S⁻¹ *ᵥ (B *ᵥ w)) x * H (k + B *ᵥ w) * v x ∂stdG X := by
    rw [integral_mul_const, ← integral_const_mul, ← integral_sub (i1 x) (i0.const_mul _)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [slopeAt, Matrix.mulVec_add, Pi.add_apply]
    ring
  have i2 (x : X) : Integrable (fun w => (S⁻¹ *ᵥ (B *ᵥ w)) x * H (k + B *ᵥ w) * v x) (stdG X) := by
    refine (((i1 x).sub (i0.const_mul (slopeAt S x k))).mul_const (v x)).congr (ae_of_all _ fun w => ?_)
    simp only [slopeAt, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
    ring
  rw [Finset.sum_congr rfl fun x _ => e1 x, ← integral_finsetSum _ fun x _ => i2 x]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The derivative of the mean, as a combination of means. -/
private noncomputable def slopeMean (B : Matrix X X ℝ) (H : (X → ℝ) → ℝ) (x : X) (k : X → ℝ) : ℝ :=
  ∫ w, slopeAt (B * Bᵀ) x (k + B *ᵥ w) * H (k + B *ᵥ w) ∂stdG X - slopeAt (B * Bᵀ) x k * ∫ w, H (k + B *ᵥ w) ∂stdG X

private theorem contDiff_slopeAt (S : Matrix X X ℝ) (x : X) : ContDiff ℝ ∞ (slopeAt S x) := by
  rw [slopeAt_eq]
  exact (form (S⁻¹ x)).contDiff

private theorem contDiff_mean_nat {B : Matrix X X ℝ} (hB : (B * Bᵀ).PosDef) (n : ℕ) :
    ∀ H : (X → ℝ) → ℝ, Measurable H → Small (univ : Set Unit) (fun _ => H) → ContDiff ℝ n fun k => ∫ w, H (k + B *ᵥ w) ∂stdG X := by
  induction n with
  | zero => exact fun H hH sH => contDiff_zero.2 (continuous_iff_continuousAt.2 fun k => (hasFDerivAt_mean_measurable hB hH sH k).continuousAt)
  | succ n ih =>
    intro H hH sH
    push_cast
    rw [contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ?_, fun k => hasFDerivAt_mean_measurable hB hH sH k⟩
    have ms (x : X) : Measurable (slopeAt (B * Bᵀ) x) := (contDiff_slopeAt _ x).continuous.measurable
    unfold form
    exact ContDiff.sum fun x _ => ((ih _ ((ms x).mul hH) (small_slopeAt_mul _ x sH)).sub (((contDiff_slopeAt _ x).of_le (by exact_mod_cast le_top)).mul (ih H hH sH))).smul contDiff_const

/-- **The Gaussian mean of a measurable function is smooth**, and its first two derivatives belong to the class `Small`. -/
theorem smooth_mean {B : Matrix X X ℝ} (hB : (B * Bᵀ).PosDef) {H : (X → ℝ) → ℝ} (hH : Measurable H) (sH : Small (univ : Set Unit) fun _ => H) :
    ContDiff ℝ ∞ (fun k => ∫ w, H (k + B *ᵥ w) ∂stdG X) ∧ ∃ (G₁ : X → (X → ℝ) → ℝ) (G₂ : X → X → (X → ℝ) → ℝ),
      (∀ k, HasFDerivAt (fun k => ∫ w, H (k + B *ᵥ w) ∂stdG X) (form fun x => G₁ x k) k) ∧ (∀ x k, HasFDerivAt (G₁ x) (form fun y => G₂ x y k) k) ∧
      (∀ x y, Continuous (G₂ x y)) ∧ (∀ x, Small (univ : Set Unit) fun _ => G₁ x) ∧ ∀ x y, Small (univ : Set Unit) fun _ => G₂ x y := by
  have hc {H : (X → ℝ) → ℝ} (hH : Measurable H) (sH : Small (univ : Set Unit) fun _ => H) : ContDiff ℝ ∞ fun k => ∫ w, H (k + B *ᵥ w) ∂stdG X :=
    contDiff_infty.2 fun n => contDiff_mean_nat hB n H hH sH
  obtain ⟨M, hM⟩ := MatBdd.const B
  have ms (x : X) : Measurable (slopeAt (B * Bᵀ) x) := (contDiff_slopeAt _ x).continuous.measurable
  have sP {H : (X → ℝ) → ℝ} (sH : Small (univ : Set Unit) fun _ => H) : Small (univ : Set Unit) fun _ k => ∫ w, H (k + B *ᵥ w) ∂stdG X := sH.mean hM
  have s1 {H : (X → ℝ) → ℝ} (sH : Small (univ : Set Unit) fun _ => H) (x : X) : Small (univ : Set Unit) fun _ => slopeMean B H x :=
    (sP (small_slopeAt_mul (B * Bᵀ) x sH)).sub (small_slopeAt_mul (B * Bᵀ) x (sP sH))
  have c1 {H : (X → ℝ) → ℝ} (hH : Measurable H) (sH : Small (univ : Set Unit) fun _ => H) (x : X) : ContDiff ℝ ∞ (slopeMean B H x) :=
    (hc ((ms x).mul hH) (small_slopeAt_mul _ x sH)).sub ((contDiff_slopeAt _ x).mul (hc hH sH))
  refine ⟨hc hH sH, slopeMean B H, fun x y k => slopeMean B (fun k => slopeAt (B * Bᵀ) x k * H k) y k -
    (slopeAt (B * Bᵀ) x k * slopeMean B H y k + (∫ w, H (k + B *ᵥ w) ∂stdG X) * (B * Bᵀ)⁻¹ x y), fun k => hasFDerivAt_mean_measurable hB hH sH k, fun x k => ?_, fun x y => ?_, s1 sH, fun x y => ?_⟩
  · have h1 := hasFDerivAt_mean_measurable hB ((ms x).mul hH) (small_slopeAt_mul _ x sH) k
    have h2 : HasFDerivAt (slopeAt (B * Bᵀ) x) (form ((B * Bᵀ)⁻¹ x)) k := by
      rw [slopeAt_eq]
      exact (form _).hasFDerivAt
    refine (h1.sub (h2.mul (hasFDerivAt_mean_measurable hB hH sH k))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, form_apply, slopeMean, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  · exact ((c1 ((ms x).mul hH) (small_slopeAt_mul _ x sH) y).sub (((contDiff_slopeAt _ x).mul (c1 hH sH y)).add ((hc hH sH).mul contDiff_const))).continuous
  · exact (s1 (small_slopeAt_mul _ x sH) y).sub ((small_slopeAt_mul _ x (s1 sH y)).add ((sP sH).mul (Small.const _)))

end Smooth

end Phi44Eps.Proofs.Scale
