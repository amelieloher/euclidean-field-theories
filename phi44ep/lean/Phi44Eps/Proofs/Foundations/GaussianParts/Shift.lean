module

public import Phi44Eps.Statements.Foundations.FndB.GaussianFields
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order

/-!
# The derivative of a Gaussian mean in the shift

`GaussianShift.Stmt` (paper `paper/phi44eps.tex`, line 8688). The law of `ζ + S c` has the density `e^{⟨c,z⟩ - ⟨c,S c⟩/2}` with respect to the law of `ζ`. With `c = S⁻¹ v` the mean `u(k + v)` is
`e^{-⟨v,S⁻¹v⟩/2} ∫ Φ(k + z) e^{⟨v,S⁻¹z⟩}`; here only the exponential depends on `v`, and `Φ(k + ·)` is square integrable, so that one differentiates under the integral. The bound is the inequality of
Cauchy and Schwarz, with `E[⟨v,S⁻¹ζ⟩²] = ⟨v,S⁻¹v⟩`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped MatrixOrder Topology

namespace Phi44Eps.Proofs

open GaussianParts

/-- The formula of Cameron and Martin for a centred Gaussian field; `S` may be singular. -/
private theorem shift_formula {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (c : X → ℝ) {f : (X → ℝ) → ℝ} (hf : Measurable f) :
    ∫ z, f (z + S *ᵥ c) ∂centredGaussian S = ∫ z, f z * Real.exp (c ⬝ᵥ z - (c ⬝ᵥ (S *ᵥ c)) / 2) ∂centredGaussian S := by
  have hR := (measurable_mulVec (CFC.sqrt S)).aemeasurable (μ := stdG X)
  have h₁ : Measurable fun z : X → ℝ => f (z + S *ᵥ c) := hf.comp (measurable_id.add_const _)
  have h₂ : Measurable fun z : X → ℝ => f z * Real.exp (c ⬝ᵥ z - (c ⬝ᵥ (S *ᵥ c)) / 2) := hf.mul ((measurable_dotProduct c).sub_const _).exp
  rw [centredGaussian_eq_map, integral_map hR h₁.aestronglyMeasurable, integral_map hR h₂.aestronglyMeasurable]
  have h := stdG_shift (CFC.sqrt S *ᵥ c) fun w => f (CFC.sqrt S *ᵥ w)
  simp only [mulVec_add, sqrt_mulVec_sqrt hS, sqrt_dotProduct] at h
  exact h

private theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := discrim_le_zero (a := ∫ x, f x ^ 2 ∂μ) (b := 2 * ∫ x, f x * g x ∂μ) (c := ∫ x, g x ^ 2 ∂μ) fun t => by
    have h₁ : Integrable (fun x => t * t * f x ^ 2) μ := hf.integrable_sq.const_mul _
    have h₂ : Integrable (fun x => 2 * t * (f x * g x)) μ := (hf.integrable_mul hg).const_mul _
    have h₃ : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ := h₁.add h₂
    have he : ∫ x, (t * f x + g x) ^ 2 ∂μ = t * t * (∫ x, f x ^ 2 ∂μ) + 2 * t * (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂, ← integral_add h₃ hg.integrable_sq]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hp : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    linarith
  rw [discrim] at h
  linarith

/-- `E[⟨a,ζ⟩²] = ⟨a, S a⟩`. -/
private theorem integral_dotProduct_sq {X : Type} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (a : X → ℝ) : ∫ z, (a ⬝ᵥ z) ^ 2 ∂centredGaussian S = a ⬝ᵥ (S *ᵥ a) := by
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, a x • ContinuousLinearMap.proj x
  have hL : (L : (X → ℝ) → ℝ) = fun z => a ⬝ᵥ z := by
    funext z
    simp [L, dotProduct]
  have hd (z : X → ℝ) : (S *ᵥ a) ⬝ᵥ spinGradient (fun z => a ⬝ᵥ z) z = a ⬝ᵥ (S *ᵥ a) := by
    rw [dotProduct_spinGradient, ← hL, L.fderiv, hL]
  have h := (gaussianByParts X S a (fun z => a ⬝ᵥ z) hS (hL ▸ L.contDiff) (memLp_dotProduct S a) (by simp only [hd]; exact memLp_const _)).2
  simp only [hd, integral_const, probReal_univ, one_smul] at h
  simpa only [sq] using h

/-- Differentiation under the integral at the shift `0`, for `E[g(ζ) e^{⟨v,Tζ⟩}]`. -/
private theorem hasFDerivAt_exp_mean {X : Type*} [Fintype X] [DecidableEq X] (S T : Matrix X X ℝ) {g : (X → ℝ) → ℝ} (hg : Measurable g) (hg₂ : MemLp g 2 (centredGaussian S)) :
    ∃ W' : (X → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun v : X → ℝ => ∫ z, g z * Real.exp (v ⬝ᵥ (T *ᵥ z)) ∂centredGaussian S) W' 0 ∧ ∀ v, W' v = ∫ z, (v ⬝ᵥ (T *ᵥ z)) * g z ∂centredGaussian S := by
  let L : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ :=
    ∑ x, ((ContinuousLinearMap.proj x).comp (Matrix.toLin' T).toContinuousLinearMap).smulRight (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)
  have hL (z v : X → ℝ) : L z v = v ⬝ᵥ (T *ᵥ z) := by
    simp [L, dotProduct, mul_comm]
  have hb (z v : X → ℝ) (hv : v ∈ Metric.ball (0 : X → ℝ) 1) : ‖(g z * Real.exp (v ⬝ᵥ (T *ᵥ z))) • L z‖ ≤ |g z| * Real.exp ((2 * ‖L‖) * ‖z‖) := by
    have h₁ : ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
    have h₂ : v ⬝ᵥ (T *ᵥ z) ≤ ‖L‖ * ‖z‖ := by
      rw [← hL]
      refine (le_abs_self _).trans (((L z).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans h₁))
      exact (mem_ball_zero_iff.1 hv).le
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_assoc, two_mul, add_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 h₂) (h₁.trans ?_) (norm_nonneg _) (Real.exp_pos _).le) (abs_nonneg _)
    linarith [Real.add_one_le_exp (‖L‖ * ‖z‖)]
  have hB : Integrable (fun z => |g z| * Real.exp ((2 * ‖L‖) * ‖z‖)) (centredGaussian S) :=
    hg₂.abs.integrable_mul (memLp_two_of_exp_bound S (by fun_prop) 1 (2 * ‖L‖) fun z => by rw [Real.abs_exp, one_mul])
  have hm (v : X → ℝ) : AEStronglyMeasurable (fun z => g z * Real.exp (v ⬝ᵥ (T *ᵥ z))) (centredGaussian S) :=
    (hg.mul ((measurable_dotProduct v).comp (measurable_mulVec T)).exp).aestronglyMeasurable
  have hm' (v : X → ℝ) : AEStronglyMeasurable (fun z => (g z * Real.exp (v ⬝ᵥ (T *ᵥ z))) • L z) (centredGaussian S) :=
    (hm v).smul L.continuous.aestronglyMeasurable
  have h0 : (0 : X → ℝ) ∈ Metric.ball (0 : X → ℝ) 1 := Metric.mem_ball_self one_pos
  have hi : Integrable (fun z => (g z * Real.exp ((0 : X → ℝ) ⬝ᵥ (T *ᵥ z))) • L z) (centredGaussian S) := hB.mono' (hm' 0) (Eventually.of_forall fun z => hb z 0 h0)
  refine ⟨_, hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun v z => (g z * Real.exp (v ⬝ᵥ (T *ᵥ z))) • L z) (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall hm) ?_ (hm' 0)
    (Eventually.of_forall fun z v hv => hb z v hv) hB (Eventually.of_forall fun z v _ => ?_), fun v => ?_⟩
  · simpa only [zero_dotProduct, Real.exp_zero, mul_one] using hg₂.integrable one_le_two
  · simp only [← hL]
    rw [mul_smul]
    exact (L z).hasFDerivAt.exp.const_mul (g z)
  · rw [ContinuousLinearMap.integral_apply hi]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [_root_.smul_apply, hL, zero_dotProduct, Real.exp_zero, mul_one, smul_eq_mul]
    ring

/-- **The derivative of a Gaussian mean in the shift.** -/
public theorem gaussianShift : GaussianShift.Stmt := by
  intro X _ _ S Φ hS hΦ hΦ₂ u k v
  have hdet : IsUnit S.det := hS.det_pos.ne'.isUnit
  have hT : S⁻¹ᵀ = S⁻¹ := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian.inv
  have hSS (v : X → ℝ) : S *ᵥ (S⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hsymm (v z : X → ℝ) : (S⁻¹ *ᵥ v) ⬝ᵥ z = v ⬝ᵥ (S⁻¹ *ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT]
  have hg : Measurable fun z => Φ (k + z) := hΦ.comp (measurable_const_add k)
  obtain ⟨W', hW, hW'⟩ := hasFDerivAt_exp_mean S S⁻¹ hg (hΦ₂ k)
  let q : (X → ℝ) → ℝ := fun v => Real.exp (-(v ⬝ᵥ (S⁻¹ *ᵥ v)) / 2)
  have hu : (fun v => u (k + v)) = fun v => q v * ∫ z, Φ (k + z) * Real.exp (v ⬝ᵥ (S⁻¹ *ᵥ z)) ∂centredGaussian S := by
    funext v
    have h := shift_formula hS.posSemidef (S⁻¹ *ᵥ v) hg
    simp only [hSS, hsymm] at h
    rw [← integral_const_mul]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (h.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)))
    · simp only [add_assoc, add_comm v z]
    · simp only [q, sub_eq_add_neg, Real.exp_add, neg_div]
      ring
  have hq : HasFDerivAt q (0 : (X → ℝ) →L[ℝ] ℝ) 0 := by
    have hd : DifferentiableAt ℝ q 0 := by
      simp only [q, dotProduct, mulVec]
      fun_prop
    have hmax : IsLocalMax q 0 := Eventually.of_forall fun v => by
      have hp : 0 ≤ v ⬝ᵥ (S⁻¹ *ᵥ v) := by simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg v
      simp only [q, zero_dotProduct, neg_zero, zero_div]
      exact Real.exp_le_exp.2 (by linarith)
    rw [← hmax.fderiv_eq_zero]
    exact hd.hasFDerivAt
  have hq0 : q 0 = 1 := by simp [q]
  have hd : HasFDerivAt u W' k := by
    have h := hq.mul hW
    rw [hq0, one_smul, smul_zero, add_zero] at h
    have h' : HasFDerivAt (fun v => u (k + v)) W' 0 := by
      rw [hu]
      exact h
    have h'' := (hasFDerivAt_comp_add_left (f := u) (x := 0) k).1 h'
    rwa [add_zero] at h''
  have he : v ⬝ᵥ spinGradient u k = ∫ z, (v ⬝ᵥ (S⁻¹ *ᵥ z)) * Φ (k + z) ∂centredGaussian S := by
    rw [dotProduct_spinGradient, hd.fderiv, hW']
  refine ⟨hd.differentiableAt, he, ?_⟩
  have hl : MemLp (fun z => v ⬝ᵥ (S⁻¹ *ᵥ z)) 2 (centredGaussian S) := by
    simpa only [hsymm] using memLp_dotProduct S (S⁻¹ *ᵥ v)
  have hv : ∫ z, (v ⬝ᵥ (S⁻¹ *ᵥ z)) ^ 2 ∂centredGaussian S = v ⬝ᵥ (S⁻¹ *ᵥ v) := by
    have h := integral_dotProduct_sq hS.posSemidef (S⁻¹ *ᵥ v)
    simpa only [hsymm, hSS] using h
  rw [he, ← hv]
  exact sq_integral_mul_le hl (hΦ₂ k)

end Phi44Eps.Proofs
