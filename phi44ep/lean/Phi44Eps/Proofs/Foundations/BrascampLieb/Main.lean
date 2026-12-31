module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
import Phi44Eps.Proofs.Foundations.BrascampLieb.Energy
import Phi44Eps.Proofs.Foundations.BrascampLieb.Moments
import Phi44Eps.Proofs.Foundations.BrascampLieb.Range
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.WeakGradient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inequality of Brascamp and Lieb

`BrascampLieb.Stmt` (`paper/phi44eps.tex`, lines 5867, 6507–6510). Let `L = ∂*∂` be the generator in the law `e^{-U}`, with `∂²U ≥ M > 0`. For a test function `q`, the integrated identity of Bochner gives
`∫ ⟨∂q, M ∂q⟩ ≤ ∫ (L q)²`, and `∫ F L q = ∫ ⟨V, ∂q⟩` for every `F` in the form domain with the gradient `V`. So
`2 ∫ F L q - ∫ (L q)² ≤ ∫ (2 ⟨V, ∂q⟩ - ⟨∂q, M ∂q⟩) ≤ ∫ ⟨V, M⁻¹ V⟩`.
The functions `L q` are dense in the functions of mean zero (`scalarRange_approximation`); along a sequence with the limit `F - E F` the left side converges to the variance.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ContDiff Topology Matrix

namespace Phi44Eps.Proofs

namespace BrascampLieb

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The inequality of Young for the quadratic forms of `M` and `M⁻¹`. -/
private theorem young {M : Matrix X X ℝ} (hM : M.PosDef) (g v : X → ℝ) : 2 * (g ⬝ᵥ v) - v ⬝ᵥ (M *ᵥ v) ≤ g ⬝ᵥ (M⁻¹ *ᵥ g) := by
  let w := M⁻¹ *ᵥ g
  have hw : M *ᵥ w = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit), Matrix.one_mulVec]
  have hs : Mᵀ = M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hc : w ⬝ᵥ (M *ᵥ v) = g ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, hw]
  have h := hM.posSemidef.dotProduct_mulVec_nonneg (v - w)
  rw [star_trivial, Matrix.mulVec_sub, hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hc, dotProduct_comm v g, dotProduct_comm w g] at h
  change _ ≤ g ⬝ᵥ w
  linarith only [h]

private theorem quad_le_hessianEnergy {M : Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hH : HessianBoundedBelow M U) (φ v : X → ℝ) : v ⬝ᵥ (M *ᵥ v) ≤ hessianEnergy U φ v := by
  have h := (hH φ).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
  refine h.trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc]
  rfl

private theorem exists_hessianGE {M : Matrix X X ℝ} (hM : M.PosDef) {U : (X → ℝ) → ℝ} (hH : HessianBoundedBelow M U) : ∃ c : ℝ, 0 < c ∧ HessianGE c U := by
  obtain ⟨c, hc, h⟩ := Forced.quad_coercive hM
  refine ⟨c / (Fintype.card X + 1), by positivity, fun φ v => le_trans ?_ ((h v).trans (quad_le_hessianEnergy hH φ v))⟩
  have hs : ∑ x, v x ^ 2 ≤ (Fintype.card X + 1) * ‖v‖ ^ 2 := by
    have h₁ : ∑ x, v x ^ 2 ≤ ∑ _x : X, ‖v‖ ^ 2 := Finset.sum_le_sum fun x _ => by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v x) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁
    linarith only [h₁, sq_nonneg ‖v‖]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hc.le]

variable {U : (X → ℝ) → ℝ} [IsProbabilityMeasure (gibbsMeasure U)]

/-- Integration by parts in the form domain: `∫ F L q = ∫ ⟨V, ∂q⟩`. -/
private theorem integral_mul_scalar (hU : ContDiff ℝ 2 U) {F : Lp ℝ 2 (gibbsMeasure U)} {V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)} (h : InFormDomain (gibbsMeasure U) F V)
    {q : (X → ℝ) → ℝ} (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    ∫ φ, F φ * scalarOperator U q φ ∂gibbsMeasure U = ∫ φ, (V φ).ofLp ⬝ᵥ spinGradient q φ ∂gibbsMeasure U := by
  have hL := scalar_memLp hU hq hqc
  obtain ⟨-, hG, -⟩ := FormDomain.hasFormGradient_testFunction (μ := gibbsMeasure U) ⟨q, hq, hqc⟩
  let w : GraphSpace (gibbsMeasure U) := WithLp.toLp 2 (hL.toLp _, -hG.toLp _)
  have e (p : GraphSpace (gibbsMeasure U)) : inner ℝ w p =
      (∫ φ, p.fst φ * scalarOperator U q φ ∂gibbsMeasure U) - ∫ φ, (p.snd φ).ofLp ⬝ᵥ spinGradient q φ ∂gibbsMeasure U := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ (hL.toLp _) p.fst + inner ℝ (-hG.toLp _) p.snd = _
    rw [inner_neg_left, ← sub_eq_add_neg, L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hL.coeFn_toLp] with φ hφ
      rw [hφ, Real.inner_apply, mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp] with φ hφ
      rw [hφ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
  have hle : formGraph (1 : Matrix X X ℝ) (gibbsMeasure U) 1 ≤ (Submodule.span ℝ {w})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_orthogonal _)
    rintro p ⟨f, hf₁, hf₂⟩
    refine (Submodule.mem_orthogonal_singleton_iff_inner_right).2 ?_
    have hf : ContDiff ℝ 1 f.1 := f.2.1.of_le (by simp)
    have h₁ : ∫ φ, p.fst φ * scalarOperator U q φ ∂gibbsMeasure U = ∫ φ, f.1 φ * scalarOperator U q φ ∂gibbsMeasure U :=
      integral_congr_ae (hf₁.mono fun φ hφ => by simp only [hφ])
    have h₂ : ∫ φ, (p.snd φ).ofLp ⬝ᵥ spinGradient q φ ∂gibbsMeasure U = ∫ φ, spinGradient f.1 φ ⬝ᵥ spinGradient q φ ∂gibbsMeasure U :=
      integral_congr_ae (hf₂.mono fun φ hφ => by simp only [hφ, Real.sqrt_one, inv_one, one_smul, Matrix.one_mulVec])
    have hi (i : X) : Integrable (fun φ => sitePartial i f.1 φ * sitePartial i q φ) (gibbsMeasure U) := (partial_memLp f.2.1 f.2.2 i).integrable_mul (partial_memLp hq hqc i)
    rw [e, h₁, h₂, scalar_integral (hU.of_le (by norm_num)) (hf.differentiable one_ne_zero) hq hqc (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2)
      (continuous_partial_locallyBounded hf), sub_eq_zero]
    exact (integral_finsetSum _ fun i _ => hi i).symm
  have h0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hle h)
  rw [e] at h0
  exact sub_eq_zero.1 h0

omit [DecidableEq X] [IsProbabilityMeasure (gibbsMeasure U)] in
private theorem integrable_quad (A : Matrix X X ℝ) {V W : (X → ℝ) → EuclideanSpace ℝ X} (hV : MemLp V 2 (gibbsMeasure U)) (hW : MemLp W 2 (gibbsMeasure U)) :
    Integrable (fun φ => (V φ).ofLp ⬝ᵥ (A *ᵥ (W φ).ofLp)) (gibbsMeasure U) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact (FormDomain.memLp_component hV i).integrable_mul ((FormDomain.memLp_component hW j).const_mul (A i j))

/-- `2 ∫ F L q - ∫ (L q)² ≤ ∫ ⟨V, M⁻¹ V⟩`. -/
private theorem dual_bound {M : Matrix X X ℝ} (hM : M.PosDef) (hU : ContDiff ℝ 2 U) (hH : HessianBoundedBelow M U) {F : Lp ℝ 2 (gibbsMeasure U)}
    {V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)} (h : InFormDomain (gibbsMeasure U) F V) {q : (X → ℝ) → ℝ} (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    2 * (∫ φ, F φ * scalarOperator U q φ ∂gibbsMeasure U) - ∫ φ, scalarOperator U q φ ^ 2 ∂gibbsMeasure U ≤ ∫ φ, (V φ).ofLp ⬝ᵥ (M⁻¹ *ᵥ (V φ).ofLp) ∂gibbsMeasure U := by
  obtain ⟨-, hG, -⟩ := FormDomain.hasFormGradient_testFunction (μ := gibbsMeasure U) ⟨q, hq, hqc⟩
  have hi : Integrable (fun φ => (V φ).ofLp ⬝ᵥ spinGradient q φ) (gibbsMeasure U) := by
    have hi := integrable_quad 1 (Lp.memLp V) hG
    simp only [Matrix.one_mulVec] at hi
    exact hi
  have hE := hessianEnergy_integrable hU hq hqc
  rw [integral_mul_scalar hU h hq hqc]
  refine (sub_le_sub_left (hessianEnergy_le_scalar_sq hU hq hqc) _).trans ?_
  rw [← integral_const_mul, ← integral_sub (hi.const_mul 2) hE]
  exact integral_mono ((hi.const_mul 2).sub hE) (integrable_quad M⁻¹ (Lp.memLp V) (Lp.memLp V)) fun φ =>
    (sub_le_sub_left (quad_le_hessianEnergy hH φ _) _).trans (young hM (V φ).ofLp (spinGradient q φ))

/-- The functions `L q` have mean zero. -/
private theorem integral_scalar_eq_zero (hU : ContDiff ℝ 2 U) {q : (X → ℝ) → ℝ} (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    ∫ φ, scalarOperator U q φ ∂gibbsMeasure U = 0 := by
  have h := scalar_integral (f := fun _ => 1) (hU.of_le (by norm_num)) (differentiable_const _) hq hqc (memLp_const _)
    (continuous_partial_locallyBounded contDiff_const)
  simpa [sitePartial] using h

private theorem variance_le {M : Matrix X X ℝ} (hM : M.PosDef) (hU : ContDiff ℝ 2 U) (hH : HessianBoundedBelow M U) {F : Lp ℝ 2 (gibbsMeasure U)}
    {V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)} (h : InFormDomain (gibbsMeasure U) F V) :
    Var[F; gibbsMeasure U] ≤ ∫ φ, (V φ).ofLp ⬝ᵥ (M⁻¹ *ᵥ (V φ).ofLp) ∂gibbsMeasure U := by
  have hF := Lp.memLp F
  let m := ∫ φ, F φ ∂gibbsMeasure U
  have hG : MemLp (fun φ => F φ - m) 2 (gibbsMeasure U) := hF.sub (memLp_const m)
  have hmean : ∫ φ, (F φ - m) ∂gibbsMeasure U = 0 := by
    rw [integral_sub (hF.integrable (by norm_num)) (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨q, hq, hqc, hlim⟩ := scalarRange_approximation hU hG hmean
  have hl := ((tendsto_const_nhds (x := hG.toLp _)).inner (𝕜 := ℝ) hlim).const_mul 2 |>.sub (hlim.inner (𝕜 := ℝ) hlim)
  rw [two_mul, add_sub_cancel_right, l2_inner_eq_integral hG.coeFn_toLp hG.coeFn_toLp] at hl
  rw [variance_eq_integral hF.aemeasurable]
  simp only [pow_two]
  refine le_of_tendsto' hl fun n => ?_
  have hL := scalar_memLp hU (hq n) (hqc n)
  rw [l2_inner_eq_integral hG.coeFn_toLp hL.coeFn_toLp, l2_inner_eq_integral hL.coeFn_toLp hL.coeFn_toLp]
  have e : ∫ φ, (F φ - m) * scalarOperator U (q n) φ ∂gibbsMeasure U = ∫ φ, F φ * scalarOperator U (q n) φ ∂gibbsMeasure U := by
    have hi : Integrable (fun φ => F φ * scalarOperator U (q n) φ) (gibbsMeasure U) := hF.integrable_mul hL
    simp only [sub_mul]
    rw [integral_sub hi ((hL.integrable (by norm_num)).const_mul m), integral_const_mul, integral_scalar_eq_zero hU (hq n) (hqc n), mul_zero, sub_zero]
  rw [e]
  simpa only [pow_two] using dual_bound hM hU hH h (hq n) (hqc n)

end BrascampLieb

/-- **Brascamp and Lieb** (`paper/phi44eps.tex`, lines 5867, 6507–6510). -/
public theorem brascampLieb : Phi44Eps.BrascampLieb.Stmt := by
  intro X _ _ U M hM hU hH hP
  obtain ⟨c, hc, hc'⟩ := BrascampLieb.exists_hessianGE hM hH
  exact ⟨BrascampLieb.integrable_exp_mul_norm hc hU hc', fun F V h => BrascampLieb.variance_le hM hU hH h⟩

end Phi44Eps.Proofs
