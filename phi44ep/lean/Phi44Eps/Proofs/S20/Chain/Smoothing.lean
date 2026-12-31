module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Foundations.GaussianParts.Shift
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S20.Chain.Functional
import Phi44Eps.Proofs.S20.Chain.Symbol
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The mean of a function that is not differentiable

Paper `paper/phi44eps.tex`, Lemma 20.2(ii) (line 8671), proof lines 8688–8693. The target is `lowerChainSmoothing`, with the constant `C = 1`. Let `D = D_r`, `D' = D_{er}` and `Σ = D' - D' D⁻¹ D'`. The mean is `M(k) = u(D' D⁻¹ k)` with
`u(k') = 𝔼[f(k' + ζ')]`, and its gradient at fixed noise is `w = D' ∂u`. The derivative of `u` is moved to the density of `ζ'` (`gaussianShift`): `⟨v, ∂u⟩² ≤ ⟨v, Σ⁻¹ v⟩ 𝔼[f²]`. With `v = D' w` this is a bound for `|w|⁴`, and with
`v = D' (-Δ) w` one for `|∇w|⁴`; in both the form of `D' Σ⁻¹ D'` is estimated by its symbol (`back_symbol_le`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs

namespace LowerChainPath

variable {N : ℕ} [NeZero N] {ε r : ℝ}

private theorem window_eq_op (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) : torusWindowMatrix N ε r ⊤ = op N (cutMultiplier ε r) := by
  ext x y
  rw [op, Matrix.circulant_apply, ← LowerKernel.torusCutKernel_eq hε hε1 hr]
  simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop]

/-- A symmetric matrix moves to the other factor. -/
private theorem op_dot (F : ℝ → ℝ) (v w : TorusField N) : (op N F *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (op N F *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, op_transpose]

private theorem le_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  rcases ha.eq_or_lt with h0 | h0
  · rwa [← h0]
  · rw [pow_two] at h
    exact le_of_mul_le_mul_right h h0

private theorem memLp_shift {X : Type} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) {f : (X → ℝ) → ℝ} (hf : Measurable f) {a : ℝ} {m : ℕ} (hb : ∀ k, |f k| ≤ a * (1 + ‖k‖) ^ m)
    (k : X → ℝ) : MemLp (fun z => f (k + z)) 2 (centredGaussian S) := by
  have hG := ObsEnergy.isGaussian_centredGaussian S
  have hm (n : ℕ) : Integrable (fun z : X → ℝ => ‖z‖ ^ n) (centredGaussian S) := (IsGaussian.memLp_id (centredGaussian S) n (ENNReal.natCast_ne_top n)).integrable_norm_pow'
  have hfm : Measurable fun z => f (k + z) := hf.comp (measurable_const_add k)
  have ha : 0 ≤ a := by simpa using (abs_nonneg _).trans (hb 0)
  rw [memLp_two_iff_integrable_sq hfm.aestronglyMeasurable]
  refine ((integrable_add_pow (fun z : X → ℝ => norm_nonneg z) continuous_norm.aestronglyMeasurable hm (by positivity : 0 ≤ 1 + ‖k‖) (m * 2)).const_mul (a ^ 2)).mono'
    (hfm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) ha)) 2
  linarith [norm_add_le k z]

end LowerChainPath

open LowerChainPath in
/-- **Lemma 20.2(ii), The gradient along the chain** (`Phi44Eps.LowerChain.partSmoothing.Stmt`). -/
theorem lowerChainSmoothing : Phi44Eps.LowerChain.partSmoothing.Stmt := by
  refine ⟨1, one_pos, fun N _ ε hε r hr f hf ⟨a, m, hb⟩ => ?_⟩
  obtain ⟨hε, hε1⟩ := hε
  have her : 0 < Real.exp 1 * r := by positivity
  set D' := op N (cutMultiplier ε (Real.exp 1 * r)) with hD'
  have e1 : torusWindowMatrix N ε (Real.exp 1 * r) ⊤ = D' := window_eq_op hε hε1 her
  have e2 : torusWindowMatrix N ε r ⊤ = op N (cutMultiplier ε r) := window_eq_op hε hε1 hr
  have hinv : (torusWindowMatrix N ε r ⊤)⁻¹ = op N fun X => (cutMultiplier ε r X)⁻¹ := by rw [e2, op_inv fun X hX => (cutMultiplier_pos hε hε1 hr hX).ne']
  set A := torusWindowMatrix N ε (Real.exp 1 * r) ⊤ * (torusWindowMatrix N ε r ⊤)⁻¹ with hA
  set S := torusWindowMatrix N ε (Real.exp 1 * r) ⊤ - A * torusWindowMatrix N ε (Real.exp 1 * r) ⊤ with hSd
  have hSe : S = op N (noiseSymbol ε r) := by
    rw [hSd, hA, hinv, e1, hD', op_mul, op_mul, op_sub]
    rfl
  have hS : S.PosDef := hSe ▸ posDef_op fun X hX => noiseSymbol_pos hε hε1 hr hX
  have hback : D' * S⁻¹ * D' = op N (backSymbol ε r) := by
    rw [hSe, op_inv fun X hX => (noiseSymbol_pos hε hε1 hr hX).ne', hD', op_mul, op_mul]
    rfl
  have hAD (y : TorusSite N) : A *ᵥ cutColumn N ε r y = D' *ᵥ Pi.single y 1 := by
    have h1 : cutColumn N ε r y = torusWindowMatrix N ε r ⊤ *ᵥ Pi.single y 1 := by
      funext z
      rw [Matrix.mulVec_single_one]
      simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop, cutColumn]
    have hdet : IsUnit (torusWindowMatrix N ε r ⊤).det := by
      rw [e2]
      exact (Matrix.isUnit_iff_isUnit_det _).1 (posDef_op fun X hX => cutMultiplier_pos hε hε1 hr hX).isUnit
    rw [h1, Matrix.mulVec_mulVec, hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, e1]
  let u : TorusField N → ℝ := fun k => ∫ z, f (k + z) ∂centredGaussian S
  have hu := gaussianShift (TorusSite N) S f hS hf fun k => memLp_shift S hf hb k
  have hdu : Differentiable ℝ u := fun k => (hu k 0).1
  let T : TorusField N →L[ℝ] TorusField N := (Matrix.mulVecLin A).toContinuousLinearMap
  have hM : coarseMean N ε r (Real.exp 1 * r) f = fun k => u (T k) := rfl
  intro M
  have hMd : Differentiable ℝ M := hdu.comp T.differentiable
  refine ⟨hMd, fun k => ?_⟩
  set p : TorusField N := spinGradient u (T k) with hp
  set E : ℝ := ∫ z, f (T k + z) ^ 2 ∂centredGaussian S with hE
  have hE0 : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  have hEe : coarseMean N ε r (Real.exp 1 * r) (fun k' => f k' ^ 2) k = E := rfl
  -- the gradient at fixed noise
  have hw : obsGradient N ε r M k = D' *ᵥ p := by
    funext y
    have h1 : HasFDerivAt M ((fderiv ℝ u (T k)).comp T) k := (hdu (T k)).hasFDerivAt.comp k T.hasFDerivAt
    rw [obsGradient, (hMd k).lineDeriv_eq_fderiv, h1.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ u (T k) (A *ᵥ cutColumn N ε r y) = _
    have h2 (v : TorusField N) : fderiv ℝ u (T k) v = v ⬝ᵥ p := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    rw [hAD, h2, hD', op_dot, single_one_dotProduct]
  set w := D' *ᵥ p with hwd
  -- the bound for the form
  have key (v : TorusField N) : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ (op N (backSymbol ε r) *ᵥ v)) * E := by
    have h1 := (hu (T k) (D' *ᵥ v)).2.2
    have h2 : (D' *ᵥ v) ⬝ᵥ (S⁻¹ *ᵥ (D' *ᵥ v)) = v ⬝ᵥ (op N (backSymbol ε r) *ᵥ v) := by
      rw [← hback, hD', op_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h2] at h1
    rwa [hwd, hD', ← op_dot]
  have hd : 0 ≤ cutMass ε r := (cutMultiplier_pos hε hε1 hr le_rfl).le.trans ((torusFunctionalCalculus N).2.2.2 ε ⟨hε, hε1⟩ r hr |>.2 0 le_rfl).2.1
  rw [hw, hEe, one_mul]
  clear_value w
  constructor
  · have e3 : ∑ y, w y ^ 2 = w ⬝ᵥ w := Finset.sum_congr rfl fun y _ => pow_two _
    rw [e3]
    refine le_of_sq_le (e3 ▸ Finset.sum_nonneg fun y _ => sq_nonneg _) (mul_nonneg hd hE0) ((key w).trans ?_)
    have h1 : w ⬝ᵥ (op N (backSymbol ε r) *ᵥ w) ≤ cutMass ε r * (w ⬝ᵥ w) := by
      refine (form_mono (G := fun X => cutMass ε r * (fun _ => 1) X) (fun X hX => ?_) w).trans_eq ?_
      · simpa using (back_symbol_le hε hε1 hr hX).1
      · rw [form_const_mul, op_one, Matrix.one_mulVec]
    calc _ ≤ cutMass ε r * (w ⬝ᵥ w) * E := mul_le_mul_of_nonneg_right h1 hE0
      _ = _ := by ring
  · have e4 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
    have h0 : 0 ≤ ∑ i : Fin 3, ∑ y, torusDiff i w y ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    rw [e4]
    refine le_of_sq_le h0 (by positivity) ?_
    rw [sum_sq_diff]
    have h1 := key (op N (fun X => X) *ᵥ w)
    rw [op_dot, op_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, op_mul, op_mul] at h1
    refine h1.trans ?_
    have h2 : w ⬝ᵥ (op N (fun X => X * backSymbol ε r X * X) *ᵥ w) ≤ cutMass ε r * (r ^ 2)⁻¹ * (w ⬝ᵥ (op N (fun X => X) *ᵥ w)) := by
      refine (form_mono (G := fun X => cutMass ε r * (r ^ 2)⁻¹ * X) (fun X hX => ?_) w).trans_eq (form_const_mul _ (fun X => X) w)
      exact mul_le_mul_of_nonneg_right (back_symbol_le hε hε1 hr hX).2 hX
    calc _ ≤ cutMass ε r * (r ^ 2)⁻¹ * (w ⬝ᵥ (op N (fun X => X) *ᵥ w)) * E := mul_le_mul_of_nonneg_right h2 hE0
      _ = _ := by ring

end Phi44Eps.Proofs
