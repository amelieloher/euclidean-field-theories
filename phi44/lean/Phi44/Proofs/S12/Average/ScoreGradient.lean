module

public import Phi44.Proofs.S12.Average.PosteriorScore
public import Phi44.Proofs.S12.Average.ComplexScore
import Phi44.Proofs.S12.Average.LinearScore
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.S12.EChain.Potentials
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# Dimension-free posterior gradient estimates

The norm of the observation Gram matrix cancels the scale in the
Hessian lower bound in Step 3 (paper lines 4254–4256).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs.Average

private theorem score_clm_memLp {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    (he : Integrable (fun z => Real.exp (2 * ‖z‖)) μ)
    (L : (X → ℝ) →L[ℝ] ℝ) : MemLp L 2 μ := by
  have h : MemLp (fun z : X → ℝ => Real.exp ‖z‖) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm continuous_norm.rexp.aestronglyMeasurable).2 ?_
    convert he using 1
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, pow_two, ← Real.exp_add, two_mul]
  exact (h.const_mul ‖L‖).mono' L.continuous.aestronglyMeasurable (ae_of_all _ fun z =>
    (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (norm_nonneg _)))

private noncomputable def scoreLinear {X : Type*} [Fintype X] (e : X → ℝ) :
    (X → ℝ) →L[ℝ] ℝ := ∑ x, e x • ContinuousLinearMap.proj x

private theorem scoreLinear_eval {X : Type*} [Fintype X] (e z : X → ℝ) :
    scoreLinear e z = e ⬝ᵥ z := by
  simp [scoreLinear, dotProduct]

private theorem scoreLinear_basis {X : Type*} [Fintype X] [DecidableEq X] (e : X → ℝ) (i : X) :
    scoreLinear e (Pi.single i 1) = e i := by
  rw [scoreLinear_eval]
  simp [dotProduct, Pi.single_apply, mul_ite, mul_zero, eq_comm]

private theorem matrix_variance_le (hBL : BrascampLieb.Stmt)
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : (X → ℝ) → ℝ} {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE a W) (B : Matrix Y X ℝ) (hB : B * Bᵀ = s • 1)
    (F : (X → ℝ) → ℂ) (hF : MemLp F 2 (gibbsLaw W)) :
    ∑ y, ‖∫ z, ((B *ᵥ z) y - ∫ w, (B *ᵥ w) y ∂gibbsLaw W) • F z ∂gibbsLaw W‖ ^ 2 ≤
      (a⁻¹ * s) * varianceC (gibbsLaw W) F := by
  obtain ⟨_, hP, hMom⟩ := gibbsLawExpMoments X W a ha hW hH
  let : IsProbabilityMeasure (gibbsLaw W) := hP
  refine complex_score_row_sq_le hF (fun z => B *ᵥ z) ?_ (mul_nonneg (inv_nonneg.mpr ha.le) hs) ?_
  · intro y
    change MemLp (fun z => B y ⬝ᵥ z) 2 _
    simpa only [← scoreLinear_eval] using score_clm_memLp (hMom 2) (scoreLinear (B y))
  · intro e
    let L := scoreLinear (Bᵀ *ᵥ e)
    have hL (z : X → ℝ) : L z = ∑ y, e y * (B *ᵥ z) y := by
      rw [scoreLinear_eval, dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
      rfl
    have hg : (∑ i, (L (Pi.single i 1)) ^ 2) = s * ∑ y, e y ^ 2 := by
      simp only [L, scoreLinear_basis, pow_two]
      change (Bᵀ *ᵥ e) ⬝ᵥ (Bᵀ *ᵥ e) = s * (e ⬝ᵥ e)
      rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hB,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hv := linear_score_variance_le hBL ha hW hH L
    rw [hg, ← mul_assoc] at hv
    exact (funext hL) ▸ hv

/-- The factor for the block posterior is the inverse of the
scale-normalized Hessian bound. -/
public theorem block_posterior_gradient_le (hBL : BrascampLieb.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (V : TorusField (b * N) → ℝ)
    (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hC : ∀ s, HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b V s))
    (F : TorusField (b * N) → ℂ) (hF : ∀ s, MemLp F 2 (conditionalLaw b V s)) :
    let T (s : TorusField N) := ∫ z, F z ∂conditionalLaw b V s
    ∀ s, ∑ y, ‖partialAt T y s‖ ^ 2 ≤ c⁻¹ * varianceC (conditionalLaw b V s) F := by
  intro T s
  have hb₀ : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hcp : 0 < c * ((b : ℝ) ^ 2)⁻¹ := mul_pos hc (inv_pos.mpr (sq_pos_of_ne_zero hb₀))
  have hscore (y : TorusSite N) : partialAt T y s = _ :=
    (block_posterior_score V hV hcp hC F (hF 0)).2 s y
  have h := matrix_variance_le hBL hcp (inv_nonneg.mpr (sq_nonneg (b : ℝ)))
    ((EChain.blockPotential_smooth hV s).of_le (by simp)) (hC s) (blockAvg b N)
    (blockAvgMulTranspose b hb N) F (hF s)
  change _ ≤ (c * ((b : ℝ) ^ 2)⁻¹)⁻¹ * ((b : ℝ) ^ 2)⁻¹ *
    varianceC (conditionalLaw b V s) F at h
  simp_rw [hscore]
  have he : (c * ((b : ℝ) ^ 2)⁻¹)⁻¹ * ((b : ℝ) ^ 2)⁻¹ = c⁻¹ := by
    field_simp [hc.ne', hb₀]
  rw [he] at h
  exact h

/-- The spin response to Gaussian noise has a uniform bound when the
bare mass is at least minus one. -/
public theorem spin_posterior_gradient_le (hBL : BrascampLieb.Stmt) (hW : SpinPotential.Regular.Stmt)
    {N : ℕ} [NeZero N] {mass g : ℝ} (hg : 0 < g) (hm : -1 ≤ mass)
    (F : TorusField N → ℂ) (hF : ∀ s, MemLp F 2 (spinConditionalLaw N mass g s)) :
    ∀ s, ∑ y, ‖partialAt (spinCondExp N mass g F) y s‖ ^ 2 ≤
      (64 ^ 2 / 63 : ℝ) * varianceC (spinConditionalLaw N mass g s) F := by
  intro s
  have hmass : 0 < 64 + mass := by linarith
  obtain ⟨hW', hH⟩ := hW N mass g hg s
  have hH' : HessianGE 63 (spinPotential N mass g s) := by
    intro z f
    exact (mul_le_mul_of_nonneg_right (by linarith only [hm]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hH z f)
  let B : Matrix (TorusSite N) (TorusSite N) ℝ := (64 : ℝ) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)
  have hGram : B * Bᵀ = (64 ^ 2 : ℝ) • 1 := by
    simp [B, smul_smul, pow_two]
  have hscore := (spin_posterior_score hW hg hmass F (hF 0)).2 s
  have h := matrix_variance_le hBL (by norm_num : (0 : ℝ) < 63) (sq_nonneg (64 : ℝ))
    (hW'.contDiff.of_le (by simp)) hH' B hGram F (hF s)
  rw [show (64 ^ 2 / 63 : ℝ) = 63⁻¹ * 64 ^ 2 by ring]
  simpa only [hscore, B, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, spinConditionalLaw] using h

end Phi44.Proofs.Average
