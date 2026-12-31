module

public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# The second derivative bound in Step 2

A Hessian lower bound for real fields extends to complex gradients
by taking real and imaginary parts. The Bochner identity and the
two tested-equation norm bounds then give the estimate at line 5258.
-/

open Matrix MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem complex_hessian_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (a : ℝ) (hA : FormLE ((-a) • (1 : Matrix ι ι ℝ)) A) (v : ι → ℂ) :
    -a * (∑ x, ‖v x‖ ^ 2) ≤ (∑ x, ∑ y, conj (v x) * (A x y : ℂ) * v y).re := by
  have hreal (w : ι → ℝ) : -a * (∑ x, w x ^ 2) ≤ ∑ x, ∑ y, w x * A x y * w y := by
    have h := hA w
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
    simpa only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, pow_two] using h
  have hpair : (∑ x, ∑ y, conj (v x) * (A x y : ℂ) * v y).re =
      (∑ x, ∑ y, (v x).re * A x y * (v y).re) + (∑ x, ∑ y, (v x).im * A x y * (v y).im) := by
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hpair]
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib, ← pow_two]
  linarith only [hreal fun x => (v x).re, hreal fun x => (v x).im]

/-- The real integral of the squared vector norm is the finite squared norm. -/
public theorem integral_normsq_field {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (ι → ℝ)} {v : (ι → ℝ) → κ → ℂ}
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    (∫ x, ∑ i, ‖v x i‖ ^ 2 ∂μ) = (sqNormField μ v).toReal := by
  rw [integral_finsetSum _ (fun i _ => OneForm.integrableNormSq (hv i))]
  unfold sqNormField
  rw [lintegral_finsetSum' _ (fun i _ => (hv i).aestronglyMeasurable.aemeasurable.enorm.pow_const _),
    ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl (fun i _ => (OneForm.sqNormReal (hv i)).symm)
  · intro i _
    have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hv i).aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at he
    rw [← he]
    exact ENNReal.pow_ne_top (hv i).eLpNorm_ne_top

/-- Apply the lower curvature bound inside the Bochner integral.
Every entry of the gradient is square integrable and the Hessian
pairing is an actual integrable function. -/
public theorem bochner_bound_of_lower {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {H : TorusField N → ℝ}
    (v : TorusField N → TorusSite N → ℂ)
    (h : TorusField N → ℂ)
    (U : TorusField N → TorusSite N → TorusSite N → ℂ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ)
    (hind : Integrable (fun φ => (∑ x, ∑ y, conj (v φ x) * (hessian H φ x y : ℂ) * v φ y).re) μ)
    (a : ℝ) (hA : ∀ φ, FormLE ((-a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (hessian H φ))
    (hBochner : (sqNorm μ h).toReal =
      (∑ x, ∑ y, ∫⁻ φ, ‖U φ x y‖ₑ ^ 2 ∂μ).toReal +
        ∫ φ, (∑ x, ∑ y, conj (v φ x) * (hessian H φ x y : ℂ) * v φ y).re ∂μ) :
    (∑ x, ∑ y, ∫⁻ φ, ‖U φ x y‖ₑ ^ 2 ∂μ).toReal ≤
      (sqNorm μ h).toReal + a * (sqNormField μ v).toReal := by
  have hsq : Integrable (fun φ => ∑ i, ‖v φ i‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hv i)
  have hlow := integral_mono (hsq.const_mul (-a)) hind
    (fun φ => complex_hessian_lower a (hA φ) (v φ))
  rw [integral_const_mul, integral_normsq_field hv] at hlow
  linarith only [hBochner, hlow]

/-- At `g_j ≤ σ`, the negative part of the Hessian term costs
at most a constant times the squared bound on `√σ ‖v‖`. -/
public theorem tested_bochner_bound {σ g A K V H U : ℝ}
    (hσ : 0 ≤ σ) (hV : 0 ≤ V) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hg : g ≤ σ) (hv : Real.sqrt σ * Real.sqrt V ≤ K) (hh : Real.sqrt H ≤ K)
    (he : U ≤ H + (A * g) * V) :
    U ≤ (1 + A) * K ^ 2 := by
  have hV' : σ * V ≤ K ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hσ, Real.sq_sqrt hV] using
      pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt σ * Real.sqrt V) hv 2
  have hH' : H ≤ K ^ 2 := by
    simpa only [Real.sq_sqrt hH] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  have hgV := (mul_le_mul_of_nonneg_right hg hV).trans hV'
  have hgVA := mul_le_mul_of_nonneg_left hgV hA
  linarith only [he, hH', hgVA]

end Phi44.Proofs.TwoGrad
