module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
import Phi44Eps.Proofs.Foundations.HeatLine.Fourier
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The heat kernel of `ℤ³` is a product

The target is `heatKernelProduct` (`paper/phi44eps.tex`, line 171). The integrand is the real part of a product of functions of one momentum; Fubini on `[-π,π]³`.
-/

public section

open MeasureTheory Complex

namespace Phi44Eps.Proofs

open HeatLine

/-- The factor of one coordinate. -/
private noncomputable def factor (t : ℝ) (n : ℤ) (θ : ℝ) : ℂ := cexp (I * n * (θ : ℂ)) * lineSymbol t θ

private theorem continuous_factor (t : ℝ) (n : ℤ) : Continuous (factor t n) :=
  (by fun_prop : Continuous fun θ : ℝ => cexp (I * n * (θ : ℂ))).mul (continuous_lineSymbol t)

private theorem re_prod_factor (t : ℝ) (x : Site) (q : Fin 3 → ℝ) :
    (∏ k, factor t (x k) (q k)).re =
      Real.exp (-t * lapSymbol (WithLp.toLp 2 q)) * Real.cos (momentumDot (WithLp.toLp 2 q) x) := by
  have h : ∏ k, factor t (x k) (q k) = ((Real.exp (-t * lapSymbol (WithLp.toLp 2 q)) : ℝ) : ℂ) *
      cexp ((momentumDot (WithLp.toLp 2 q) x : ℝ) * I) := by
    simp only [factor, lineSymbol, lapSymbol, momentumDot, Fin.prod_univ_three, Fin.sum_univ_three, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem integral_factor (t : ℝ) (n : ℤ) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, factor t n θ = ((2 * Real.pi * lineHeatKernel t n : ℝ) : ℂ) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  push_cast
  rw [lineHeatKernel_complex, mul_inv_cancel_left₀ hpi]
  rfl

/-- **The heat kernel of `ℤ³` is a product** (row K1, line 171). -/
theorem heatKernelProduct : Phi44Eps.HeatKernelProduct.Stmt := by
  intro t x
  set B : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi with hB
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) ⁻¹' brillouinZone = B := by
    ext q; simp only [brillouinZone, hB, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  have h1 := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun p : Space => Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x)) brillouinZone
  rw [hpre] at h1
  have h2 : (volume : Measure (Fin 3 → ℝ)).restrict B =
      Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi) := by
    rw [hB, volume_pi, Measure.restrict_pi_pi]
  have hint : Integrable (fun q : Fin 3 → ℝ => ∏ k, factor t (x k) (q k))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) :=
    Integrable.fintype_prod fun k => (continuous_factor t (x k)).continuousOn.integrableOn_Icc
  have h3 := integral_re hint
  simp only [RCLike.re_to_complex, re_prod_factor] at h3
  rw [integral_fintype_prod_eq_prod (fun (k : Fin 3) (θ : ℝ) => factor t (x k) θ)] at h3
  simp_rw [integral_factor] at h3
  rw [← Complex.ofReal_prod, Complex.ofReal_re, ← h2, h1] at h3
  rw [heatKernel, laplaceKernel, h3]
  simp only [Fin.prod_univ_three]
  field_simp

end Phi44Eps.Proofs
