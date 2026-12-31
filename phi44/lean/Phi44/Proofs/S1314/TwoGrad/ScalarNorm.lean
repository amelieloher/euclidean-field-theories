module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.MeasureTheory.Function.L2Space
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Scalar L² norm identities

These identify the lower-integral square norms with Hilbert-space
norms when the function is in L², as used in lines 5234 and 5313.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {ι : Type*} {μ : Measure (ι → ℝ)}

/-- A finite lower-integral squared norm is the squared Hilbert norm. -/
public theorem scalar_sqNorm_eq {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) :
    (sqNorm μ f).toReal = ‖hf.toLp f‖ ^ 2 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at he
  rw [sqNorm, ← he, ENNReal.toReal_pow, Lp.norm_toLp]

/-- A finite lower-integral norm equals the Hilbert norm. -/
public theorem scalar_norm_eq {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) :
    Real.sqrt (sqNorm μ f).toReal = ‖hf.toLp f‖ := by
  rw [scalar_sqNorm_eq hf, Real.sqrt_sq (norm_nonneg _)]

/-- Square integrability gives finiteness of the lower-integral norm. -/
public theorem scalar_sqNorm_ne_top {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) : sqNorm μ f ≠ ∞ := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at he
  rw [sqNorm, ← he]
  exact ENNReal.pow_ne_top hf.eLpNorm_ne_top

/-- Scalar Bochner pairings agree with the Hilbert pairing. -/
public theorem scalar_pairing_eq {f g : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Inner μ f g = ⟪hf.toLp f, hg.toLp g⟫_ℂ := by
  rw [l2Inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply']

/-- In a probability law, centering subtracts the squared norm
of the mean from the second moment. -/
public theorem complex_variance_eq_sub [IsProbabilityMeasure μ] {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖∫ y, f y ∂μ‖ ^ 2 := by
  let m := ∫ y, f y ∂μ
  have hm : MemLp (fun _ : ι → ℝ => m) 2 μ := memLp_const m
  have hn : ‖hm.toLp _‖ ^ 2 = ‖m‖ ^ 2 := by
    rw [← scalar_sqNorm_eq hm, sqNorm, lintegral_const, measure_univ, mul_one, ENNReal.toReal_pow,
      toReal_enorm]
  have hi : ⟪hm.toLp _, hf.toLp _⟫_ℂ = conj m * m := by
    rw [← scalar_pairing_eq hm hf, l2Inner, integral_const_mul]
  have hre : RCLike.re (conj m * m) = ‖m‖ ^ 2 := by
    change (conj m * m).re = ‖m‖ ^ 2
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq m), Complex.normSq_eq_conj_mul_self]
  change (∫ x, ‖(f - (fun _ : (ι → ℝ) => m)) x‖ ^ 2 ∂μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖m‖ ^ 2
  rw [← OneForm.sqNormReal (hf.sub hm), ← OneForm.sqNormReal hf]
  change (sqNorm μ (f - (fun _ : (ι → ℝ) => m))).toReal = (sqNorm μ f).toReal - ‖m‖ ^ 2
  rw [scalar_sqNorm_eq (hf.sub hm), scalar_sqNorm_eq hf]
  rw [MemLp.toLp_sub hf hm, norm_sub_sq (𝕜 := ℂ), inner_re_symm, hi, hre, hn]
  ring

end Phi44.Proofs.TwoGrad
