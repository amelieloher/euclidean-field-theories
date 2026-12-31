module

public import Phi44.Defs.S12.WeakCalculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cauchy–Schwarz and addition for wave-gradient norms

The gradient pairing in Proposition 8.22, paper lines 2675 and 2690.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Phi44.Proofs

variable {ι κ : Type*} [Fintype κ] {μ : Measure (ι → ℝ)}

private theorem exports_toEuclidean_memLp {v : (ι → ℝ) → κ → ℂ}
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    MemLp (fun x => WithLp.toLp 2 (v x) : (ι → ℝ) → EuclideanSpace ℂ κ) 2 μ :=
  MemLp.of_eval_piLp hv

private theorem exports_toEuclidean_sqNorm {v : (ι → ℝ) → κ → ℂ} (x : ι → ℝ) :
    ‖WithLp.toLp 2 (v x)‖ₑ ^ 2 = ∑ i, ‖v x i‖ₑ ^ 2 := by
  apply ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_ne_top (by simp))
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top (by simp)) |>.mp
  rw [ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_pow, toReal_enorm, PiLp.norm_sq_eq_of_L2]
  · intro i _
    exact ENNReal.pow_ne_top (by simp)

private theorem exports_sqNormField_eq_eLpNorm {v : (ι → ℝ) → κ → ℂ}
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    sqNormField μ v = eLpNorm (fun x => WithLp.toLp 2 (v x)) 2 μ ^ 2 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
    (exports_toEuclidean_memLp hv).aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat, exports_toEuclidean_sqNorm] at he
  exact he.symm

private theorem exports_sqNormField_sqrt_eq {v : (ι → ℝ) → κ → ℂ}
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    Real.sqrt (sqNormField μ v).toReal = ‖(exports_toEuclidean_memLp hv).toLp _‖ := by
  rw [exports_sqNormField_eq_eLpNorm hv, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg, Lp.norm_toLp]

/-- Cauchy–Schwarz for the true integrals of the vector pairings. -/
public theorem exports_norm_l2InnerField_le {v w : (ι → ℝ) → κ → ℂ}
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) (hw : ∀ i, MemLp (fun x => w x i) 2 μ) :
    ‖l2InnerField μ v w‖ ≤ Real.sqrt (sqNormField μ v).toReal * Real.sqrt (sqNormField μ w).toReal := by
  rw [exports_sqNormField_sqrt_eq hv, exports_sqNormField_sqrt_eq hw]
  have he : l2InnerField μ v w = ⟪(exports_toEuclidean_memLp hv).toLp _, (exports_toEuclidean_memLp hw).toLp _⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(exports_toEuclidean_memLp hv).coeFn_toLp, (exports_toEuclidean_memLp hw).coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    simp only [PiLp.inner_apply, RCLike.inner_apply']
  rw [he]
  exact norm_inner_le_norm _ _

/-- Multiplication by a deterministic scalar scales the squared field norm. -/
public theorem exports_sqNormField_const_mul (a : ℂ) (v : (ι → ℝ) → κ → ℂ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    sqNormField μ (fun x i => a * v x i) = ‖a‖ₑ ^ 2 * sqNormField μ v := by
  unfold sqNormField
  simp_rw [enorm_mul, mul_pow, ← Finset.mul_sum]
  have h (i : κ) : AEMeasurable (fun x => ‖v x i‖ₑ ^ 2) μ :=
    ((hv i).aestronglyMeasurable.aemeasurable.enorm).pow_const _
  rw [lintegral_const_mul'' _ (by fun_prop)]


/-- The squared norm of a sum is at most twice the sum of the squared norms. -/
public theorem exports_sqNormField_add_le (v w : (ι → ℝ) → κ → ℂ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) (hw : ∀ i, MemLp (fun x => w x i) 2 μ) :
    sqNormField μ (fun x i => v x i + w x i) ≤ 2 * sqNormField μ v + 2 * sqNormField μ w := by
  have he {u : (ι → ℝ) → κ → ℂ} (hu : ∀ i, MemLp (fun x => u x i) 2 μ) :
      AEMeasurable (fun x => ∑ i, ‖u x i‖ₑ ^ 2) μ := by
    have hh (i : κ) := ((hu i).aestronglyMeasurable.aemeasurable.enorm).pow_const (2 : ℕ)
    fun_prop
  unfold sqNormField
  rw [← lintegral_const_mul'' _ (he hv), ← lintegral_const_mul'' _ (he hw),
    ← lintegral_add_left' ((he hv).const_mul _)]
  apply lintegral_mono
  intro x
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hn : ‖v x i + w x i‖ ^ 2 ≤ 2 * ‖v x i‖ ^ 2 + 2 * ‖w x i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖v x i‖ - ‖w x i‖)])
  have h := ENNReal.ofReal_le_ofReal hn
  rwa [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h

end Phi44.Proofs
