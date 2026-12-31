module

public import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The integrated Bochner identity for the scalar generator. Its Hessian term
gives the estimate behind the Brascamp–Lieb inequality cited at paper line 1273. -/

public section

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.HsBl

variable {X : Type*} [Fintype X] [DecidableEq X]

@[expose] noncomputable def hessianEnergy (W : (X → ℝ) → ℝ) (z v : X → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * sitePartial i (sitePartial j W) z * v j

theorem hessianEnergy_integrable {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ 2 W) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    Integrable (fun z => hessianEnergy W z fun i => sitePartial i q z) (gibbsLaw W) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hd (i : X) := (partial_contDiff hq (m := 0) (by simp) i).continuous
  have hc := (partial_contDiff (partial_contDiff hW (m := 1) (by norm_num) j)
    (m := 0) (by norm_num) i).continuous
  exact (((hd i).mul hc).mul (hd j)).integrable_of_hasCompactSupport
    ((partial_compact hqc i).mul_right.mul_right)

private theorem scalar_bochner {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ 2 W) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    (∫ z, scalarOperator W q z ^ 2 ∂gibbsLaw W) =
      (∑ i, ∑ j, ∫ z, sitePartial j (sitePartial i q) z ^ 2 ∂gibbsLaw W) +
        ∫ z, hessianEnergy W z (fun i => sitePartial i q z) ∂gibbsLaw W := by
  have hL := scalar_contDiff_one hW hq
  have hW₁ : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have he := scalar_integral hW₁ (hL.differentiable one_ne_zero) hq hqc
    (scalar_memLp hW hq hqc) (continuous_partial_locallyBounded hL)
  simp_rw [← pow_two] at he
  rw [he]
  have hqi (i : X) := partial_contDiff hq (m := ∞) (by simp) i
  have hpi (i : X) := partial_memLp (W := W) hq hqc i
  have ht (i : X) : Integrable (fun z => scalarOperator W (sitePartial i q) z * sitePartial i q z)
      (gibbsLaw W) :=
    (scalar_memLp hW (hqi i) (partial_compact hqc i)).integrable_mul (hpi i)
  have hh (i : X) : Integrable (fun z =>
      (∑ j, sitePartial i (sitePartial j W) z * sitePartial j q z) * sitePartial i q z) (gibbsLaw W) := by
    simp only [Finset.sum_mul]
    refine integrable_finsetSum _ fun j _ => ?_
    have hd := (partial_contDiff (partial_contDiff hW (m := 1) (by norm_num) j)
      (m := 0) (by norm_num) i).continuous
    exact ((hd.mul ((hqi j).continuous)).mul (hqi i).continuous).integrable_of_hasCompactSupport
      (partial_compact hqc i).mul_left
  simp_rw [partial_scalarOperator hW hq, add_mul, integral_add (ht _) (hh _), Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hq₁ : ContDiff ℝ 1 (sitePartial i q) := (hqi i).of_le (by simp)
    have h := scalar_integral hW₁ (hq₁.differentiable one_ne_zero) (hqi i)
      (partial_compact hqc i) (hpi i) (continuous_partial_locallyBounded hq₁)
    simpa only [mul_comm (scalarOperator W (sitePartial i q) _), ← pow_two] using h
  · rw [← integral_finsetSum _ fun i _ => hh i]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem hessianEnergy_le_scalar_sq {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ 2 W) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    (∫ z, hessianEnergy W z (fun i => sitePartial i q z) ∂gibbsLaw W) ≤
      ∫ z, scalarOperator W q z ^ 2 ∂gibbsLaw W := by
  rw [scalar_bochner hW hq hqc]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem partial_sq_le_scalar_sq {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)] {c : ℝ}
    (hc : 0 ≤ c) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W)
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (i : X) :
    c * (∫ z, sitePartial i q z ^ 2 ∂gibbsLaw W) ≤
      ∫ z, scalarOperator W q z ^ 2 ∂gibbsLaw W := by
  rw [← integral_const_mul]
  refine (integral_mono (((memLp_two_iff_integrable_sq
    (partial_memLp (W := W) hq hqc i).aestronglyMeasurable).mp
    (partial_memLp (W := W) hq hqc i)).const_mul c)
    (hessianEnergy_integrable hW hq hqc) fun z => ?_).trans (hessianEnergy_le_scalar_sq hW hq hqc)
  exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => sitePartial j q z ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hc).trans (hH z (fun j => sitePartial j q z))

end Phi44.Proofs.HsBl
