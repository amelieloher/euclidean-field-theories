module

public import Phi44.Defs.S12.Setup
public import Mathlib.MeasureTheory.Function.L2Space
import Phi44.Proofs.S1314.TwoGrad.KernelContraction
import Phi44.Proofs.S7.Ref.TorusDistance

/-!
# Weighted bounds for single rows

The local estimates in line 5264 follow by Cauchy–Schwarz on the
row and Jensen in the posterior. A graph-distance exponential
weight has the required Lipschitz bound in torus distance.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- The exponential graph-distance weight with exponent (c/2) is
admissible in (T2) with the parameter (c). -/
public theorem block_weight_log_lipschitz {L : ℕ} [NeZero L]
    (o : TorusSite L) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    let w (x : TorusSite L) := Real.exp (-(c / 2) * (torusDist1 x o : ℝ) / s)
    (∀ x, 0 < w x) ∧ ∀ x y, |Real.log (w x) - Real.log (w y)| ≤ c * torusDist x y / s := by
  intro w
  refine ⟨fun _ => Real.exp_pos _, ?_⟩
  intro x y
  change |Real.log (Real.exp (-(c / 2) * (torusDist1 x o : ℝ) / s)) -
    Real.log (Real.exp (-(c / 2) * (torusDist1 y o : ℝ) / s))| ≤ _
  rw [Real.log_exp, Real.log_exp, ← sub_div, ← mul_sub, abs_div, abs_of_pos hs, abs_mul,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
  apply div_le_div_of_nonneg_right _ hs.le
  calc
    _ ≤ c / 2 * (torusDist1 x y : ℝ) :=
      mul_le_mul_of_nonneg_left (abs_torusDist1_sub_le x y o) (by positivity)
    _ ≤ c / 2 * (2 * torusDist x y) :=
      mul_le_mul_of_nonneg_left (torusDist1_le_two_dist x y) (by positivity)
    _ = _ := by ring

/-- The graph-distance weight dominates the Euclidean weight when
using the parameter (c/2); the reverse dominance, at the same
parameter, lets the Euclidean rare-event bound control the
graph-distance weighted norm. -/
public theorem block_weight_le_euclidean {L : ℕ} [NeZero L]
    (o x : TorusSite L) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    (Real.exp (-(c / 2) * (torusDist1 x o : ℝ) / s)) ^ 2 ≤
      Real.exp (-(2 * (c / 2) * torusDist x o / s)) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  change (2 : ℝ) * (-(c / 2) * (torusDist1 x o : ℝ) / s) ≤ -(2 * (c / 2) * torusDist x o / s)
  rw [show (2 : ℝ) * (-(c / 2) * (torusDist1 x o : ℝ) / s) =
      -(c * (torusDist1 x o : ℝ) / s) by ring,
    show -(2 * (c / 2) * torusDist x o / s) = -(c * torusDist x o / s) by ring]
  exact neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (torusDist_le_dist1 x o) hc) hs.le)

/-- Cauchy–Schwarz with a row supported where the weight is bounded
away from zero. -/
public theorem weighted_row_sq_le {X : Type*} [Fintype X]
    (B w : X → ℝ) (u : X → ℂ) {m : ℝ} (hm : 0 < m)
    (hB : ∑ x, B x ^ 2 ≤ 1) (hw : ∀ x, B x ≠ 0 → m ≤ w x) :
    ‖∑ x, (B x : ℂ) * u x‖ ^ 2 ≤ m⁻¹ ^ 2 * ∑ x, ‖(w x : ℂ) * u x‖ ^ 2 := by
  let S := Finset.univ.filter fun x => B x ≠ 0
  have he : (∑ x, (B x : ℂ) * u x) = ∑ x ∈ S, (B x : ℂ) * u x := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x _ hx
    have hz : B x = 0 := by
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    simp [hz]
  rw [he]
  have hnorm := norm_sum_le S (fun x => (B x : ℂ) * u x)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (s := S) (fun x => |B x|) (fun x => ‖u x‖)
  have hS : ∑ x ∈ S, |B x| ^ 2 ≤ 1 := by
    simp only [sq_abs]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => sq_nonneg (B x))).trans hB
  have hb (x : X) (hx : x ∈ S) : ‖u x‖ ^ 2 ≤ m⁻¹ ^ 2 * ‖(w x : ℂ) * u x‖ ^ 2 := by
    have hw' := hw x (Finset.mem_filter.mp hx).2
    have hpos := hm.le.trans hw'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← mul_assoc, ← div_eq_inv_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hm).mpr hw')
  calc
    _ ≤ (∑ x ∈ S, |B x| * ‖u x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hnorm) _
    _ ≤ (∑ x ∈ S, |B x| ^ 2) * ∑ x ∈ S, ‖u x‖ ^ 2 := hc
    _ ≤ ∑ x ∈ S, ‖u x‖ ^ 2 := mul_le_of_le_one_left (by positivity) hS
    _ ≤ ∑ x ∈ S, m⁻¹ ^ 2 * ‖(w x : ℂ) * u x‖ ^ 2 := Finset.sum_le_sum hb
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => sq_nonneg _)) (sq_nonneg _)

/-- Jensen after the weighted row bound, for one posterior law. -/
public theorem conditional_weighted_row_sq_le {α X : Type*} [MeasurableSpace α] [Fintype X]
    (μ : Measure α) [IsProbabilityMeasure μ] (B w : X → ℝ) (u : α → X → ℂ)
    {m : ℝ} (hm : 0 < m) (hB : ∑ x, B x ^ 2 ≤ 1) (hw : ∀ x, B x ≠ 0 → m ≤ w x)
    (hu : ∀ i, AEMeasurable (fun φ => u φ i) μ) :
    ‖∫ φ, ∑ x, (B x : ℂ) * u φ x ∂μ‖ₑ ^ 2 ≤
      ENNReal.ofReal (m⁻¹ ^ 2) * ∫⁻ φ, ∑ x, ‖(w x : ℂ) * u φ x‖ₑ ^ 2 ∂μ := by
  have hMeas (x : X) : AEMeasurable (fun φ => (B x : ℂ) * u φ x) μ := (hu x).const_mul _
  have hNorm (x : X) : AEMeasurable (fun φ => ‖(w x : ℂ) * u φ x‖ₑ ^ 2) μ :=
    ((hu x).const_mul _).enorm.pow_const _
  have hi := enorm_integral_sq_le μ (by simp) (fun φ => ∑ x, (B x : ℂ) * u φ x) (by fun_prop)
  refine hi.trans ?_
  rw [← lintegral_const_mul'' _ (by fun_prop)]
  apply lintegral_mono
  intro φ
  have h := ENNReal.ofReal_le_ofReal (weighted_row_sq_le B w (u φ) hm hB hw)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  exact h

end Phi44.Proofs.TwoGrad
