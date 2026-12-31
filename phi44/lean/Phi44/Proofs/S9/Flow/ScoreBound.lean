module

public import Phi44.Defs.S7.Energy
public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# Weighted Lipschitz bound for the score in Proposition 9.5

The entrywise Hessian bound is integrated along a segment and the
finite sum is bounded by the ℓ¹ norm of the stored weighted field.
This is the estimate of paper line 2938.
-/

open Filter
open scoped ENNReal NNReal ContDiff Topology

namespace Phi44.Proofs

private theorem score_deriv_apply {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) (i j : TorusSite N) (z : TorusField N) :
    fderiv ℝ (sitePartial j H) z (Pi.single i 1) = hessian H z i j := by
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : TorusField N)
  have he := ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt
  have hd : HasFDerivAt (sitePartial j H) (L.comp (fderiv ℝ (fderiv ℝ H) z)) z :=
    L.hasFDerivAt.comp z he
  rw [hd.fderiv, hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
  rfl

private theorem score_difference {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) (j : TorusSite N) {B : TorusSite N → ℝ}
    (hB : ∀ z i, |hessian H z i j| ≤ B i) (x y : TorusField N) :
    |sitePartial j H x - sitePartial j H y| ≤ ∑ i, B i * |x i - y i| := by
  let d := x - y
  let z (t : ℝ) := y + t • d
  let f (t : ℝ) := sitePartial j H (z t)
  let f' (t : ℝ) := fderiv ℝ (sitePartial j H) (z t) d
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : TorusField N)
  have hD : Differentiable ℝ (sitePartial j H) :=
    (L.contDiff.comp (hH.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hz (t : ℝ) : HasDerivAt z d t := (hasDerivAt_id t).smul_const d |>.const_add y |>.congr_deriv (one_smul ℝ d)
  have hf (t : ℝ) : HasDerivAt f (f' t) t := (hD (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
  have hd : d = ∑ i : TorusSite N, d i • Pi.single i 1 := by
    ext i
    simp [Pi.single_apply, Finset.sum_apply]
  have hB' (t : ℝ) : ‖f' t‖ ≤ ∑ i, B i * |x i - y i| := by
    have he : f' t = ∑ i, d i * hessian H (z t) i j := by
      conv_lhs => unfold f'; rw [hd]
      simp only [map_sum, map_smul, smul_eq_mul, score_deriv_apply hH]
    rw [he, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB (z t) i) (abs_nonneg _)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hf t).hasDerivWithinAt) (fun t _ => hB' t)
  have hzero : z 0 = y := by simp only [z, zero_smul, add_zero]
  have hone : z 1 = x := by simp only [z, d, one_smul, add_sub_cancel]
  simpa only [f, hzero, hone, Real.norm_eq_abs] using hh

/-- An injective choice of the torus representatives allows the weighted
Hessian estimate to control the score on all fields in the weighted space. -/
private theorem criticalFlow_scoreLipschitz {ι : Type*} {N : ℕ} [NeZero N]
    {H : TorusField N → ℝ} (hH : ContDiff ℝ 2 H) (j : TorusSite N)
    (e : TorusSite N ↪ ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) {K : ℝ≥0}
    (hB : ∀ z i, |hessian H z i j| ≤ (K : ℝ) * w (e i)) :
    LipschitzWith K (fun x : lp (fun _ : ι => ℝ) 1 =>
      sitePartial j H (fun i => x (e i) / w (e i))) := by
  classical
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq]
  refine (score_difference hH j hB _ _).trans ?_
  have he (i : TorusSite N) :
      (K : ℝ) * w (e i) * |x (e i) / w (e i) - y (e i) / w (e i)| =
        (K : ℝ) * |(x - y) (e i)| := by
    rw [← sub_div, abs_div, abs_of_pos (hw _)]
    change (K : ℝ) * w (e i) * (|x (e i) - y (e i)| / w (e i)) =
      (K : ℝ) * |x (e i) - y (e i)|
    field_simp [(hw _).ne']
  simp_rw [he]
  rw [← Finset.mul_sum, dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  have ht := lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) (x - y)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at ht
  rw [← ht.tsum_eq]
  calc
    _ = ∑ i ∈ Finset.univ.map e, |(x - y) i| :=
      (Finset.sum_map Finset.univ e (fun i => |(x - y) i|)).symm
    _ ≤ _ := ht.summable.sum_le_tsum _ (fun i _ => abs_nonneg _)

/-- The score of an even differentiable energy vanishes at the zero field. -/
private theorem criticalFlow_score_at_zero {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : DifferentiableAt ℝ H 0) (he : ∀ z, H (-z) = H z) (j : TorusSite N) :
    sitePartial j H 0 = 0 := by
  let L : TorusField N →L[ℝ] ℝ := fderiv ℝ H 0
  have hd : HasFDerivAt (fun z : TorusField N => -z)
      (-(ContinuousLinearMap.id ℝ (TorusField N))) 0 :=
    (hasFDerivAt_id (0 : TorusField N)).neg
  have hd' : HasFDerivAt (fun z => H (-z)) (-L) 0 := by
    have hH' : HasFDerivAt H L (-(0 : TorusField N)) := by
      rw [neg_zero]
      exact hH.hasFDerivAt
    have hh := hH'.comp (0 : TorusField N) hd
    simpa only [Function.comp_def, neg_zero, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id, L] using hh
  have hz : (fun z => H (-z)) = H := funext he
  rw [hz] at hd'
  have hu : -L = L := hd'.unique hH.hasFDerivAt
  have hv := congrArg (fun D : TorusField N →L[ℝ] ℝ => D (Pi.single j 1)) hu
  rw [neg_apply] at hv
  change L (Pi.single j 1) = 0
  linarith only [hv]

/-- Shortest residue representatives identify the torus distance to zero
with the lattice norm used in the weight. -/
private theorem criticalFlow_shortestLift_norm {N : ℕ} [NeZero N] (x : TorusSite N) :
    siteNorm (torusLift x) = torusDist x 0 := by
  unfold siteNorm torusDist
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : cdist (x i) 0 = (ZMod.valMinAbs (x i)).natAbs := by
    by_cases hz : x i = 0
    · simp [cdist, hz]
    · let : NeZero (x i) := ⟨hz⟩
      rw [cdist, sub_zero, zero_sub, ZMod.val_neg_of_ne_zero, ZMod.valMinAbs_natAbs_eq_min]
  change ((ZMod.valMinAbs (x i) : ℤ) : ℝ) ^ 2 = (cdist (x i) 0 : ℝ) ^ 2
  rw [h, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]

/-- The score at the origin is anchored and Lipschitz when the weighting
exponent is at most the rate of decay of the Hessian entries. -/
public theorem criticalFlow_weightedScore {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) (he : ∀ z, H (-z) = H z) {K : ℝ≥0} {α a : ℝ} (ha : a ≤ α)
    (hB : ∀ z i, |hessian H z i 0| ≤ (K : ℝ) * Real.exp (-α * torusDist i 0)) :
    let F (x : lp (fun _ : Site => ℝ) 1) :=
      sitePartial 0 H (fun i => x (torusLift i) / Real.exp (-a * siteNorm (torusLift i)))
    LipschitzWith K F ∧ F 0 = 0 := by
  let e : TorusSite N ↪ Site := ⟨torusLift, fun x y h => by
    funext j
    exact ZMod.injective_valMinAbs (congrFun h j)⟩
  let w (i : Site) := Real.exp (-a * siteNorm i)
  refine ⟨criticalFlow_scoreLipschitz hH 0 e w (fun _ => Real.exp_pos _) ?_, ?_⟩
  · intro z i
    refine (hB z i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) K.coe_nonneg)
    change -α * torusDist i 0 ≤ -a * siteNorm (torusLift i)
    rw [criticalFlow_shortestLift_norm]
    exact mul_le_mul_of_nonneg_right (neg_le_neg ha) (Real.sqrt_nonneg _)
  · change sitePartial 0 H (fun i => (0 : ℝ) / _) = 0
    simp only [zero_div, ← Pi.zero_def]
    exact criticalFlow_score_at_zero (hH.differentiable (by norm_num) 0) he 0

end Phi44.Proofs
