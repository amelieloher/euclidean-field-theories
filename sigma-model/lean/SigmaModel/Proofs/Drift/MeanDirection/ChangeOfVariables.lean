module

public import SigmaModel.Proofs.Drift.MeanDirection.Caps
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The mean-direction slice and its density (L2503–L2511) -/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped BigOperators ENNReal Topology

namespace SigmaModel.DriftMeanCoordinates

noncomputable section

variable {I : Type*} [Fintype I] {d : ℕ}

def ambient (q : Config I (d + 1)) : I → Amb (d + 1) := fun x => q x

def hemisphereWeight (a : Amb (d + 1)) (q : I → Amb (d + 1)) : ℝ :=
  ∏ x, max 0 (inner ℝ a (q x)) ^ 2

theorem continuous_hemisphereWeight :
    Continuous (fun p : Amb (d + 1) × (I → Amb (d + 1)) => hemisphereWeight p.1 p.2) := by
  unfold hemisphereWeight
  fun_prop

theorem hemisphereWeight_nonneg (a : Amb (d + 1)) (q : I → Amb (d + 1)) :
    0 ≤ hemisphereWeight a q :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem hemisphereWeight_le_one (a : Amb (d + 1)) (ha : ‖a‖ ≤ 1) (q : Config I (d + 1)) :
    hemisphereWeight a (ambient q) ≤ 1 := by
  apply Finset.prod_le_one₀ fun _ _ => sq_nonneg _
  intro x _
  have hx := (real_inner_le_norm a (q x : Amb (d + 1))).trans
    (by simpa [Bg.Shortest.norm_spin] using ha)
  have h1 := max_le zero_le_one hx
  change max 0 (inner ℝ a (q x : Amb (d + 1))) ^ 2 ≤ 1
  exact pow_le_one₀ (le_max_left _ _) h1

def meanDir (q : I → Amb (d + 1)) : Amb (d + 1) := ‖mean q‖⁻¹ • mean q

def meanWeight (q : I → Amb (d + 1)) : ℝ :=
  ‖mean q‖ ^ 3 * hemisphereWeight (meanDir q) q

theorem measurable_hemisphereWeight {X : Type*} [MeasurableSpace X]
    {a : X → Amb (d + 1)} {q : X → I → Amb (d + 1)}
    (ha : Measurable a) (hq : Measurable q) :
    Measurable (fun x => hemisphereWeight (a x) (q x)) := by
  unfold hemisphereWeight
  apply Finset.measurable_prod
  intro i _
  have hi : Measurable (fun x => inner ℝ (a x) (q x i)) :=
    ha.inner ((measurable_pi_apply i).comp hq)
  exact (measurable_const.max hi).pow_const _

private theorem measurable_normalize_vector (d : ℕ) :
    Measurable (fun m : Amb (d + 1) => ‖m‖⁻¹ • m) := by
  have h : Measurable (fun m : Amb (d + 1) => ‖m‖⁻¹) := continuous_norm.measurable.inv
  exact h.smul measurable_id

theorem measurable_meanWeight : Measurable (meanWeight : (I → Amb (d + 1)) → ℝ) := by
  have hm : Measurable (mean : (I → Amb (d + 1)) → Amb (d + 1)) := continuous_mean.measurable
  have hd : Measurable (meanDir : (I → Amb (d + 1)) → Amb (d + 1)) :=
    (measurable_normalize_vector d).comp hm
  have hW : Measurable (fun q : I → Amb (d + 1) => hemisphereWeight (meanDir q) q) :=
    measurable_hemisphereWeight hd measurable_id
  have hnorm : Measurable (fun q : I → Amb (d + 1) => ‖mean q‖) := hm.norm
  unfold meanWeight
  exact (hnorm.pow_const 3).mul hW

theorem meanWeight_nonneg (q : I → Amb (d + 1)) : 0 ≤ meanWeight q :=
  mul_nonneg (pow_nonneg (norm_nonneg _) _) (hemisphereWeight_nonneg _ _)

theorem meanWeight_le_one [Zero I] (q : Config I (d + 1)) : meanWeight (ambient q) ≤ 1 := by
  have hm : ‖mean (ambient q)‖ ≤ 1 := norm_mean_le_one _ fun x => by
    simp [ambient]
  have hd : ‖meanDir (ambient q)‖ ≤ 1 := by
    unfold meanDir
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖mean (ambient q)‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hW := hemisphereWeight_le_one _ hd q
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hm)
    (hemisphereWeight_nonneg _ _)).trans (by simpa using hW)

def chartField (u : I → Amb d) (x : I) : Amb (d + 1) := driftChart (u x)

def chartMeanHeight (u : I → Amb d) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ x, height (u x)

def chartHeightProd (u : I → Amb d) : ℝ := ∏ x, height (u x)

theorem continuous_chartMeanHeight :
    Continuous (chartMeanHeight : (I → Amb d) → ℝ) := by
  exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_height.comp (continuous_apply x))

theorem continuous_chartHeightProd :
    Continuous (chartHeightProd : (I → Amb d) → ℝ) := by
  exact continuous_finsetProd _ fun x _ => continuous_height.comp (continuous_apply x)

theorem chartMeanHeight_nonneg (u : I → Amb d) : 0 ≤ chartMeanHeight u := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ => height_nonneg (u x))

theorem chartMeanHeight_le_one [Zero I] (u : I → Amb d) : chartMeanHeight u ≤ 1 := by
  let : Nonempty I := ⟨0⟩
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    chartMeanHeight u ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _ : I, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => height_le_one (u x))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 := by simp [h]

theorem chartHeightProd_nonneg (u : I → Amb d) : 0 ≤ chartHeightProd u :=
  Finset.prod_nonneg fun x _ => height_nonneg (u x)

theorem chartHeightProd_le_one (u : I → Amb d) : chartHeightProd u ≤ 1 :=
  Finset.prod_le_one₀ (fun x _ => height_nonneg (u x)) (fun x _ => height_le_one (u x))

theorem chartHeightProd_zero (u : I → Amb d) (h : ∃ x, 1 ≤ ‖u x‖) :
    chartHeightProd u = 0 := by
  obtain ⟨x, hx⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ x) (height_eq_zero (u x) hx)

theorem chartMeanHeight_pos [Zero I] (u : I → Amb d) (hu : ∀ x, ‖u x‖ < 1) :
    0 < chartMeanHeight u := by
  let : Nonempty I := ⟨0⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun x _ => (height_pos_iff (u x)).mpr (hu x)) Finset.univ_nonempty)

theorem mean_chartField_first (u : I → Amb d) :
    mean (chartField u) 0 = chartMeanHeight u := by
  simp [chartField, chartMeanHeight, mean, height, WithLp.ofLp_sum, Finset.sum_apply]

theorem mean_chartField_tail (u : I → Amb d) : tail (mean (chartField u)) = mean u := by
  ext j
  change (mean (chartField u)) j.succ = _
  simp [chartField, mean, driftChart, WithLp.ofLp_sum, Finset.sum_apply]

theorem mean_rotate (R : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1)) (q : I → Amb (d + 1)) :
    mean (fun x => R (q x)) = R (mean q) := by
  simp [mean, map_sum]

theorem mean_chartField_gauge [Zero I] [DecidableEq I] (z : Free I d) :
    mean (chartField (gauge z)) = chartMeanHeight (gauge z) • (pole d : Amb (d + 1)) := by
  generalize hg : gauge z = u
  have hu : mean u = 0 := hg ▸ mean_gauge z
  have ht := mean_chartField_tail u
  rw [hu] at ht
  rw [← cons_tail (mean (chartField u)), mean_chartField_first, ht]
  ext i
  exact Fin.cases (by simp [pole]) (fun j => by simp [pole, Fin.succ_ne_zero]) i

theorem cap_chartField (ε : ℝ) (u : I → Amb d) :
    cap ε (pole d : Amb (d + 1)) (mean (chartField u)) =
      chartMeanHeight u ^ 2 * max 0 (chartMeanHeight u - ε⁻¹ * ‖mean u‖) := by
  rw [cap, inner_pole, norm_projection_pole, mean_chartField_tail, mean_chartField_first,
    max_eq_right (chartMeanHeight_nonneg u)]

theorem free_norm_le [Zero I] [DecidableEq I] (z : Free I d) (b : Amb d)
    (h : ∀ x : I, ‖gaugeEquiv I d (z, b) x‖ ≤ 1) : ‖z‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro p
  let u := gaugeEquiv I d (z, b)
  have hp := congrArg (fun a : Free I d × Amb d => a.1 p)
    ((gaugeEquiv I d).symm_apply_apply (z, b))
  change u p.1 p.2 - u 0 p.2 = z p at hp
  rw [← hp]
  have h1 := (PiLp.norm_apply_le (u p.1) p.2).trans (h p.1)
  have h2 := (PiLp.norm_apply_le (u 0) p.2).trans (h 0)
  calc
    _ ≤ ‖u p.1 p.2‖ + ‖u 0 p.2‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

def rotatedChart (a : Sph (d + 1)) (u : I → Amb d) (x : I) : Amb (d + 1) :=
  rotation a (chartField u x)

private theorem measurable_rotation_eval {X : Type*} [MeasurableSpace X]
    {a : X → Sph (d + 1)} {v : X → Amb (d + 1)} (ha : Measurable a) (hv : Measurable v) :
    Measurable (fun x => rotation (a x) (v x)) := by
  let R : Sph (d + 1) × Amb (d + 1) → Amb (d + 1) := fun p => rotation p.1 p.2
  let g : X → Sph (d + 1) × Amb (d + 1) := fun x => (a x, v x)
  have hR : Measurable R := measurable_rotation
  have hg : Measurable g := ha.prodMk hv
  intro s hs
  change MeasurableSet (g ⁻¹' (R ⁻¹' s))
  exact hg (hR hs)

omit [Fintype I] in
theorem measurable_rotatedChart :
    Measurable (fun p : Sph (d + 1) × (I → Amb d) => rotatedChart p.1 p.2) := by
  let X := Sph (d + 1) × (I → Amb d)
  let a : X → Sph (d + 1) := Prod.fst
  let v (x : I) : X → Amb (d + 1) := fun p => driftChart (p.2 x)
  have ha : Measurable a := measurable_fst
  have hv (x : I) : Measurable (v x) :=
    continuous_chart.measurable.comp ((measurable_pi_apply x).comp measurable_snd)
  have h (x : I) : Measurable (fun p => rotation (a p) (v x p)) :=
    measurable_rotation_eval ha (hv x)
  change Measurable (fun p : X => fun x : I => rotation (a p) (v x p))
  exact measurable_pi_iff.mpr h

omit [Fintype I] in
theorem continuous_rotatedChart (a : Sph (d + 1)) :
    Continuous (rotatedChart a : (I → Amb d) → I → Amb (d + 1)) :=
  continuous_pi fun x => (rotation a).continuous.comp
    (continuous_chart.comp (continuous_apply x))

variable [Zero I] [DecidableEq I]

def sliceDensity (z : Free I d) : ℝ :=
  chartMeanHeight (gauge z) ^ (d + 3) * chartHeightProd (gauge z)

theorem sliceDensity_nonneg (z : Free I d) : 0 ≤ sliceDensity z :=
  mul_nonneg (pow_nonneg (chartMeanHeight_nonneg _) _) (chartHeightProd_nonneg _)

theorem continuous_sliceDensity : Continuous (sliceDensity : Free I d → ℝ) :=
  ((continuous_chartMeanHeight.comp continuous_gauge).pow _).mul
    (continuous_chartHeightProd.comp continuous_gauge)

theorem integrable_sliceDensity : Integrable (sliceDensity : Free I d → ℝ) := by
  apply continuous_sliceDensity.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Free I d) 2)
  intro z hz
  have hx : ∃ x : I, 1 ≤ ‖gauge z x‖ := by
    by_contra! h
    apply hz
    rw [mem_closedBall, dist_zero_right]
    apply free_norm_le z 0
    intro x
    simpa [gaugeEquiv_apply] using (h x).le
  simp [sliceDensity, chartHeightProd_zero _ hx]

end

end SigmaModel.DriftMeanCoordinates

