module

public import KPZ.Statements.Foundations.Bridge
import KPZ.Proofs.Foundations.Bridge.Convergence

/-!
# Hölder regularity of the standard bridge

Interpolate the uniform and Lipschitz bounds at each level, then sum the Hölder constants.
-/

namespace KPZ.Foundations

open Bridge MeasureTheory Filter
open scoped unitInterval NNReal ENNReal Topology

noncomputable section

private def levelPath (g : ℕ → Plane) (n : ℕ) : C(unitInterval, Plane) :=
  ∑ k : Fin (2 ^ n), schauderPath (levelIndex ⟨n,k⟩ + 1) (g (levelIndex ⟨n,k⟩))

private theorem levelPath_apply (g : ℕ → Plane) (n : ℕ) (s : unitInterval) :
    levelPath g n s =
      ∑ k : Fin (2 ^ n), levelSchauder n k s • g (levelIndex ⟨n,k⟩) := by
  simp only [levelPath, ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by
    change schauder (levelIndex ⟨n,k⟩ + 1) s • g (levelIndex ⟨n,k⟩) = _
    rw [schauder_levelIndex]

private theorem levelPath_norm (g : ℕ → Plane) (n : ℕ) :
    ‖levelPath g n‖ ≤ schauderAmp n * levelMax g n := by
  classical
  unfold levelPath
  let e (k : Fin (2 ^ n)) := levelIndex ⟨n,k⟩
  have he : Function.Injective e := fun _ _ h => by
    have hh := levelIndex.injective h
    cases hh
    rfl
  change ‖∑ k : Fin (2 ^ n), schauderPath (e k + 1) (g (e k))‖ ≤ _
  rw [← Finset.sum_image (f := fun m => schauderPath (m + 1) (g m))
    (fun _ _ _ _ h => he h)]
  apply level_partial_bound
  intro m hm
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
  change (levelIndex.symm (levelIndex ⟨n,k⟩)).1 = _
  rw [levelIndex.symm_apply_apply]

private theorem levelSchauder_diff (n k : ℕ) (s t : ℝ) :
    |levelSchauder n k s - levelSchauder n k t| ≤
      schauderAmp n * (2 * (2 : ℝ) ^ n * |s - t|) := by
  unfold levelSchauder
  rw [← mul_sub, abs_mul, abs_of_nonneg (schauderAmp_pos n).le]
  apply mul_le_mul_of_nonneg_left _ (schauderAmp_pos n).le
  unfold tent
  calc |max 0 (1 - |2 * (2 ^ n * s - k) - 1|) -
        max 0 (1 - |2 * (2 ^ n * t - k) - 1|)|
      ≤ |(1 - |2 * (2 ^ n * s - (k : ℝ)) - 1|) -
        (1 - |2 * (2 ^ n * t - k) - 1|)| := by
          exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
    _ = abs (|2 * (2 ^ n * t - (k : ℝ)) - 1| - |2 * (2 ^ n * s - k) - 1|) := by
      congr 1
      ring
    _ ≤ |(2 * (2 ^ n * t - (k : ℝ)) - 1) - (2 * (2 ^ n * s - k) - 1)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = _ := by
      rw [show (2 * (2 ^ n * t - (k : ℝ)) - 1) - (2 * (2 ^ n * s - k) - 1) =
        -(2 * 2 ^ n) * (s - t) by ring, abs_mul, abs_neg, abs_of_nonneg (by positivity)]

private theorem levelPath_diff (g : ℕ → Plane) (n : ℕ) (s t : unitInterval) :
    ‖levelPath g n s - levelPath g n t‖ ≤
      2 * (schauderAmp n * levelMax g n) * min 1 (2 * (2 : ℝ) ^ n * dist s t) := by
  rw [mul_min_of_nonneg _ _ (by positivity [levelMax_nonneg g n, (schauderAmp_pos n).le])]
  apply le_min
  · have hs := (ContinuousMap.norm_coe_le_norm (levelPath g n) s).trans (levelPath_norm g n)
    have ht := (ContinuousMap.norm_coe_le_norm (levelPath g n) t).trans (levelPath_norm g n)
    linarith [norm_sub_le (levelPath g n s) (levelPath g n t)]
  classical
  let support (u : unitInterval) := Finset.univ.filter fun k : Fin (2 ^ n) =>
    levelSchauder n k u ≠ 0
  let S := support s ∪ support t
  have hc (u : unitInterval) : (support u).card ≤ 1 :=
    Finset.card_le_one.2 fun k hk l hl =>
      Fin.ext (schauder_unique (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2)
  have hcS : S.card ≤ 2 := (Finset.card_union_le _ _).trans (by have := hc s; have := hc t; omega)
  let d (k : Fin (2 ^ n)) :=
    (levelSchauder n k s - levelSchauder n k t) • g (levelIndex ⟨n,k⟩)
  have hz (k : Fin (2 ^ n)) (hk : k ∉ S) : d k = 0 := by
    simp only [S, support, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_not] at hk
    simp only [d, hk.1, hk.2, sub_zero, zero_smul]
  rw [levelPath_apply, levelPath_apply, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  change ‖∑ k, d k‖ ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hz k hk)]
  let B := schauderAmp n * (2 * (2 : ℝ) ^ n * dist s t) * levelMax g n
  have hB : 0 ≤ B := by dsimp [B]; positivity [levelMax_nonneg g n, (schauderAmp_pos n).le]
  calc
    ‖∑ k ∈ S, d k‖ ≤ ∑ _k ∈ S, B := by
      apply norm_sum_le_of_le
      intro k _
      dsimp [d, B]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (levelSchauder_diff n k s t) (norm_le_levelMax _ _ _) (norm_nonneg _)
        (mul_nonneg (schauderAmp_pos n).le (by positivity))
    _ = (S.card : ℝ) * B := by simp
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcS) hB
    _ = _ := by dsimp [B]; ring

private theorem min_one_le_rpow {x β : ℝ} (hx : 0 ≤ x) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    min 1 x ≤ x ^ β := by
  rcases le_total x 1 with h | h
  · simpa only [min_eq_right h, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hx h hβ hβ'
  · simpa only [min_eq_left h, Real.one_rpow] using Real.rpow_le_rpow zero_le_one h hβ

private theorem hasSum_levelPath (g : ℕ → Plane)
    (hg : Summable (fun m => schauderPath (m + 1) (g m))) :
    HasSum (levelPath g) (levyCiesielski g) := by
  exact (levelIndex.hasSum_iff.mpr hg.hasSum).sigma (fun n => hasSum_fintype _)

private theorem holder_of_levelMax (β : ℝ≥0) (hβ : β < 1 / 2) (g : ℕ → Plane)
    (hg : ∀ᶠ n in atTop, levelMax g n ≤ 4 * ((n : ℝ) + 1))
    (hs : Summable (fun m => schauderPath (m + 1) (g m))) :
    ∃ K : ℝ≥0, HolderWith K β (fun t : unitInterval => levyCiesielski g t) := by
  let q := (2 : ℝ) ^ (β : ℝ)
  let w (n : ℕ) := (2 * q) * (schauderAmp n * levelMax g n * q ^ n)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast hβ)
  have hws : Summable w := (summable_weighted_levelMax g hg q hq0 (by
    rw [mul_inv_lt_iff₀ (by positivity : 0 < Real.sqrt 2), one_mul]
    exact hq)).mul_left _
  have hwn (n) : 0 ≤ w n := by
    dsimp [w]; positivity [levelMax_nonneg g n, (schauderAmp_pos n).le]
  let K : ℝ≥0 := ⟨∑' n, w n, tsum_nonneg hwn⟩
  refine ⟨K, fun s t => ?_⟩
  have hd := (hasSum_levelPath g hs).tendsto_sum_nat
  have he (u : unitInterval) :=
    ((show Continuous (fun b : C(unitInterval, Plane) => b u) by fun_prop).tendsto _).comp hd
  have hlim := ((he s).sub (he t)).norm
  have hbound (n : ℕ) : ‖levelPath g n s - levelPath g n t‖ ≤ w n * dist s t ^ (β : ℝ) := by
    refine (levelPath_diff g n s t).trans ?_
    have hb : (β : ℝ) ≤ 1 := by
      have hh : (β : ℝ) < 1 / 2 := by exact_mod_cast hβ
      linarith
    have hm := min_one_le_rpow (by positivity : 0 ≤ 2 * (2 : ℝ) ^ n * dist s t)
      β.coe_nonneg hb
    refine (mul_le_mul_of_nonneg_left hm
      (by positivity [levelMax_nonneg g n, (schauderAmp_pos n).le])).trans_eq ?_
    rw [Real.mul_rpow (by positivity) dist_nonneg, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (↑n : ℝ),
      Real.rpow_mul_natCast (by norm_num)]
    unfold w q
    ring
  have hreal : dist (levyCiesielski g s) (levyCiesielski g t) ≤ (K : ℝ) * dist s t ^ (β : ℝ) := by
    rw [dist_eq_norm]
    refine le_of_tendsto_of_tendsto' hlim (hws.hasSum.tendsto_sum_nat.mul_const _) fun N => ?_
    simp only [Function.comp_def, ContinuousMap.sum_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun n _ => hbound n
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem measurableSet_holder (β : ℝ≥0) :
    MeasurableSet {b : C(unitInterval, Plane) | ∃ K : ℝ≥0, HolderWith K β b} := by
  have he : {b : C(unitInterval, Plane) | ∃ K : ℝ≥0, HolderWith K β b} =
      ⋃ k : ℕ, {b : C(unitInterval, Plane) | HolderWith k β b} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨?_, fun ⟨k,hk⟩ => ⟨k,hk⟩⟩
    rintro ⟨K,hK⟩
    obtain ⟨k,hk⟩ := exists_nat_ge K
    exact ⟨k, fun s t => (hK s t).trans (by gcongr)⟩
  rw [he]
  refine MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  have hset : {b : C(unitInterval, Plane) | HolderWith k β b} =
      ⋂ s : unitInterval, ⋂ t : unitInterval,
        {b : C(unitInterval, Plane) | edist (b s) (b t) ≤ (k : ℝ≥0∞) * edist s t ^ (β : ℝ)} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, HolderWith, ENNReal.coe_natCast]
  rw [hset]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_le (Continuous.edist (by fun_prop) (by fun_prop)) continuous_const

public theorem stdBridgeRegularity : StdBridgeRegularity.Stmt := by
  refine ⟨ae_summable_schauderPath, fun β _ hβ => ?_⟩
  change ∀ᵐ b ∂coefficientMeasure.map levyCiesielski, ∃ K : ℝ≥0, HolderWith K β (fun t : unitInterval => b t)
  rw [ae_map_iff aemeasurable_levyCiesielski (measurableSet_holder β)]
  filter_upwards [ae_levelMax, ae_summable_schauderPath] with g hg hs
  exact holder_of_levelMax β hβ g hg hs

end

end KPZ.Foundations
