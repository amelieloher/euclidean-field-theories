module

public import KPZ.Proofs.Foundations.Bridge.Schauder
public import KPZ.Proofs.Foundations.Bridge.Coefficients
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import KPZ.Proofs.Common.TorusNorm

/-!
# Almost sure convergence of the bridge series

The level bound and Borel–Cantelli argument adapt ElboimSly's
`abs_sum_schauder_le` and `ae_summable_levelMax` to continuous planar paths.
-/

namespace KPZ.Foundations.Bridge

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

noncomputable section

public def levelMax (g : ℕ → Plane) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (2 ^ n) => ‖g (levelIndex ⟨n,k⟩)‖)

public theorem norm_le_levelMax (g : ℕ → Plane) (n : ℕ) (k : Fin (2 ^ n)) :
    ‖g (levelIndex ⟨n,k⟩)‖ ≤ levelMax g n :=
  Finset.le_sup' (fun k : Fin (2 ^ n) => ‖g (levelIndex ⟨n,k⟩)‖) (Finset.mem_univ k)

public theorem levelMax_nonneg (g : ℕ → Plane) (n : ℕ) : 0 ≤ levelMax g n :=
  (norm_nonneg _).trans (norm_le_levelMax g n ⟨0, by positivity⟩)

private theorem measure_levelMax_gt (n : ℕ) :
    coefficientMeasure {g | 4 * ((n : ℝ) + 1) < levelMax g n} ≤
      ENNReal.ofReal (4 * Real.exp (-2) * (2 * Real.exp (-2)) ^ n) := by
  set a : ℝ := 2 * ((n : ℝ) + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  let bad (p : Fin (2 ^ n) × Fin 2) : Set (ℕ → Plane) :=
    {g | a < |g (levelIndex ⟨n,p.1⟩) p.2|}
  have hsub : {g | 4 * ((n : ℝ) + 1) < levelMax g n} ⊆ ⋃ p, bad p := by
    intro g hg
    by_contra hn
    have hbound (k : Fin (2 ^ n)) : ‖g (levelIndex ⟨n,k⟩)‖ ≤ 2 * a :=
      KPZ.norm_le_two_mul ha0 fun i => le_of_not_gt fun h =>
        hn (Set.mem_iUnion.2 ⟨(k,i), h⟩)
    have hm : levelMax g n ≤ 2 * a :=
      (Finset.sup'_le_iff _ _).2 fun k _ => hbound k
    exact (not_lt_of_ge (by rwa [ha, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at hm)) hg
  have hexp : Real.exp (-(a ^ 2 / 2)) ≤ Real.exp (-2) * Real.exp (-2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [ha]
    nlinarith
  calc coefficientMeasure _ ≤ coefficientMeasure (⋃ p, bad p) := measure_mono hsub
    _ ≤ ∑ p, coefficientMeasure (bad p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin (2 ^ n) × Fin 2, ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) :=
      Finset.sum_le_sum fun p _ => bridge_gaussian_tail (coefficient_hasLaw _ _) ha0
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * 2 * (2 * Real.exp (-(a ^ 2 / 2)))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc (2 : ℝ) ^ n * 2 * (2 * Real.exp (-(a ^ 2 / 2)))
          ≤ 2 ^ n * 2 * (2 * (Real.exp (-2) * Real.exp (-2) ^ n)) := by gcongr
        _ = _ := by rw [mul_pow]; ring

public theorem ae_levelMax :
    ∀ᵐ g ∂coefficientMeasure, ∀ᶠ n in atTop, levelMax g n ≤ 4 * ((n : ℝ) + 1) := by
  let r : ℝ := 2 * Real.exp (-2)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    dsimp [r]
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 2)]
    linarith
  have hs : Summable fun n : ℕ => 4 * Real.exp (-2) * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hfin : (∑' n : ℕ, coefficientMeasure {g | 4 * ((n : ℝ) + 1) < levelMax g n}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum measure_levelMax_gt)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with g hg
  exact hg.mono fun _ hn => le_of_not_gt hn

public theorem summable_weighted_levelMax (g : ℕ → Plane)
    (hg : ∀ᶠ n in atTop, levelMax g n ≤ 4 * ((n : ℝ) + 1))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q * (Real.sqrt 2)⁻¹ < 1) :
    Summable fun n => schauderAmp n * levelMax g n * q ^ n := by
  let r := q * (Real.sqrt 2)⁻¹
  have hr0 : 0 ≤ r := mul_nonneg hq0 (by positivity)
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs : Summable fun n : ℕ => 2 * ((n : ℝ) + 1) * r ^ n := by
    refine ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      (summable_geometric_of_norm_lt_one hr)).mul_left 2 |>.congr fun n => ?_
    simp only [pow_one]
    ring
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hg] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (schauderAmp_pos n).le
    (levelMax_nonneg g n)) (pow_nonneg hq0 _))]
  calc schauderAmp n * levelMax g n * q ^ n
      ≤ schauderAmp n * (4 * ((n : ℝ) + 1)) * q ^ n := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn (schauderAmp_pos n).le) (pow_nonneg hq0 _)
    _ = _ := by rw [schauderAmp, show r ^ n = _ by exact mul_pow _ _ _]; ring

public theorem level_partial_bound (g : ℕ → Plane) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ m ∈ s, (levelIndex.symm m).1 = n) :
    ‖∑ m ∈ s, schauderPath (m + 1) (g m)‖ ≤ schauderAmp n * levelMax g n := by
  have hb : 0 ≤ schauderAmp n * levelMax g n :=
    mul_nonneg (schauderAmp_pos n).le (levelMax_nonneg _ _)
  apply (ContinuousMap.norm_le _ hb).2
  intro t
  classical
  simp only [ContinuousMap.sum_apply]
  have hm (m : ℕ) (hm : m ∈ s) :
      ∃ k : Fin (2 ^ n), m = levelIndex ⟨n,k⟩ := by
    have h := levelIndex.apply_symm_apply m
    cases hp : levelIndex.symm m with
    | mk l k =>
      have he : l = n := by simpa only [hp] using hs m hm
      subst l
      exact ⟨k, by simpa only [hp] using h.symm⟩
  by_cases h : ∃ m ∈ s, schauder (m + 1) t ≠ 0
  · obtain ⟨m, hms, hmz⟩ := h
    obtain ⟨k, rfl⟩ := hm m hms
    rw [Finset.sum_eq_single_of_mem _ hms]
    · change ‖schauder (levelIndex ⟨n,k⟩ + 1) t • g (levelIndex ⟨n,k⟩)‖ ≤ _
      rw [schauder_levelIndex, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (schauder_nonneg _ _ _)]
      exact mul_le_mul (schauder_le_amp _ _ _) (norm_le_levelMax _ _ _) (norm_nonneg _)
        (schauderAmp_pos _).le
    · intro m' hm's hne
      obtain ⟨k', rfl⟩ := hm m' hm's
      change schauder (levelIndex ⟨n,k'⟩ + 1) t • g (levelIndex ⟨n,k'⟩) = 0
      rw [schauder_levelIndex, show levelSchauder n k' t = 0 from by
        by_contra hz
        rw [schauder_levelIndex] at hmz
        exact hne (congrArg (fun k : Fin (2 ^ n) => levelIndex ⟨n,k⟩)
          (Fin.ext (schauder_unique hz hmz))), zero_smul]
  · have hz : ∀ m ∈ s, (schauderPath (m + 1) (g m)) t = 0 := by
      intro m hms
      change schauder (m + 1) t • g m = 0
      rw [show schauder (m + 1) t = 0 from not_not.mp fun h' => h ⟨m,hms,h'⟩, zero_smul]
    rw [Finset.sum_eq_zero hz, norm_zero]
    exact hb

public theorem ae_summable_schauderPath :
    ∀ᵐ g ∂coefficientMeasure, Summable (fun m => schauderPath (m + 1) (g m)) := by
  classical
  filter_upwards [ae_levelMax] with g hg
  have hq : (Real.sqrt 2)⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw : Summable (fun n => schauderAmp n * levelMax g n) := by
    simpa only [one_pow, mul_one] using summable_weighted_levelMax g hg 1 zero_le_one
      (by simpa only [one_mul] using hq)
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hw ε hε
  let lev (m : ℕ) := (levelIndex.symm m).1
  let cut := s.biUnion fun n => Finset.univ.image fun k : Fin (2 ^ n) => levelIndex ⟨n,k⟩
  refine ⟨cut, fun t ht => ?_⟩
  have hd : Disjoint (t.image lev) s := by
    rw [Finset.disjoint_left]
    intro n hn hns
    obtain ⟨m, hmt, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.disjoint_left.mp ht hmt
    refine Finset.mem_biUnion.mpr ⟨lev m, hns, Finset.mem_image.mpr ?_⟩
    exact ⟨(levelIndex.symm m).2, Finset.mem_univ _, levelIndex.apply_symm_apply m⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem lev hm)]
  calc ‖∑ n ∈ t.image lev, ∑ m ∈ t with lev m = n, schauderPath (m + 1) (g m)‖
      ≤ ∑ n ∈ t.image lev, schauderAmp n * levelMax g n :=
    norm_sum_le_of_le _ fun n _ => level_partial_bound g n _ fun m hm =>
      (Finset.mem_filter.mp hm).2
    _ ≤ ‖∑ n ∈ t.image lev, schauderAmp n * levelMax g n‖ := le_abs_self _
    _ < ε := hs _ hd

public theorem aemeasurable_levyCiesielski : AEMeasurable levyCiesielski coefficientMeasure := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun N g =>
    ∑ m ∈ Finset.range N, schauderPath (m + 1) (g m)) (fun N => ?_) ?_
  · apply Measurable.aemeasurable
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    simp only [ContinuousMap.sum_apply]
    apply Finset.measurable_sum
    intro m _
    change Measurable (fun g : ℕ → Plane => schauder (m + 1) t • g m)
    exact (measurable_pi_apply m : Measurable (fun g : ℕ → Plane => g m)).const_smul (schauder (m + 1) t)
  · filter_upwards [ae_summable_schauderPath] with g hg
    exact hg.hasSum.tendsto_sum_nat

end

end KPZ.Foundations.Bridge
