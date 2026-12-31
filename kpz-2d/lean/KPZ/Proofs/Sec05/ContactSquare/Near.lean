module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.ContactSquare.TorusVolume
public import KPZ.Proofs.Sec05.ContactSquare.Annealed
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic

/-!
# The exceptional center configurations

In Step 2 of the proof of Proposition 5.13, Cauchy–Schwarz against the union of close-center
events gives a factor `r`. The shifted logarithmic factors have uniformly
bounded moments in each pair of distinct center variables.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace KPZ.ContactSquare

/-- One center restricted to its torus cell and the localization ball. -/
@[expose] public noncomputable def centerBoxMeasure (l : ℝ≥0∞) (R : ℝ) : Measure Plane :=
  ((volume : Measure Plane).restrict (cell l)).restrict {x | torusNorm l x ≤ R}

public theorem centerBoxMeasure_upper {l : ℝ≥0∞} (hl : 0 < l) {R : ℝ} (hR : 0 < R) :
    centerBoxMeasure l R univ ≤ ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  unfold centerBoxMeasure
  rw [Measure.restrict_apply_univ]
  simpa only [sub_zero] using volume_torus_close_le hl 0 hR

private theorem centerBoxMeasure_lower {l : ℝ≥0∞} (hl : 1 ≤ l) {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal (1 / 16) ≤ centerBoxMeasure l R univ := by
  let S := ball (0 : Plane) (1 / 4)
  have hc : S ⊆ cell l := by
    intro x hx i
    rw [mem_ball, dist_zero_right] at hx
    have H := PiLp.norm_apply_le (p := 2) x i
    rw [Real.norm_eq_abs] at H
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (by linarith) |>.trans_le (by simpa using hl)
  have hR' : S ⊆ {x | torusNorm l x ≤ R} := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    have h := Metric.infDist_le_dist_of_mem (x := x) (WeightAux.zero_mem_lattice l)
    rw [dist_zero_right] at h
    change torusNorm l x ≤ _ at h
    exact h.trans (by linarith)
  have he : centerBoxMeasure l R S = volume S := by
    unfold centerBoxMeasure
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hR']
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hc]
  calc
    _ ≤ volume S := by
      unfold S
      rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 4 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_gt_three])
    _ = centerBoxMeasure l R S := he.symm
    _ ≤ _ := measure_mono (subset_univ _)

private theorem pair_map_product {k : ℕ} (ν : Measure Plane) [IsProbabilityMeasure ν]
    {i j : Fin k} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin k => ν)).map (fun X => (X i, X j)) = ν.prod ν := by
  have H := iIndepFun_pi (μ := fun _ : Fin k => ν)
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp (H.indepFun hij)
  change _ = (Measure.map (Function.eval i) (Measure.pi (fun _ : Fin k => ν))).prod
    (Measure.map (Function.eval j) (Measure.pi (fun _ : Fin k => ν))) at h
  rwa [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq] at h

private theorem pi_smul_const {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    (k : ℕ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin k => c • ν) = c ^ k • Measure.pi (fun _ : Fin k => ν) := by
  let : SigmaFinite (c • ν) := by
    rw [← ENNReal.coe_toNNReal hc, Measure.coe_nnreal_smul]
    infer_instance
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem shifted_close_prob {k : ℕ} {l : ℝ≥0∞} (hl : 1 ≤ l) {R : ℝ} (hR : 1 ≤ R)
    {ν : Measure Plane} [IsProbabilityMeasure ν]
    (hν : ν = (centerBoxMeasure l R univ)⁻¹ • centerBoxMeasure l R)
    {i j : Fin k} (hij : i ≠ j) (a : Plane) {h : ℝ} (hh : 0 < h) :
    (Measure.pi (fun _ : Fin k => ν)) {X | torusNorm l (X i - X j + a) ≤ h} ≤
      ENNReal.ofReal (64 * Real.pi * h ^ 2) := by
  let S := {p : Plane × Plane | torusNorm l (p.1 - p.2 + a) ≤ h}
  have hS : MeasurableSet S := measurableSet_le
    ((Metric.continuous_infDist_pt (lattice l)).measurable.comp
      ((measurable_fst.sub measurable_snd).add measurable_const)) measurable_const
  have hf : Measurable (fun X : Fin k → Plane => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  change (Measure.pi (fun _ : Fin k => ν)) ((fun X => (X i, X j)) ⁻¹' S) ≤ _
  rw [← Measure.map_apply hf hS, pair_map_product ν hij, Measure.prod_apply_symm hS]
  have hinv : (centerBoxMeasure l R univ)⁻¹ ≤ 16 := by
    have H := ENNReal.inv_le_inv.mpr (centerBoxMeasure_lower hl hR)
    exact H.trans_eq (by rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num)
  calc
    _ ≤ ∫⁻ _y : Plane, ENNReal.ofReal (64 * Real.pi * h ^ 2) ∂ν := by
      apply lintegral_mono
      intro y
      change ν {x | torusNorm l (x - y + a) ≤ h} ≤ _
      rw [hν, Measure.smul_apply]
      have hset : {x : Plane | torusNorm l (x - y + a) ≤ h} =
          {x : Plane | torusNorm l (x - (y - a)) ≤ h} := by
        ext x
        have he : x - y + a = x - (y - a) := by abel
        simp only [mem_ofPred_eq, he]
      rw [hset]
      calc
        _ ≤ 16 * ENNReal.ofReal (4 * Real.pi * h ^ 2) :=
          mul_le_mul' hinv ((Measure.restrict_le_self _).trans
            (volume_torus_close_le (zero_lt_one.trans_le hl) (y - a) hh))
        _ = _ := by
          rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
          congr 1
          ring
    _ = _ := by simp

/-- A union of center distance constraints costs one power of `r` after multiplying
by any fixed number of shifted endpoint factors on distinct pairs of centers. -/
public theorem near_center_product (η : Mollifier) (k N : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {d v : ℝ}, WeakCoupling η (2 * Real.pi) d v →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → ∀ {R r : ℝ}, 1 ≤ R → 0 < r →
    ∀ a b : Fin N → Fin k, (∀ j, a j ≠ b j) → ∀ shift : Fin N → Plane,
    let μ := Measure.pi fun _ : Fin k => centerBoxMeasure l R
    let Near := {Y : Fin k → Plane | ∃ i j, i ≠ j ∧ torusNorm l (Y i - Y j) ≤ 10 * r}
    (∫⁻ Y in Near, ∏ j, ENNReal.ofReal
      (gammaFactor η d v (min (torusNorm l (Y (a j) - Y (b j) + shift j)) 1)) ∂μ) ≤
        C * ENNReal.ofReal (R ^ (2 * k) * r) := by
  let B : ℝ := 64 * Real.pi
  let F : ℝ≥0∞ := 1 + N * (ENNReal.ofReal (((2 * N).factorial : ℝ) * Real.exp 1) *
    (1 + 6 * ENNReal.ofReal B))
  let C : ℝ≥0∞ := (ENNReal.ofReal (4 * Real.pi)) ^ k *
    (F ^ (1 / 2 : ℝ) * ((k : ℝ≥0∞) ^ 2 * ENNReal.ofReal (100 * B)) ^ (1 / 2 : ℝ))
  refine ⟨C, ?_, ?_⟩
  · unfold C F
    finiteness
  intro d v hw l hl R r hR hr a b hab shift μ Near
  let mass := centerBoxMeasure l R univ
  let ν := mass⁻¹ • centerBoxMeasure l R
  have hmass₀ : mass ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 16)).trans_le
    (centerBoxMeasure_lower hl hR))
  have hmassf : mass ≠ ⊤ := ne_of_lt
    ((centerBoxMeasure_upper (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hR)).trans_lt
      ENNReal.ofReal_lt_top)
  let : IsProbabilityMeasure ν := ⟨by rw [Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hmass₀ hmassf]⟩
  let π := Measure.pi fun _ : Fin k => ν
  let W (j : Fin N) (Y : Fin k → Plane) := ENNReal.ofReal
    (gammaFactor η d v (min (torusNorm l (Y (a j) - Y (b j) + shift j)) 1))
  have hW (j) : Measurable (W j) := by
    let D (Y : Fin k → Plane) := torusNorm l (Y (a j) - Y (b j) + shift j)
    have hD : Measurable D := (Metric.continuous_infDist_pt (lattice l)).measurable.comp
      (((measurable_pi_apply (a j)).sub (measurable_pi_apply (b j))).add measurable_const)
    exact (measurable_const.add (measurable_const.mul
      ((measurable_const.div ((hD.min measurable_const).max measurable_const)).log))).ennreal_ofReal
  have hM (j) :
      (∫⁻ Y, (W j Y ^ (2 : ℕ)) ^ N ∂π) ≤
        ENNReal.ofReal (((2 * N).factorial : ℝ) * Real.exp 1) * (1 + 6 * ENNReal.ofReal B) := by
    let D (Y : Fin k → Plane) := torusNorm l (Y (a j) - Y (b j) + shift j)
    have hD : Measurable D := (Metric.continuous_infDist_pt (lattice l)).measurable.comp
      (((measurable_pi_apply (a j)).sub (measurable_pi_apply (b j))).add measurable_const)
    have H (h : ℝ) (hdh : d ≤ h) (hh : h ≤ 1) :
        π {Y | D Y ≤ h} ≤ ENNReal.ofReal (B * h ^ 2 * gammaFactor η d v h) := by
      apply (shifted_close_prob hl hR rfl (hab j) (shift j) (hw.d_pos.trans_le hdh)).trans
      apply ENNReal.ofReal_le_ofReal
      exact le_mul_of_one_le_right (by positivity [Real.pi_pos]) (KPZ.one_le_gammaFactor hw hh)
    have h := gammaFactor_moments_of_small_balls π hD hw (by positivity [Real.pi_pos]) H (2 * N)
    simp_rw [← pow_mul, W, ← ENNReal.ofReal_pow (zero_le_one.trans (
      KPZ.one_le_gammaFactor hw (min_le_right _ _)))]
    simpa only [measure_univ] using h
  have hprod : (∫⁻ Y, (∏ j, W j Y) ^ (2 : ℝ) ∂π) ≤ F := by
    simp_rw [ENNReal.rpow_two, ← Finset.prod_pow]
    have h := lintegral_finset_product_le π (Finset.univ : Finset (Fin N)) (fun j Y => W j Y ^ (2 : ℕ))
      (fun j _ => (hW j).pow_const _) _ (by simpa only [Finset.card_univ, Fintype.card_fin] using
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hM j))
    simpa only [F, measure_univ, Finset.card_univ, Fintype.card_fin] using h
  have hNear : MeasurableSet Near := by
    change MeasurableSet {Y : Fin k → Plane | ∃ i j, i ≠ j ∧ torusNorm l (Y i - Y j) ≤ 10 * r}
    rw [show {Y : Fin k → Plane | ∃ i j, i ≠ j ∧ torusNorm l (Y i - Y j) ≤ 10 * r} =
      ⋃ i : Fin k, ⋃ j : Fin k, {Y | i ≠ j ∧ torusNorm l (Y i - Y j) ≤ 10 * r} by
      ext Y; simp]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le
      ((Metric.continuous_infDist_pt (lattice l)).measurable.comp
        ((measurable_pi_apply i).sub (measurable_pi_apply j))) measurable_const)
  -- Compare the union to its finite family of pair constraints.
  have hN : π Near ≤ (k : ℝ≥0∞) ^ 2 * ENNReal.ofReal (100 * B * r ^ 2) := by
    let E (i j : Fin k) := {Y : Fin k → Plane | i ≠ j ∧ torusNorm l (Y i - Y j) ≤ 10 * r}
    have he : Near = ⋃ i : Fin k, ⋃ j : Fin k, E i j := by ext Y; simp [Near, E]
    have hE i j : π (E i j) ≤ ENNReal.ofReal (100 * B * r ^ 2) := by
      by_cases hij : i = j
      · simp [E, hij]
      · have ht := shifted_close_prob hl hR rfl hij 0 (h := 10 * r) (by positivity)
        simp only [add_zero] at ht
        change π {Y | torusNorm l (Y i - Y j) ≤ 10 * r} ≤ _ at ht
        have he' : 64 * Real.pi * (10 * r) ^ 2 = 100 * B * r ^ 2 := by dsimp only [B]; ring
        exact (measure_mono (show E i j ⊆ _ from fun _ hx => hx.2)).trans (he' ▸ ht)
    rw [he]
    calc
      _ ≤ ∑' i : Fin k, π (⋃ j : Fin k, E i j) := measure_iUnion_le _
      _ ≤ ∑' i : Fin k, ∑' j : Fin k, ENNReal.ofReal (100 * B * r ^ 2) :=
        ENNReal.tsum_le_tsum fun i => (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hE i))
      _ = _ := by simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
  have hScale : μ = mass ^ k • π := by
    have he : mass • ν = centerBoxMeasure l R := by
      dsimp only [ν]
      rw [smul_smul, ENNReal.mul_inv_cancel hmass₀ hmassf, one_smul]
    calc
      μ = Measure.pi (fun _ : Fin k => mass • ν) := by
        simp_rw [he]
        rfl
      _ = _ := pi_smul_const ν k hmassf
  let g := Near.indicator (1 : (Fin k → Plane) → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hNear
  have hgt : (∫⁻ Y, g Y ^ (2 : ℝ) ∂π) = π Near := by
    have he (Y) : g Y ^ (2 : ℝ) = g Y := by by_cases h : Y ∈ Near <;> simp [g, h]
    simp_rw [he]
    exact lintegral_indicator_one hNear
  have hholder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq π hholder
    (Finset.measurable_prod Finset.univ fun j _ => hW j).aemeasurable hg.aemeasurable
  have hind :
      (fun Y => (∏ j, W j Y) * g Y) = Near.indicator (fun Y => ∏ j, W j Y) := by
    funext Y
    by_cases h : Y ∈ Near <;> simp [g, h]
  change (∫⁻ Y in Near, ∏ j, W j Y ∂μ) ≤ _
  rw [← lintegral_indicator hNear, hScale, lintegral_smul_measure, ← hind]
  have hbox := centerBoxMeasure_upper (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hR)
  calc
    _ ≤ mass ^ k * (F ^ (1 / 2 : ℝ) *
        ((k : ℝ≥0∞) ^ 2 * ENNReal.ofReal (100 * B * r ^ 2)) ^ (1 / 2 : ℝ)) := by
      change mass ^ k * _ ≤ _
      gcongr
      exact hh.trans (by rw [hgt]; gcongr)
    _ ≤ (ENNReal.ofReal (4 * Real.pi * R ^ 2)) ^ k * (F ^ (1 / 2 : ℝ) *
        ((k : ℝ≥0∞) ^ 2 * ENNReal.ofReal (100 * B * r ^ 2)) ^ (1 / 2 : ℝ)) := by
      gcongr
    _ = _ := by
      have hR₀ : 0 ≤ R := zero_le_one.trans hR
      have hRpow : ENNReal.ofReal (R ^ 2) ^ k = ENNReal.ofReal (R ^ (2 * k)) := by
        rw [← ENNReal.ofReal_pow (sq_nonneg R), ← pow_mul]
      have hrpow : ENNReal.ofReal (r ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal r := by
        rw [ENNReal.ofReal_pow hr.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact ENNReal.pow_rpow_inv_natCast (by decide : (2 : ℕ) ≠ 0) _
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi), mul_pow, hRpow,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 100 * B),
        ← mul_assoc ((k : ℝ≥0∞) ^ 2) (ENNReal.ofReal (100 * B)),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hrpow,
        ENNReal.ofReal_mul (pow_nonneg hR₀ _)]
      unfold C
      simp only [one_div]
      ac_rfl

end KPZ.ContactSquare
