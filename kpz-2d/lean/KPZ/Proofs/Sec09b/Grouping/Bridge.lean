module

public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Foundations.BridgeTilt
import KPZ.Proofs.Foundations.BridgeTilt.Std
import KPZ.Proofs.Foundations.Bridge.Law
import Mathlib.Algebra.BigOperators.Fin

/-!
# The bridge tilt for a gradual translation

The covariance of the zero-to-zero bridge and the slopes on the two ramps give the
change of measure in Step 4 of the proof of Lemma 9.24.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Grouping

/-- The upwards ramp on `[u,a]` and the downwards ramp on `[b,w]`. -/
@[expose] public noncomputable def gradual (u a b w : ℝ) (x : Plane) : Path :=
  ⟨fun r => ((min a r - min u r) / (a - u) - (min w r - min b r) / (w - b)) • x, by
    fun_prop⟩

private noncomputable def frac (t r : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (r / t)

private theorem frac_val {t : ℝ} (ht : 0 < t) (r : ℝ) :
    (frac t r : ℝ) = min t (max 0 r) / t := by
  change max 0 (min 1 (r / t)) = _
  rw [← min_div_div_right ht.le, ← max_div_div_right ht.le, div_self ht.ne', zero_div,
    max_min_distrib_left, max_eq_right zero_le_one]

private theorem bridge_eval_form {t : ℝ} (b : C(unitInterval, Plane)) (r : ℝ) :
    bridgePath 0 t 0 0 b r = Real.sqrt t • b (frac t r) := by
  simp [bridgePath, frac]

private theorem bridge_path_measurable (t : ℝ) : Measurable (bridgePath 0 t 0 0) := by
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  simp only [bridge_eval_form]
  exact (ContinuousMap.measurable_eval (Y := Plane) (frac t r)).const_smul (Real.sqrt t)

private instance bridge_prob (t : ℝ) : IsProbabilityMeasure (bridge 0 t 0 0) := by
  let := Foundations.stdBridge.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff (bridge_path_measurable t).aemeasurable).2 inferInstance

private theorem coord_measurable (r : ℝ) (i : Fin 2) :
    Measurable (fun X : Path => X r i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable.comp
    (ContinuousMap.measurable_eval r)

private theorem bridge_coord_memLp (t r : ℝ) (i : Fin 2) :
    MemLp (fun X : Path => X r i) 2 (bridge 0 t 0 0) := by
  rw [bridge, memLp_map_measure_iff
    (coord_measurable r i).aestronglyMeasurable
    (bridge_path_measurable t).aemeasurable]
  simpa only [Function.comp_def, bridge_eval_form, PiLp.smul_apply, smul_eq_mul] using
    (Foundations.BridgeTilt.memLp_coord Foundations.stdBridge (frac t r) i).const_mul (Real.sqrt t)

private theorem bridge_integral_coord (t r : ℝ) (i : Fin 2) :
    ∫ X, X r i ∂bridge 0 t 0 0 = 0 := by
  rw [bridge, integral_map (bridge_path_measurable t).aemeasurable
    (coord_measurable r i).aestronglyMeasurable]
  simp only [bridge_eval_form, PiLp.smul_apply, smul_eq_mul, integral_const_mul,
    Foundations.BridgeTilt.integral_coord Foundations.stdBridge, mul_zero]

private theorem bridge_integral_eval (t r : ℝ) : ∫ X, X r ∂bridge 0 t 0 0 = 0 := by
  ext i
  rw [eval_integral_piLp (fun i => (bridge_coord_memLp t r i).integrable one_le_two),
    bridge_integral_coord]
  rfl

private noncomputable def clipped (t r : ℝ) : ℝ := min t (max 0 r)

private noncomputable def kernel (t q r : ℝ) : ℝ :=
  min (clipped t q) (clipped t r) - clipped t q * clipped t r / t

private theorem bridge_integral_coord_mul {t : ℝ} (ht : 0 < t) (q r : ℝ) (i j : Fin 2) :
    ∫ X, X q i * X r j ∂bridge 0 t 0 0 = if i = j then kernel t q r else 0 := by
  have hm : Measurable (fun X : Path => X q i * X r j) :=
    (coord_measurable q i).mul (coord_measurable r j)
  rw [bridge, integral_map (bridge_path_measurable t).aemeasurable hm.aestronglyMeasurable]
  simp only [bridge_eval_form, PiLp.smul_apply, smul_eq_mul]
  have hcong (X : C(unitInterval, Plane)) :
      Real.sqrt t * X (frac t q) i * (Real.sqrt t * X (frac t r) j) =
        t * (X (frac t q) i * X (frac t r) j) := by
    calc _ = (Real.sqrt t) ^ 2 * (X (frac t q) i * X (frac t r) j) := by ring
         _ = _ := by rw [Real.sq_sqrt ht.le]
  simp only [hcong, integral_const_mul, Foundations.stdBridge.integral_coord_mul]
  split_ifs with h
  · rw [frac_val ht, frac_val ht, min_div_div_right ht.le]
    unfold kernel clipped
    field_simp
  · exact mul_zero t

private theorem bridge_inner_memLp (t r : ℝ) (y : Plane) :
    MemLp (fun X : Path => ⟪y, X r⟫_ℝ) 2 (bridge 0 t 0 0) := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
    memLp_finsetSum Finset.univ (fun i _ => (bridge_coord_memLp t r i).const_mul (y i))

private theorem bridge_integral_inner (t r : ℝ) (y : Plane) :
    ∫ X, ⟪y, X r⟫_ℝ ∂bridge 0 t 0 0 = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum _ (fun i _ =>
    ((bridge_coord_memLp t r i).integrable one_le_two).mul_const (y i))]
  simp only [integral_mul_const, bridge_integral_coord, zero_mul, Finset.sum_const_zero]

private theorem bridge_cov {t : ℝ} (ht : 0 < t) (q r : ℝ) (y : Plane) :
    ∫ X, ⟪y, X r⟫_ℝ • X q ∂bridge 0 t 0 0 = kernel t q r • y := by
  ext i
  have hi (j : Fin 2) : Integrable (fun X : Path => (⟪y, X r⟫_ℝ • X q) j) (bridge 0 t 0 0) :=
    ((bridge_inner_memLp t r y).integrable_mul (bridge_coord_memLp t q j)).congr
      (.of_forall fun _ => rfl)
  rw [eval_integral_piLp hi]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  have he (X : Path) (j : Fin 2) : X r j * y j * X q i = y j * (X q i * X r j) := by ring
  simp only [he]
  have hint (j : Fin 2) : Integrable (fun X : Path => y j * (X q i * X r j))
      (bridge 0 t 0 0) :=
    ((bridge_coord_memLp t q i).integrable_mul (bridge_coord_memLp t r j)).const_mul (y j)
  rw [integral_finsetSum _ (fun j _ => hint j)]
  simp only [integral_const_mul, bridge_integral_coord_mul ht, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp [mul_comm]

private theorem bridge_fin_cov {t : ℝ} (ht : 0 < t) {ι : Type} [Fintype ι]
    (r : ι → ℝ) (y : ι → Plane) (q : ℝ) :
    ∫ X, (∑ k, ⟪y k, X (r k)⟫_ℝ) • X q ∂bridge 0 t 0 0 =
      ∑ k, kernel t q (r k) • y k := by
  simp only [Finset.sum_smul]
  rw [integral_finsetSum]
  · simp only [bridge_cov ht]
  · intro j _
    apply integrable_piLp_iff.2
    intro i
    exact ((bridge_inner_memLp t (r j) (y j)).integrable_mul
      (bridge_coord_memLp t q i)).congr (.of_forall fun _ => rfl)

private theorem bridge_variance_from_cov {t : ℝ} {ι : Type} [Fintype ι]
    (r : ι → ℝ) (y : ι → Plane) (κ : Path)
    (hκ : ∀ q : ℝ, κ q = ∫ X, (∑ k, ⟪y k, X (r k)⟫_ℝ) • X q ∂bridge 0 t 0 0) :
    ∫ X, (∑ k, ⟪y k, X (r k)⟫_ℝ) ^ 2 ∂bridge 0 t 0 0 = ∑ k, ⟪y k, κ (r k)⟫_ℝ := by
  let f : Path → ℝ := fun X => ∑ k, ⟪y k, X (r k)⟫_ℝ
  have hf : MemLp f 2 (bridge 0 t 0 0) :=
    memLp_finsetSum _ fun k _ => bridge_inner_memLp t (r k) (y k)
  have he (k : ι) : ∫ X, f X * ⟪y k, X (r k)⟫_ℝ ∂bridge 0 t 0 0 = ⟪y k, κ (r k)⟫_ℝ := by
    have hi : Integrable (fun X => f X • X (r k)) (bridge 0 t 0 0) :=
      integrable_piLp_iff.2 fun i =>
        (hf.integrable_mul (bridge_coord_memLp t (r k) i)).congr (.of_forall fun _ => rfl)
    rw [hκ]
    have hmap := (innerSL ℝ (y k)).integral_comp_comm hi
    simpa only [Function.comp_def, innerSL_apply_apply, inner_smul_right,
      RCLike.real_smul_eq_coe_mul, smul_eq_mul] using hmap
  change (∫ X, f X ^ 2 ∂bridge 0 t 0 0) = _
  calc
    _ = ∫ X, ∑ k, f X * ⟪y k, X (r k)⟫_ℝ ∂bridge 0 t 0 0 := by
      apply integral_congr_ae
      filter_upwards with X
      rw [← Finset.mul_sum, pow_two]
    _ = _ := by
      have hi (k : ι) : Integrable (fun X => f X * ⟪y k, X (r k)⟫_ℝ) (bridge 0 t 0 0) :=
        hf.integrable_mul (bridge_inner_memLp t (r k) (y k))
      rw [integral_finsetSum _ (fun k _ => hi k)]
      exact Finset.sum_congr rfl fun k _ => he k

private theorem min_clip_diff {t u a : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hat : a ≤ t) (q : ℝ) :
    min (clipped t q) a - min (clipped t q) u = min q a - min q u := by
  by_cases hq : q < 0
  · have hqa := hq.le.trans (hu.trans hua)
    simp [clipped, max_eq_left hq.le, min_eq_right (hu.trans (hua.trans hat)),
      min_eq_left hu, min_eq_left (hu.trans hua), min_eq_left hqa,
      min_eq_left (hq.le.trans hu)]
  by_cases hqt : t ≤ q
  · simp [clipped, max_eq_right (le_of_not_gt hq), min_eq_left hqt, min_eq_right hat,
      min_eq_right (hua.trans hat), min_eq_right (hat.trans hqt),
      min_eq_right (hua.trans (hat.trans hqt))]
  · rw [clipped, max_eq_right (le_of_not_gt hq), min_eq_right (le_of_not_ge hqt)]

private theorem kernel_diff {t u a : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hat : a ≤ t) (q : ℝ) :
    kernel t q a - kernel t q u = min q a - min q u - clipped t q * (a - u) / t := by
  have hclip (r : ℝ) (h0 : 0 ≤ r) (ht : r ≤ t) : clipped t r = r := by
    rw [clipped, max_eq_right h0, min_eq_right ht]
  unfold kernel
  rw [hclip u hu (hua.trans hat), hclip a (hu.trans hua) hat]
  have h := min_clip_diff hu hua hat q
  rw [mul_sub, sub_div]
  linarith only [h]

private theorem gradual_plateau {u a b w : ℝ} (hua : u < a) (_hab : a ≤ b) (hbw : b < w)
    (x : Plane) {r : ℝ} (ha : a ≤ r) (hb : r ≤ b) :
    gradual u a b w x r = x := by
  change ((min a r - min u r) / (a - u) - (min w r - min b r) / (w - b)) • x = x
  rw [min_eq_left ha, min_eq_left (hua.le.trans ha), min_eq_right (hb.trans hbw.le),
    min_eq_right hb, sub_self, zero_div, sub_zero, div_self (sub_ne_zero.mpr hua.ne'), one_smul]

public theorem gradual_agrees {u a b w : ℝ} (hua : u < a) (hab : a ≤ b) (hbw : b < w)
    (x : Plane) :
    Set.EqOn (gradual u a b w x) ((Set.Icc a b).indicator fun _ => x)
      ((Set.Ico u w)ᶜ ∪ Set.Ico a b) := by
  intro r hr
  rcases hr with hr | hr
  · have h : r < u ∨ w ≤ r := by
      simpa only [Set.mem_compl_iff, Set.mem_Ico, not_and_or, not_le, not_lt] using hr
    rw [Set.indicator_of_notMem]
    · change ((min a r - min u r) / (a - u) - (min w r - min b r) / (w - b)) • x = 0
      rcases h with h | h
      · rw [min_eq_right h.le, min_eq_right (h.le.trans hua.le),
          min_eq_right (h.le.trans (hua.le.trans hab)),
          min_eq_right (h.le.trans (hua.le.trans (hab.trans hbw.le)))]
        simp
      · rw [min_eq_left h, min_eq_left (hbw.le.trans h), min_eq_left (hab.trans (hbw.le.trans h)),
          min_eq_left (hua.le.trans (hab.trans (hbw.le.trans h))),
          div_self (sub_ne_zero.mpr hua.ne'), div_self (sub_ne_zero.mpr hbw.ne'), sub_self, zero_smul]
    · intro hm
      exact hr ⟨hua.le.trans hm.1, hm.2.trans_lt hbw⟩
  · rw [Set.indicator_of_mem (show r ∈ Set.Icc a b from ⟨hr.1, hr.2.le⟩)]
    exact gradual_plateau hua hab hbw x hr.1 hr.2.le

/-- The signed slope integral for the two ramps, with the sign of the log density. -/
@[expose] public noncomputable def slopeIntegral (u a b w : ℝ) (x : Plane) (X : Path) : ℝ :=
  ⟪(a - u)⁻¹ • x, X u - X a⟫_ℝ + ⟪(w - b)⁻¹ • x, X w - X b⟫_ℝ

/-- The formula in Step 4 of the proof of Lemma 9.24 for the bridge translated by the
negative of the gradual shift. -/
public theorem bridge_gradual_density {t u a b w : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hua : u < a) (hab : a ≤ b) (hbw : b < w) (hwt : w ≤ t) (x : Plane) :
    (bridge 0 t 0 0).map (fun X => X - gradual u a b w x) =
      (bridge 0 t 0 0).withDensity (fun X => ENNReal.ofReal (Real.exp
        (slopeIntegral u a b w x X - ((a - u)⁻¹ + (w - b)⁻¹) * ‖x‖ ^ 2 / 2))) := by
  let r : Fin 4 → ℝ := ![u, a, b, w]
  let α := (a - u)⁻¹
  let β := (w - b)⁻¹
  let y : Fin 4 → Plane := ![α • x, -(α • x), -(β • x), β • x]
  let f : Path → ℝ := fun X => ∑ k, ⟪y k, X (r k)⟫_ℝ
  have hf (X : Path) : f X = slopeIntegral u a b w x X := by
    simp [f, r, y, slopeIntegral, α, β, Fin.sum_univ_succ, inner_sub_right, inner_neg_left]
    ring
  have hmean : ∫ X, f X ∂bridge 0 t 0 0 = 0 := by
    dsimp only [f]
    rw [integral_finsetSum _ (fun k _ =>
      (bridge_inner_memLp t (r k) (y k)).integrable one_le_two)]
    simp only [bridge_integral_inner, Finset.sum_const_zero]
  obtain ⟨κ, hκ, htilt⟩ := Foundations.bridgeTilt 0 t ht 0 0 4 r y 0
  simp only [zero_add] at hκ htilt
  change (∀ q, κ q = ∫ X, (f X - ∫ Y, f Y ∂bridge 0 t 0 0) •
    (X q - ∫ Y, Y q ∂bridge 0 t 0 0) ∂bridge 0 t 0 0) at hκ
  simp only [hmean, bridge_integral_eval, sub_zero] at hκ
  have hκeq : κ = -gradual u a b w x := by
    apply ContinuousMap.ext
    intro q
    rw [hκ, bridge_fin_cov ht]
    have hdiff (l h : ℝ) (hl : 0 ≤ l) (hlh : l < h) (hht : h ≤ t) :
        (kernel t q h - kernel t q l) / (h - l) =
          (min q h - min q l) / (h - l) - clipped t q / t := by
      rw [kernel_diff hl hlh.le hht]
      field_simp [sub_ne_zero.mpr hlh.ne', ht.ne']
    have hku := hdiff u a hu hua (hab.trans (hbw.le.trans hwt))
    have hkw := hdiff b w (hu.trans (hua.le.trans hab)) hbw hwt
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change kernel t q u • (α • x) + (kernel t q a • -(α • x) +
      (kernel t q b • -(β • x) + kernel t q w • (β • x))) =
        -(((min a q - min u q) / (a - u) - (min w q - min b q) / (w - b)) • x)
    simp only [smul_smul, ← neg_smul, ← add_smul]
    apply congrArg (fun c : ℝ => c • x)
    unfold α β
    rw [show kernel t q u * (a - u)⁻¹ + (kernel t q a * -(a - u)⁻¹ +
        (kernel t q b * -(w - b)⁻¹ + kernel t q w * (w - b)⁻¹)) =
      -((kernel t q a - kernel t q u) / (a - u)) +
        (kernel t q w - kernel t q b) / (w - b) by ring]
    rw [hku, hkw, min_comm q a, min_comm q u, min_comm q w, min_comm q b]
    ring
  have hzero (r₀ : ℝ) (hr : r₀ = u ∨ r₀ = w) : gradual u a b w x r₀ = 0 := by
    rcases hr with h | h
    · rw [h]
      change ((min a u - min u u) / (a - u) - (min w u - min b u) / (w - b)) • x = 0
      simp [min_eq_right hua.le, min_eq_right (hua.le.trans hab),
        min_eq_right (hua.le.trans (hab.trans hbw.le))]
    · rw [h]
      change ((min a w - min u w) / (a - u) - (min w w - min b w) / (w - b)) • x = 0
      rw [min_eq_left (hab.trans hbw.le), min_eq_left (hua.le.trans (hab.trans hbw.le)),
        min_self, min_eq_left hbw.le, div_self (sub_ne_zero.mpr hua.ne'),
        div_self (sub_ne_zero.mpr hbw.ne'), sub_self, zero_smul]
  have hvar : (∫ X, f X ^ 2 ∂bridge 0 t 0 0) = (α + β) * ‖x‖ ^ 2 := by
    rw [bridge_variance_from_cov r y κ hκ, hκeq]
    simp [r, y, α, β, Fin.sum_univ_succ, hzero u (Or.inl rfl), hzero w (Or.inr rfl),
      gradual_plateau hua hab hbw x le_rfl hab, gradual_plateau hua hab hbw x hab le_rfl,
      inner_smul_left]
    ring
  change (bridge 0 t 0 0).withDensity (fun X => ENNReal.ofReal (Real.exp
    (f X - (∫ Y, f Y ∂bridge 0 t 0 0) -
      (∫ Y, (f Y - ∫ Z, f Z ∂bridge 0 t 0 0) ^ 2 ∂bridge 0 t 0 0) / 2))) = _ at htilt
  simp only [hmean, sub_zero, hvar, hκeq] at htilt
  simpa only [hf, sub_eq_add_neg, α, β] using htilt.symm

end KPZ.Grouping
