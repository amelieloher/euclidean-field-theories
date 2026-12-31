module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.BridgeTilt.Std
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge coordinates for the local test in the long flat ranges proof

The position and velocity in the match event in
Step 1 of the proof of Lemma 9.13 are linear combinations of two coordinates of
the free bridge. These moment formulas are used to normalize them for the sampled-path bound.
-/

public section

open MeasureTheory
open scoped unitInterval

namespace KPZ.LongFlat

private theorem measurable_zero_bridgePath (T : ℝ) :
    Measurable (bridgePath 0 T (0 : Plane) 0) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  let θ : unitInterval := Set.projIcc 0 1 zero_le_one ((u - 0) / (T - 0))
  change Measurable (fun b : C(unitInterval, Plane) =>
    (0 : Plane) + (θ : ℝ) • (0 - 0 : Plane) + Real.sqrt (T - 0) • b θ)
  have h : Measurable (fun b : C(unitInterval, Plane) => Real.sqrt (T - 0) • b θ) :=
    (ContinuousMap.measurable_eval θ).const_smul (Real.sqrt (T - 0))
  exact measurable_const.add h

private theorem zero_bridgePath_coord {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hrT : r ≤ T)
    (b : C(unitInterval, Plane)) (i : Fin 2) :
    bridgePath 0 T 0 0 b r i =
      Real.sqrt T * b ⟨r / T, div_nonneg hr hT.le, (div_le_one hT).2 hrT⟩ i := by
  have h_proj : Set.projIcc 0 1 zero_le_one ((r - 0) / (T - 0)) =
      (⟨r / T, div_nonneg hr hT.le, (div_le_one hT).2 hrT⟩ : unitInterval) := by
    simpa only [sub_zero] using
      (Set.projIcc_of_mem (h := zero_le_one)
        (show r / T ∈ Set.Icc (0 : ℝ) 1 from ⟨div_nonneg hr hT.le, (div_le_one hT).2 hrT⟩))
  change (0 + ((Set.projIcc 0 1 zero_le_one ((r - 0) / (T - 0))) : ℝ) • (0 - 0) +
    Real.sqrt (T - 0) • b (Set.projIcc 0 1 zero_le_one ((r - 0) / (T - 0))) : Plane) i = _
  rw [h_proj]
  simp only [sub_zero, smul_zero, add_zero, zero_add, PiLp.smul_apply, smul_eq_mul]

/-- Mean, integrability and cross moment of two coordinates of the free bridge. -/
private theorem zeroBridgeCoordMoments {T r s : ℝ} (hT : 0 < T)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ T) (i : Fin 2) :
    MemLp (fun X : Path => X r i) 2 (bridge 0 T 0 0) ∧
    (∫ X, X r i ∂bridge 0 T 0 0) = 0 ∧
    (∫ X, X r i * X s i ∂bridge 0 T 0 0) = r - r * s / T := by
  let θ : unitInterval := ⟨r / T, div_nonneg hr hT.le, (div_le_one hT).2 (hrs.trans hs)⟩
  let φ : unitInterval := ⟨s / T, div_nonneg (hr.trans hrs) hT.le, (div_le_one hT).2 hs⟩
  have hθφ : (θ : ℝ) ≤ φ := div_le_div_of_nonneg_right hrs hT.le
  have hstd : IsStdBridge KPZ.stdBridge := Foundations.stdBridge
  have hmeas (u : ℝ) : Measurable (fun X : Path => X u i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)).continuous.measurable.comp
      (ContinuousMap.measurable_eval u)
  have hc₁ (b : C(unitInterval, Plane)) : bridgePath 0 T 0 0 b r i = Real.sqrt T * b θ i :=
    zero_bridgePath_coord hT hr (hrs.trans hs) b i
  have hc₂ (b : C(unitInterval, Plane)) : bridgePath 0 T 0 0 b s i = Real.sqrt T * b φ i :=
    zero_bridgePath_coord hT (hr.trans hrs) hs b i
  refine ⟨?_, ?_, ?_⟩
  · rw [bridge, memLp_map_measure_iff (hmeas r).aestronglyMeasurable
      (measurable_zero_bridgePath T).aemeasurable]
    simpa only [Function.comp_def, hc₁] using (Foundations.BridgeTilt.memLp_coord hstd θ i).const_mul
      (Real.sqrt T)
  · rw [bridge, integral_map (measurable_zero_bridgePath T).aemeasurable (hmeas r).aestronglyMeasurable]
    simp only [hc₁, integral_const_mul, Foundations.BridgeTilt.integral_coord hstd, mul_zero]
  · have hprod : Measurable (fun X : Path => X r i * X s i) := (hmeas r).mul (hmeas s)
    rw [bridge, integral_map (measurable_zero_bridgePath T).aemeasurable hprod.aestronglyMeasurable]
    simp only [hc₁, hc₂]
    simp_rw [show ∀ x y : ℝ, Real.sqrt T * x * (Real.sqrt T * y) = T * (x * y) by
      intro x y
      calc
        Real.sqrt T * x * (Real.sqrt T * y) = (Real.sqrt T) ^ 2 * (x * y) := by ring
        _ = T * (x * y) := by rw [Real.sq_sqrt hT.le]]
    rw [integral_const_mul, hstd.integral_coord_mul]
    simp only [↓reduceIte, min_eq_left hθφ]
    change T * (r / T - r / T * (s / T)) = _
    field_simp

/-- Moments of a linear combination of two coordinates at ordered times. -/
private theorem zeroBridgeLinearMoments {T r s : ℝ} (hT : 0 < T)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ T) (i : Fin 2) (a b : ℝ) :
    (∫ X, (a * X r i + b * X s i) ∂bridge 0 T 0 0) = 0 ∧
    (∫ X, (a * X r i + b * X s i) ^ 2 ∂bridge 0 T 0 0) =
      a ^ 2 * r + 2 * a * b * r + b ^ 2 * s - (a * r + b * s) ^ 2 / T := by
  let μ := bridge 0 T (0 : Plane) 0
  have : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure KPZ.stdBridge := (Foundations.stdBridge : IsStdBridge _).isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff (measurable_zero_bridgePath T).aemeasurable).2 inferInstance
  let F : Path → ℝ := fun X => X r i
  let G : Path → ℝ := fun X => X s i
  obtain ⟨hF, hFmean, hFF⟩ := zeroBridgeCoordMoments hT hr le_rfl (hrs.trans hs) i
  obtain ⟨hG, hGmean, hGG⟩ := zeroBridgeCoordMoments hT (hr.trans hrs) le_rfl hs i
  have hFG := (zeroBridgeCoordMoments hT hr hrs hs i).2.2
  change MemLp F 2 μ at hF
  change MemLp G 2 μ at hG
  change (∫ X, a * F X + b * G X ∂μ) = 0 ∧ _
  constructor
  · rw [integral_add ((hF.integrable one_le_two).const_mul _) ((hG.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const_mul]
    change a * (∫ X, X r i ∂μ) + b * (∫ X, X s i ∂μ) = 0
    rw [hFmean, hGmean, mul_zero, mul_zero, add_zero]
  · have hFi : Integrable (fun X => F X * F X) μ := hF.integrable_mul hF
    have hGi : Integrable (fun X => G X * G X) μ := hG.integrable_mul hG
    have hFGi : Integrable (fun X => F X * G X) μ := hF.integrable_mul hG
    have hexpand (X : Path) : (a * F X + b * G X) ^ 2 =
        a ^ 2 * (F X * F X) + 2 * a * b * (F X * G X) + b ^ 2 * (G X * G X) := by ring
    change (∫ X, (a * F X + b * G X) ^ 2 ∂μ) = _
    simp_rw [hexpand]
    have h₁ : Integrable (fun X => a ^ 2 * (F X * F X)) μ := hFi.const_mul _
    have h₂ : Integrable (fun X => 2 * a * b * (F X * G X)) μ := hFGi.const_mul _
    have h₃ : Integrable (fun X => b ^ 2 * (G X * G X)) μ := hGi.const_mul _
    have h₁₂ : Integrable (fun X => a ^ 2 * (F X * F X) + 2 * a * b * (F X * G X)) μ :=
      h₁.add h₂
    rw [integral_add h₁₂ h₃, integral_add h₁ h₂,
      integral_const_mul, integral_const_mul, integral_const_mul]
    change a ^ 2 * (∫ X, X r i * X r i ∂μ) + 2 * a * b * (∫ X, X r i * X s i ∂μ) +
      b ^ 2 * (∫ X, X s i * X s i ∂μ) = _
    rw [hFF, hFG, hGG]
    ring

/-- The position used in the test has coordinate variance between zero and `2j`. -/
theorem matchPositionMoments {T j : ℝ} (hj : 1 ≤ j) (hT : 2 * j ≤ T) (i : Fin 2) :
    let F : Path → ℝ := fun X => (3 / 4 : ℝ) * X (j + 1 / 4) i + (1 / 4 : ℝ) * X (j + 3 / 4) i
    (∫ X, F X ∂bridge 0 T 0 0) = 0 ∧
    0 < (∫ X, F X ^ 2 ∂bridge 0 T 0 0) ∧ (∫ X, F X ^ 2 ∂bridge 0 T 0 0) ≤ 2 * j := by
  dsimp only
  obtain ⟨hm, hv⟩ := zeroBridgeLinearMoments (T := T) (by linarith)
    (r := j + 1 / 4) (s := j + 3 / 4) (by linarith) (by linarith) (by linarith)
    i (3 / 4) (1 / 4)
  refine ⟨hm, ?_⟩
  rw [hv]
  have hpos : 0 < T := by linarith
  have heq :
      (3 / 4 : ℝ) ^ 2 * (j + 1 / 4) + 2 * (3 / 4) * (1 / 4) * (j + 1 / 4) +
        (1 / 4 : ℝ) ^ 2 * (j + 3 / 4) - ((3 / 4) * (j + 1 / 4) + (1 / 4) * (j + 3 / 4)) ^ 2 / T =
      j + 9 / 32 - (j + 3 / 8) ^ 2 / T := by ring
  rw [heq]
  have hquot : (j + 3 / 8) ^ 2 / T ≤ (3 / 4) * (j + 3 / 8) := by
    apply (div_le_iff₀ hpos).2
    have h₁ : j + 3 / 8 ≤ (3 / 4) * T := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ j + 3 / 8 by linarith)
    nlinarith only [h₂]
  have hquot0 : 0 ≤ (j + 3 / 8) ^ 2 / T := div_nonneg (sq_nonneg _) hpos.le
  constructor <;> linarith

/-- The velocity used in the test has coordinate variance between zero and two. -/
theorem matchVelocityMoments {T j : ℝ} (hj : 1 ≤ j) (hT : 2 * j ≤ T) (i : Fin 2) :
    let F : Path → ℝ := fun X => (-2 : ℝ) * X (j + 1 / 4) i + 2 * X (j + 3 / 4) i
    (∫ X, F X ∂bridge 0 T 0 0) = 0 ∧
    0 < (∫ X, F X ^ 2 ∂bridge 0 T 0 0) ∧ (∫ X, F X ^ 2 ∂bridge 0 T 0 0) ≤ 2 := by
  dsimp only
  obtain ⟨hm, hv⟩ := zeroBridgeLinearMoments (T := T) (by linarith)
    (r := j + 1 / 4) (s := j + 3 / 4) (by linarith) (by linarith) (by linarith) i (-2) 2
  refine ⟨hm, ?_⟩
  rw [hv]
  have heq :
      (-2 : ℝ) ^ 2 * (j + 1 / 4) + 2 * (-2) * 2 * (j + 1 / 4) +
        (2 : ℝ) ^ 2 * (j + 3 / 4) - ((-2) * (j + 1 / 4) + 2 * (j + 3 / 4)) ^ 2 / T =
      2 - 1 / T := by ring
  rw [heq]
  have hpos : 0 < T := by linarith
  have hu : 1 / T ≤ 1 := (div_le_one hpos).2 (by linarith)
  have hl : 0 ≤ 1 / T := div_nonneg zero_le_one hpos.le
  constructor <;> linarith

end KPZ.LongFlat
