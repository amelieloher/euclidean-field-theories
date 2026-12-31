module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Bridge.Unique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import KPZ.Proofs.Common.Bridge

/-!
# Transporting Brownian bridges

The shear and dilation identities are identities of affine bridge paths. Reflection of
the standard bridge follows from its Gaussian characterization.
-/

namespace KPZ

open MeasureTheory ProbabilityTheory
open scoped unitInterval

noncomputable section

private abbrev StdPath := C(I, Plane)

private def clip (s t u : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one ((u - s) / (t - s))

private def flipTime (u : I) : I :=
  ⟨1 - u, sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩

private def flipPath (b : StdPath) : StdPath :=
  ⟨fun u => b (flipTime u), b.continuous.comp (continuous_induced_rng.2 (by
    change Continuous (fun u : I => 1 - (u : ℝ))
    fun_prop))⟩

private theorem measurable_flipPath : Measurable flipPath :=
  ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval (flipTime u)

private theorem stdBridge_flip : KPZ.stdBridge.map flipPath = KPZ.stdBridge := by
  classical
  have h : IsStdBridge KPZ.stdBridge := Foundations.stdBridge
  let := h.isProbabilityMeasure
  apply Foundations.stdBridgeUnique
  refine ⟨⟨by rw [Measure.map_apply measurable_flipPath MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_, ?_, ?_⟩
  · constructor
    intro J
    have hm : Measurable (fun b : StdPath => J.restrict (fun u => b u)) :=
      measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval i.val
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm measurable_flipPath]
    exact ((h.isGaussianProcess.comp_right flipTime).hasGaussianLaw J).isGaussian_map
  · intro u
    rw [integral_map measurable_flipPath.aemeasurable
      (ContinuousMap.measurable_eval u).aestronglyMeasurable]
    exact h.integral_eval (flipTime u)
  · intro u v i j
    rw [integral_map measurable_flipPath.aemeasurable (by fun_prop)]
    change (∫ b : StdPath, b (flipTime u) i * b (flipTime v) j ∂KPZ.stdBridge) = _
    rw [h.integral_coord_mul]
    split_ifs
    · change min (1 - (u : ℝ)) (1 - (v : ℝ)) - (1 - (u : ℝ)) * (1 - (v : ℝ)) =
        min (u : ℝ) (v : ℝ) - (u : ℝ) * (v : ℝ)
      rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
      · rw [min_eq_right (by linarith : 1 - (v : ℝ) ≤ 1 - (u : ℝ)), min_eq_left huv]
        ring
      · rw [min_eq_left (by linarith : 1 - (u : ℝ) ≤ 1 - (v : ℝ)), min_eq_right hvu]
        ring
    · rfl

private theorem clip_clamped (s t u : ℝ) (hst : s < t) :
    (clip s t u : ℝ) * (t - s) + s = max s (min t u) := by
  change max 0 (min 1 ((u - s) / (t - s))) * (t - s) + s = _
  have hd : 0 < t - s := sub_pos.mpr hst
  let f : ℝ → ℝ := fun q => q * (t - s) + s
  have hm : Monotone f := fun _ _ hab => add_le_add_left
    (mul_le_mul_of_nonneg_right hab hd.le) _
  change f (max 0 (min 1 ((u - s) / (t - s)))) = _
  rw [hm.map_max, hm.map_min]
  have hu : f ((u - s) / (t - s)) = u := by
    dsimp [f]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  rw [hu, show f 0 = s by simp [f], show f 1 = t by simp [f]]

private theorem clip_shift (s t d u : ℝ) :
    clip s t (u - d) = clip (s + d) (t + d) u := by
  unfold clip
  congr 1
  ring

private theorem clip_stopped (s t u : ℝ) (hst : s < t) :
    clip s t (max s (min t u)) = clip s t u := by
  have hh := clip_clamped s t u hst
  unfold clip at ⊢
  nth_rw 1 [← hh]
  have he : (((clip s t u : ℝ) * (t - s) + s) - s) / (t - s) = clip s t u := by
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hst.ne')]
  rw [he, Set.projIcc_val]
  rfl

private theorem clip_reverse (s t u : ℝ) (hst : s < t) :
    clip s t (-u) = flipTime (clip (-t) (-s) u) := by
  apply Subtype.ext
  change max 0 (min 1 ((-u - s) / (t - s))) =
    1 - max 0 (min 1 ((u - -t) / (-s - -t)))
  have he : (-u - s) / (t - s) = 1 - (u - -t) / (-s - -t) := by
    rw [show -s - -t = t - s by ring]
    field_simp [sub_ne_zero.mpr hst.ne']
    ring
  rw [he]
  generalize (u - -t) / (-s - -t) = q
  by_cases h₀ : q ≤ 0
  · rw [min_eq_right (by linarith : q ≤ 1), max_eq_left h₀,
      min_eq_left (by linarith : 1 ≤ 1 - q), max_eq_right zero_le_one]
    ring
  · by_cases h₁ : 1 ≤ q
    · rw [min_eq_left h₁, max_eq_right zero_le_one,
        min_eq_right (by linarith : 1 - q ≤ 1), max_eq_left (by linarith : 1 - q ≤ 0)]
      ring
    · rw [min_eq_right (by linarith : q ≤ 1), max_eq_right (by linarith : 0 ≤ q),
        min_eq_right (by linarith : 1 - q ≤ 1), max_eq_right (by linarith : 0 ≤ 1 - q)]

private theorem clip_units (s t a u : ℝ) (hst : s < t) (ha : 0 < a) :
    clip s t (a ^ 2 * u) = clip (s / a ^ 2) (t / a ^ 2) u := by
  apply Subtype.ext
  change max 0 (min 1 ((a ^ 2 * u - s) / (t - s))) =
    max 0 (min 1 ((u - s / a ^ 2) / (t / a ^ 2 - s / a ^ 2)))
  have hd : 0 < t / a ^ 2 - s / a ^ 2 := sub_pos.mpr (div_lt_div_of_pos_right hst (by positivity))
  congr 2
  field_simp [ha.ne', hd.ne', sub_ne_zero.mpr hst.ne']

private theorem shift_bridgePath (s t d : ℝ) (hst : s < t) (x y z α : Plane)
    (b : StdPath) :
    Path.clamp (s + d) (t + d) ((bridgePath s t x y b).shift d
      ⟨fun r => z + r • α, by fun_prop⟩) =
      bridgePath (s + d) (t + d) (x + z + s • α) (y + z + t • α) b := by
  apply ContinuousMap.ext
  intro u
  let q := (clip (s + d) (t + d) u : ℝ)
  let v := max (s + d) (min (t + d) u)
  change x + (clip s t (v - d) : ℝ) • (y - x) +
      Real.sqrt (t - s) • b (clip s t (v - d)) + (z + (v - d) • α) =
    x + z + s • α + q • ((y + z + t • α) - (x + z + s • α)) +
      Real.sqrt (t + d - (s + d)) • b (clip (s + d) (t + d) u)
  have hsd : s + d < t + d := add_lt_add_left hst d
  rw [clip_shift, clip_stopped _ _ _ hsd, show t + d - (s + d) = t - s by ring]
  have hv : v - d = q * (t - s) + s := by
    have hh := clip_clamped (s + d) (t + d) u hsd
    change q * (t + d - (s + d)) + (s + d) = v at hh
    linarith
  rw [hv]
  module

private theorem reverse_bridgePath (s t : ℝ) (hst : s < t) (x y : Plane) (b : StdPath) :
    (bridgePath s t x y b).reverse = bridgePath (-t) (-s) y x (flipPath b) := by
  apply ContinuousMap.ext
  intro u
  change x + (clip s t (-u) : ℝ) • (y - x) + Real.sqrt (t - s) • b (clip s t (-u)) =
    y + (clip (-t) (-s) u : ℝ) • (x - y) +
      Real.sqrt (-s - -t) • b (flipTime (clip (-t) (-s) u))
  rw [clip_reverse _ _ _ hst, show -s - -t = t - s by ring]
  change x + (1 - (clip (-t) (-s) u : ℝ)) • (y - x) + _ = _
  module

private theorem units_bridgePath (s t a : ℝ) (hst : s < t) (ha : 0 < a)
    (x y : Plane) (b : StdPath) :
    (bridgePath s t x y b).unitChange a =
      bridgePath (s / a ^ 2) (t / a ^ 2) (a⁻¹ • x) (a⁻¹ • y) b := by
  apply ContinuousMap.ext
  intro u
  change a⁻¹ • (x + (clip s t (a ^ 2 * u) : ℝ) • (y - x) +
      Real.sqrt (t - s) • b (clip s t (a ^ 2 * u))) =
    a⁻¹ • x + (clip (s / a ^ 2) (t / a ^ 2) u : ℝ) • (a⁻¹ • y - a⁻¹ • x) +
      Real.sqrt (t / a ^ 2 - s / a ^ 2) • b (clip (s / a ^ 2) (t / a ^ 2) u)
  rw [clip_units _ _ _ _ hst ha, ← sub_div, Real.sqrt_div (sub_nonneg.mpr hst.le),
    Real.sqrt_sq ha.le, div_eq_mul_inv]
  module

/-- Shifts with affine shear, time reversal, and changes of units carry bridges to bridges. -/
public theorem bridgeTransform : BridgeTransform.Stmt := by
  intro s t hst x y
  have hm := KPZ.measurable_bridgePath_fixed s t x y
  refine ⟨?_, ?_, ?_⟩
  · intro d z α
    unfold bridge
    rw [Measure.map_map (ContinuousMap.measurable_iff_eval.2 fun u => by
      change Measurable (fun X : Path => X _ + (z + _ • α))
      exact (ContinuousMap.measurable_eval _).add measurable_const) hm]
    exact congrArg (Measure.map · KPZ.stdBridge) (funext (shift_bridgePath s t d hst x y z α))
  · unfold bridge
    rw [Measure.map_map (ContinuousMap.measurable_iff_eval.2
      fun u => ContinuousMap.measurable_eval (-u)) hm]
    rw [show Path.reverse ∘ bridgePath s t x y =
      bridgePath (-t) (-s) y x ∘ flipPath from funext (reverse_bridgePath s t hst x y)]
    rw [← Measure.map_map (KPZ.measurable_bridgePath_fixed _ _ _ _) measurable_flipPath,
      stdBridge_flip]
  · intro a ha
    unfold bridge
    rw [Measure.map_map (ContinuousMap.measurable_iff_eval.2 fun u => by
      change Measurable (fun X : Path => a⁻¹ • X (a ^ 2 * u))
      exact (measurable_const_smul a⁻¹).comp (ContinuousMap.measurable_eval (a ^ 2 * u))) hm]
    exact congrArg (Measure.map · KPZ.stdBridge) (funext (units_bridgePath s t a hst ha x y))

end

end KPZ
