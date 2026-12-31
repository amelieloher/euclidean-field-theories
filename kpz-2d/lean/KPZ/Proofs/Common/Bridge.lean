module

public import KPZ.Defs.Bridge
public import KPZ.Proofs.Foundations.Measurability.Bridge
public import KPZ.Proofs.Foundations.Split.Gluing

/-!
# Evaluation and clamping of bridges

A bridge starts at its prescribed left endpoint. Clamping a bridge to its
time interval leaves the path unchanged.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

open KPZ.Foundations KPZ.Foundations.Measurability

namespace KPZ

/-- A bridge almost surely takes its prescribed value at the left endpoint. -/
theorem bridge_ae_left (r t : ℝ) (z y : Plane) :
    ∀ᵐ X ∂bridge r t z y, X r = z := by
  have hm : Measurable (bridgePath r t z y) :=
    (measurable_bridgePath r t).comp (measurable_prodMk_left (x := (z, y)))
  rw [bridge, ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval r) measurable_const)]
  filter_upwards [split_bridge_endpoints] with B hB
  simp [bridgePath, hB.1]

/-- A bridge from time zero almost surely takes its prescribed final value. -/
theorem bridge_ae_right_at_zero {t : ℝ} (ht : 0 < t) (x y : Plane) :
    ∀ᵐ X ∂bridge 0 t x y, X t = y := by
  have h : Measurable (bridgePath 0 t x y) :=
    (Measurability.measurable_bridgePath 0 t).comp
      ((measurable_const (a := (x, y))).prodMk measurable_id)
  rw [bridge, ae_map_iff h.aemeasurable (measurableSet_eq_fun
    (ContinuousMap.measurable_eval t) measurable_const)]
  filter_upwards [split_bridge_endpoints] with b hb
  simp only [bridgePath, ContinuousMap.coe_mk]
  have hθ : Set.projIcc (0 : ℝ) 1 zero_le_one ((t - 0) / (t - 0)) = 1 := by
    apply Subtype.ext
    simp [Set.projIcc, ht.ne']
  rw [hθ, hb.2]
  simp

/-- Clamping a bridge path to its defining time interval fixes the path. -/
theorem clamp_bridgePath {s t : ℝ} (hst : s < t) (x y : Plane)
    (b : C(unitInterval, Plane)) :
    Path.clamp s t (bridgePath s t x y b) = bridgePath s t x y b := by
  apply ContinuousMap.ext
  intro u
  let f (w : ℝ) := (w - s) / (t - s)
  let c (w : ℝ) := Set.projIcc 0 1 zero_le_one (f w)
  have hc : c (max s (min t u)) = c u := by
    have hm : Monotone f := fun _ _ h => div_le_div_of_nonneg_right
      (sub_le_sub_right h s) (sub_nonneg.mpr hst.le)
    have h : f (max s (min t u)) = (c u : ℝ) := by
      change f (max s (min t u)) = max 0 (min 1 (f u))
      rw [hm.map_max, hm.map_min, show f s = 0 by simp [f],
        show f t = 1 by exact div_self (sub_ne_zero.mpr hst.ne')]
    change Set.projIcc 0 1 zero_le_one (f (max s (min t u))) = c u
    rw [h, Set.projIcc_val]
  change x + (c (max s (min t u)) : ℝ) • (y - x) +
      Real.sqrt (t - s) • b (c (max s (min t u))) =
    x + (c u : ℝ) • (y - x) + Real.sqrt (t - s) • b (c u)
  rw [hc]

/-- The bridge path is measurable in the standard bridge. -/
theorem measurable_bridgePath_fixed (s t : ℝ) (x y : Plane) : Measurable (bridgePath s t x y) :=
  Measurable.comp (g := fun p : (Plane × Plane) × C(I, Plane) => bridgePath s t p.1.1 p.1.2 p.2)
    (Foundations.Measurability.measurable_bridgePath s t)
    (measurable_const.prodMk measurable_id : Measurable fun b : C(I, Plane) => ((x, y), b))

/-- Clamping a path is measurable. -/
theorem measurable_clamp (t u : ℝ) : Measurable (Path.clamp t u) :=
  ContinuousMap.measurable_iff_eval.2 fun r => ContinuousMap.measurable_eval (max t (min u r))

/-- Clamping fixes evaluation inside the interval. -/
theorem clamp_eval_inside {s t r : ℝ} (hs : s ≤ r) (ht : r ≤ t) (X : Path) :
    Path.clamp s t X r = X r := by
  change X (max s (min t r)) = _
  rw [min_eq_right ht, max_eq_right hs]

/-- Clamping to an inner interval absorbs an earlier outer clamp. -/
theorem clamp_clamp_right {a b c d : ℝ} (ha : a ≤ c) (hb : d ≤ b)
    (hcd : c ≤ d) (X : Path) :
    Path.clamp c d (Path.clamp a b X) = Path.clamp c d X := by
  apply ContinuousMap.ext
  intro u
  change X (max a (min b (max c (min d u)))) = X (max c (min d u))
  rw [min_eq_right (max_le (hcd.trans hb) ((min_le_left _ _).trans hb)),
    max_eq_right (ha.trans (le_max_left _ _))]

/-- The bridge integral is measurable in its two endpoints. -/
theorem measurable_bridge_integral (s t : ℝ) {W : Path → ℝ≥0∞} (hW : Measurable W) :
    Measurable fun p : Plane × Plane => ∫⁻ X, W X ∂bridge s t p.1 p.2 := by
  simpa only [bridgeKernel_apply] using hW.lintegral_kernel (κ := bridgeKernel s t)

end KPZ
