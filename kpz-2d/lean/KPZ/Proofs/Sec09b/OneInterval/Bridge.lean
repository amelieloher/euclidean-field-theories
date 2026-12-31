module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Common.Bridge

/-!
# Replacing the middle test by its bridge expectation

This is the Brownian bridge conditioning used in Section 9.4. It includes
the intervals touching the start or end of the full bridge.
-/

open Filter MeasureTheory Set
open scoped ENNReal unitInterval

namespace KPZ.OneIntervalProof

open Foundations.Measurability

private theorem bridge_geometry {s t : ℝ} (hst : s < t) (x y : Plane) :
    ∀ᵐ X ∂bridge s t x y, X s = x ∧ X t = y ∧ Path.clamp s t X = X := by
  have hm : Measurable (bridgePath s t x y) :=
    (measurable_bridgePath s t).comp ((measurable_const (a := (x, y))).prodMk measurable_id)
  have he (r : ℝ) : MeasurableSet {X : Path | X r = if r = s then x else y} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval r) measurable_const
  have hs : MeasurableSet {X : Path | X s = x} := by simpa using he s
  have ht : MeasurableSet {X : Path | X t = y} := by simpa [hst.ne'] using he t
  have hc' : Continuous (Path.clamp s t) :=
    ContinuousMap.continuous_precomp (⟨fun u => max s (min t u), by fun_prop⟩ : C(ℝ, ℝ))
  have hmset : MeasurableSet {X : Path | X s = x ∧ X t = y ∧ Path.clamp s t X = X} :=
    hs.inter (ht.inter (isClosed_eq hc' continuous_id).measurableSet)
  rw [bridge, ae_map_iff hm.aemeasurable hmset]
  filter_upwards [Foundations.split_bridge_endpoints] with B hB
  let f (u : ℝ) := (u - s) / (t - s)
  let c (u : ℝ) := Set.projIcc 0 1 zero_le_one (f u)
  have hf : Monotone f := fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub_right h s) (sub_nonneg.mpr hst.le)
  have hfs : f s = 0 := by simp [f]
  have hft : f t = 1 := div_self (sub_ne_zero.mpr hst.ne')
  have hc : ∀ u, c (max s (min t u)) = c u := by
    intro u
    have hu : f (max s (min t u)) = (c u : ℝ) := by
      rw [hf.map_max, hf.map_min, hfs, hft]
      rfl
    change Set.projIcc 0 1 zero_le_one (f (max s (min t u))) = c u
    rw [hu, Set.projIcc_val]
  have hcs : c s = 0 := by simp [c, hfs]
  have hct : c t = 1 := by simp [c, hft]
  refine ⟨?_, ?_, ContinuousMap.ext fun u => ?_⟩
  · change x + (c s : ℝ) • (y - x) + Real.sqrt (t - s) • B (c s) = x
    simp [hcs, hB.1]
  · change x + (c t : ℝ) • (y - x) + Real.sqrt (t - s) • B (c t) = y
    simp [hct, hB.2]
  · change x + (c (max s (min t u)) : ℝ) • (y - x) +
        Real.sqrt (t - s) • B (c (max s (min t u))) =
      x + (c u : ℝ) • (y - x) + Real.sqrt (t - s) • B (c u)
    rw [hc]

private theorem replaceMiddle {s a b t : ℝ} (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y : Plane) {L G H R : Path → ℝ≥0∞}
    (hL : Measurable L) (hG : Measurable G) (hH : Measurable H) (hR : Measurable R)
    (h : ∀ u w : Plane, (∫⁻ X, G X ∂bridge a b u w) = ∫⁻ X, H X ∂bridge a b u w) :
    (∫⁻ X, L (Path.clamp s a X) * (G (Path.clamp a b X) * R (Path.clamp b t X))
      ∂bridge s t x y) =
      ∫⁻ X, L (Path.clamp s a X) * (H (Path.clamp a b X) * R (Path.clamp b t X))
        ∂bridge s t x y := by
  have hsbt : s < t := hsa.trans_lt (hab.trans_le hbt)
  have right (u : Plane) :
      (∫⁻ X, G (Path.clamp a b X) * R (Path.clamp b t X) ∂bridge a t u y) =
        ∫⁻ X, H (Path.clamp a b X) * R (Path.clamp b t X) ∂bridge a t u y := by
    rcases hbt.eq_or_lt with rfl | hbt'
    · calc
        _ = (∫⁻ X, G X ∂bridge a b u y) * R (ContinuousMap.const ℝ y) := by
          rw [← lintegral_mul_const _ hG]
          refine lintegral_congr_ae ((bridge_geometry hab u y).mono fun X hX => ?_)
          dsimp only
          rw [hX.2.2]
          congr 2
          apply ContinuousMap.ext
          intro r
          change X (max b (min b r)) = _
          rw [max_eq_left (min_le_left _ _), hX.2.1]
          rfl
        _ = (∫⁻ X, H X ∂bridge a b u y) * R (ContinuousMap.const ℝ y) :=
          congrArg (· * _) (h u y)
        _ = _ := by
          rw [← lintegral_mul_const _ hH]
          refine lintegral_congr_ae ((bridge_geometry hab u y).mono fun X hX => ?_)
          dsimp only
          rw [hX.2.2]
          congr 2
          apply ContinuousMap.ext
          intro r
          symm
          change X (max b (min b r)) = _
          rw [max_eq_left (min_le_left _ _), hX.2.1]
          rfl
    · rw [Foundations.bridgeSplit a b t hab hbt' u y G R hG hR,
        Foundations.bridgeSplit a b t hab hbt' u y H R hH hR]
      exact lintegral_congr fun w => by rw [h u w]
  rcases hsa.eq_or_lt with rfl | hsa'
  · let V := L (ContinuousMap.const ℝ x)
    have hV : ∀ᵐ X ∂bridge s t x y, L (Path.clamp s s X) = V :=
      (bridge_geometry hsbt x y).mono fun X hX => by
        congr 1
        apply ContinuousMap.ext
        intro r
        change X (max s (min s r)) = _
        rw [max_eq_left (min_le_left _ _), hX.1]
        rfl
    calc
      _ = ∫⁻ X, V * (G (Path.clamp s b X) * R (Path.clamp b t X)) ∂bridge s t x y :=
        lintegral_congr_ae (hV.mono fun X hX => by rw [hX])
      _ = ∫⁻ X, V * (H (Path.clamp s b X) * R (Path.clamp b t X)) ∂bridge s t x y := by
        have hmul {W : Path → ℝ≥0∞} (hW : Measurable W) : Measurable
            (fun X => W (Path.clamp s b X) * R (Path.clamp b t X)) :=
          (hW.comp (KPZ.measurable_clamp s b)).mul (hR.comp (KPZ.measurable_clamp b t))
        rw [lintegral_const_mul _ (hmul hG), lintegral_const_mul _ (hmul hH), right x]
      _ = _ := lintegral_congr_ae (hV.mono fun X hX => by rw [hX])
  · let F (W : Path → ℝ≥0∞) (X : Path) :=
      W (Path.clamp a b X) * R (Path.clamp b t X)
    have hF {W : Path → ℝ≥0∞} (hW : Measurable W) : Measurable (F W) :=
      (hW.comp (KPZ.measurable_clamp a b)).mul (hR.comp (KPZ.measurable_clamp b t))
    have hc (W : Path → ℝ≥0∞) (X : Path) : F W (Path.clamp a t X) = F W X := by
      dsimp only [F]
      rw [KPZ.clamp_clamp_right le_rfl hbt hab.le, KPZ.clamp_clamp_right hab.le le_rfl hbt]
    change (∫⁻ X, L (Path.clamp s a X) * F G X ∂bridge s t x y) =
      ∫⁻ X, L (Path.clamp s a X) * F H X ∂bridge s t x y
    calc
      _ = ∫⁻ X, L (Path.clamp s a X) * F G (Path.clamp a t X) ∂bridge s t x y :=
        lintegral_congr fun X => congrArg (_ * ·) (hc G X).symm
      _ = ∫⁻ X, L (Path.clamp s a X) * F H (Path.clamp a t X) ∂bridge s t x y := by
        rw [Foundations.bridgeSplit s a t hsa' (hab.trans_le hbt) x y L _ hL (hF hG),
          Foundations.bridgeSplit s a t hsa' (hab.trans_le hbt) x y L _ hL (hF hH)]
        exact lintegral_congr fun u => by
          rw [show (∫⁻ X, F G X ∂bridge a t u y) = _ from right u]
      _ = _ := lintegral_congr fun X => congrArg (_ * ·) (hc H X)

/-- A middle test may be averaged given the two ends before multiplying by exterior tests. -/
public theorem lintegral_middle {s a b t : ℝ} (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y : Plane) {L G R : Path → ℝ≥0∞}
    (hL : Measurable L) (hG : Measurable G) (hR : Measurable R) :
    (∫⁻ X, (L (Path.clamp s a X) * R (Path.clamp b t X)) * G (Path.clamp a b X)
      ∂bridge s t x y) =
      ∫⁻ X, (L (Path.clamp s a X) * R (Path.clamp b t X)) *
        (∫⁻ Y, G Y ∂bridge a b (X a) (X b)) ∂bridge s t x y := by
  let H (X : Path) := ∫⁻ Y, G Y ∂bridge a b (X a) (X b)
  have hH : Measurable H := by
    simpa only [H, Function.comp_def, bridgeKernel_apply] using
      (hG.lintegral_kernel (κ := bridgeKernel a b)).comp
        ((ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b))
  have he (u w : Plane) : (∫⁻ X, G X ∂bridge a b u w) = ∫⁻ X, H X ∂bridge a b u w := by
    calc
      _ = ∫⁻ _, (∫⁻ X, G X ∂bridge a b u w) ∂bridge a b u w := by
        rw [lintegral_const, measure_univ, mul_one]
      _ = _ := lintegral_congr_ae ((bridge_geometry hab u w).mono fun X hX => by
        simp only [H, hX.1, hX.2.1])
  simpa only [mul_assoc, mul_comm (R _), H, KPZ.clamp_eval_inside le_rfl hab.le,
    KPZ.clamp_eval_inside hab.le le_rfl]
    using replaceMiddle hsa hab hbt x y hL hG hH hR he

end KPZ.OneIntervalProof
