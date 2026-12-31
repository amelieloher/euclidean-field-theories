module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Split
public import KPZ.Proofs.Foundations.FeynmanKac.PairLaw
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Probability.Kernel.MeasurableLIntegral
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Common.Bridge

/-!
# Splitting the middle bridge off its exterior pieces

The disintegration behind Step 1 of the proof of Lemma 8.5: integrating the left and
right exterior factors only changes the mixing measure of the interior endpoints.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Removal

private theorem clamp_clamp {a b s t : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (X : Path) : Path.clamp a b (Path.clamp s t X) = Path.clamp a b X := by
  apply ContinuousMap.ext
  intro u
  change X (max s (min t (max a (min b u)))) = _
  rw [min_eq_right (max_le (hab.trans hbt) (min_le_left _ _ |>.trans hbt)),
    max_eq_right (hsa.trans (le_max_left _ _))]
  rfl

/-- Split at two fixed interior times, allowing any nonnegative measurable
function of each exterior piece and of the middle piece. -/
public theorem ratio_trim_bridge {s a b t : ℝ} (hsa : s < a) (hab : a < b) (hbt : b < t)
    (x y : Plane) {L M R : Path → ℝ≥0∞}
    (hL : Measurable L) (hM : Measurable M) (hR : Measurable R) :
    (∫⁻ X, L (Path.clamp s a X) * (M (Path.clamp a b X) * R (Path.clamp b t X))
      ∂bridge s t x y) =
      ∫⁻ u, ∫⁻ v, (Foundations.FeynmanKac.joinDensity s a t x y u *
        (∫⁻ X, L X ∂bridge s a x u) *
        Foundations.FeynmanKac.joinDensity a b t u y v *
        (∫⁻ X, R X ∂bridge b t v y)) *
        ∫⁻ X, M X ∂bridge a b u v := by
  let G (X : Path) := M (Path.clamp a b X) * R (Path.clamp b t X)
  have hG : Measurable G :=
    (hM.comp (KPZ.measurable_clamp a b)).mul (hR.comp (KPZ.measurable_clamp b t))
  have hg (X : Path) : G (Path.clamp a t X) = G X := by
    simp only [G, clamp_clamp le_rfl hab.le hbt.le, clamp_clamp hab.le hbt.le le_rfl]
  have hsplit := Foundations.bridgeSplit s a t hsa (hab.trans hbt) x y L G hL hG
  simp_rw [hg] at hsplit
  change (∫⁻ X, L (Path.clamp s a X) * G X ∂bridge s t x y) = _
  rw [hsplit]
  refine lintegral_congr fun u => ?_
  have hs := Foundations.bridgeSplit a b t hab hbt u y M R hM hR
  change (∫⁻ X, G X ∂bridge a t u y) = _ at hs
  rw [hs, ← mul_assoc]
  have hMR : Measurable (fun v =>
      (∫⁻ X, M X ∂bridge a b u v) * (∫⁻ X, R X ∂bridge b t v y)) := by
    have hm := hM.lintegral_kernel (κ := bridgeKernel a b)
    have hr := hR.lintegral_kernel (κ := bridgeKernel b t)
    simp only [Foundations.Measurability.bridgeKernel_apply] at hm hr
    exact (hm.comp (measurable_const.prodMk measurable_id)).mul
      (hr.comp (measurable_id.prodMk measurable_const))
  have hD := Foundations.FeynmanKac.measurable_joinDensity a b t u y
  have hp : Measurable (fun v => Foundations.FeynmanKac.joinDensity a b t u y v *
      ((∫⁻ X, M X ∂bridge a b u v) * (∫⁻ X, R X ∂bridge b t v y))) :=
    hD.mul hMR
  change Foundations.FeynmanKac.joinDensity s a t x y u * (∫⁻ X, L X ∂bridge s a x u) *
    (∫⁻ v, Foundations.FeynmanKac.joinDensity a b t u y v *
      ((∫⁻ X, M X ∂bridge a b u v) * (∫⁻ X, R X ∂bridge b t v y))) = _
  rw [← lintegral_const_mul _ hp]
  exact lintegral_congr fun v => by ac_rfl

end KPZ.Removal
