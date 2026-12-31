module

public import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Evaluation at an interior bridge time

Split a bridge at the observation time. The second subbridge starts at the
joining point, so its evaluation has the joining density. This applies both
to the midpoint multiplier and to pulling back Lebesgue null sets.
-/

open MeasureTheory KPZ KPZ.Foundations.FeynmanKac
open scoped ENNReal

namespace KPZ.Foundations.FormBound

public theorem lintegral_bridge_eval {n : ℕ} {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (x y : Fin n → Plane) {F : (Fin n → Plane) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F (fun i => X i r) ∂Measure.pi (fun i => bridge 0 t (x i) (y i)) =
      ∫⁻ z, joinDensityPi 0 r t x y z * F z := by
  let G (X : Fin n → Path) := F (fun i => X i r)
  have hG : Measurable G := hF.comp (Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval r).comp (measurable_pi_apply i))
  have hs := FeynmanKac.piSplit hr hrt x y
    (F₁ := fun _ => 1) measurable_const hG
  have he (X : Fin n → Path) : G (fun i => Path.clamp r t (X i)) = G X := by
    simp only [G, FeynmanKac.clamp_apply_of_mem _ le_rfl hrt.le]
  simp only [he, one_mul, lintegral_const, measure_univ, mul_one] at hs
  rw [hs]
  refine lintegral_congr fun z => ?_
  congr 1
  rw [FeynmanKac.lintegral_pi_bridge r t z y hG]
  calc
    _ = ∫⁻ _b : Fin n → C(unitInterval, Plane), F z ∂Measure.pi (fun _ => stdBridge) := by
      apply lintegral_congr_ae
      filter_upwards [FeynmanKac.ae_pi_zero n] with b hb
      exact congrArg F (funext fun i => FeynmanKac.bridgePath_start r t (z i) (y i) (b i) (hb i))
    _ = _ := by simp

/-- An almost-everywhere property of the particle coordinates holds at any interior bridge time. -/
public theorem ae_bridge_eval {n : ℕ} {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (x y : Fin n → Plane) {P : (Fin n → Plane) → Prop}
    (hP : MeasurableSet {z | P z}) (hae : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ X ∂Measure.pi (fun i => bridge 0 t (x i) (y i)), P (fun i => X i r) := by
  let F : (Fin n → Plane) → ℝ≥0∞ := (Set.compl {z | P z}).indicator 1
  have hm : Measurable F := measurable_const.indicator hP.compl
  have hzero : (∫⁻ X, F (fun i => X i r) ∂Measure.pi (fun i => bridge 0 t (x i) (y i))) = 0 := by
    rw [lintegral_bridge_eval hr hrt x y hm]
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hae] with z hz
    have hfz : F z = 0 := Set.indicator_of_notMem (show z ∉ {z | P z}ᶜ from not_not_intro hz) _
    rw [hfz, mul_zero]
  have hEval : Measurable (fun X : Fin n → Path => fun i => X i r) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval r).comp (measurable_pi_apply i)
  filter_upwards [(lintegral_eq_zero_iff (hm.comp hEval)).mp hzero] with X hX
  by_contra hn
  have hX' : F (fun i => X i r) = 0 := hX
  dsimp only [F] at hX'
  rw [Set.indicator_of_mem hn, Pi.one_apply] at hX'
  exact one_ne_zero hX'

end KPZ.Foundations.FormBound
