module

import KPZ.Proofs.Common.LimitMeasurability
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Units
import KPZ.Statements.Sec11.LimitInstances

/-! # Gain identities and laws used in the tail bounds -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.WindowProof

/-- Translating the landscape translates both endpoint positions and both times. -/
public theorem gain_translate (a : ℝ) (b : Plane) (Z : Landscape × LimitHeight)
    (s t : ℝ) (hst : s < t) (x y : Plane) :
    landscapeGain (translateLimit a b Z).1 s t hst x y =
      landscapeGain Z.1 (s + a) (t + a) (by linarith) (x + b) (y + b) := by
  have ht : t + a - (s + a) = t - s := by ring
  have hx : x + b - (y + b) = x - y := by abel
  unfold landscapeGain landscapeValue
  rw [ht, hx]
  rfl

private theorem unit_gain_shear (L : Landscape) (e x y : Plane) :
    landscapeGain (shearLandscape e L) 0 1 zero_lt_one x y =
      landscapeGain L 0 1 zero_lt_one x (y - e) := by
  unfold landscapeGain landscapeValue
  simp only [shearLandscape, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, zero_smul, one_smul, sub_zero, mul_one]
  rw [show x - (y - e) = (x - y) + e by abel, norm_add_sq_real,
    inner_sub_left, inner_sub_right]
  rw [real_inner_comm x e, real_inner_comm y e]
  ring

private theorem measurable_shear (e : Plane) : Measurable (shearLandscape e) := by
  unfold shearLandscape
  fun_prop

/-- Translation invariance of any measurable event of the landscape. -/
public theorem measure_translate_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Landscape × LimitHeight} (hZ : Measurable Z)
    {a : ℝ} {b : Plane}
    (h : P.map (fun ω => translateLimit a b (Z ω)) = P.map Z)
    {A : Set Landscape} (hA : MeasurableSet A) :
    P {ω | (translateLimit a b (Z ω)).1 ∈ A} = P {ω | (Z ω).1 ∈ A} := by
  let B := (Prod.fst : Landscape × LimitHeight → Landscape) ⁻¹' A
  have hm : MeasurableSet B := measurable_fst hA
  calc
    _ = (P.map (fun ω => translateLimit a b (Z ω))) B :=
      (Measure.map_apply ((KPZ.measurable_translateLimit a b).comp hZ) hm).symm
    _ = (P.map Z) B := by rw [h]
    _ = _ := Measure.map_apply hZ hm

private theorem measure_shear_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → Landscape} (hL : Measurable L) {e : Plane}
    (h : P.map (fun ω => shearLandscape e (L ω)) = P.map L)
    {A : Set Landscape} (hA : MeasurableSet A) :
    P {ω | shearLandscape e (L ω) ∈ A} = P {ω | L ω ∈ A} := by
  calc
    _ = (P.map (fun ω => shearLandscape e (L ω))) A :=
      (Measure.map_apply ((measurable_shear e).comp hL) hA).symm
    _ = (P.map L) A := by rw [h]
    _ = _ := Measure.map_apply hL hA

/-- At fixed times, the weighted gain defines a measurable function of the landscape. -/
public theorem measurable_gain_eval (s t : ℝ) (hst : s < t) (x y : Plane) :
    Measurable (fun L : Landscape => landscapeGain L s t hst x y) :=
  let p : OrderedTimes × (Plane × Plane) := (⟨(s,t), hst⟩, (x,y))
  have hc : Continuous (fun L : Landscape => L p) := continuous_eval_const p
  hc.measurable.add measurable_const

/-- A unit-time gain at any spatial pair has the same one-point tail as at the origin. -/
public theorem unit_gain_event_eq
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    {η : Mollifier} {Cw : ℝ} (hw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hZ : IsStrongLimit η Cw P Z)
    (x y : Plane) (z : ℝ) :
    P {ω | z < |landscapeGain (Z ω).1 0 1 zero_lt_one x y|} =
      P {ω | z < |landscapeGain (Z ω).1 0 1 zero_lt_one 0 0|} := by
  have hm := hZ.choose_spec.2.1
  obtain ⟨htr, hsh⟩ := ((h2 η Cw hw).2 Ω P Z hZ).2.2.2.2.2
  have hA (x y : Plane) :
      MeasurableSet {L : Landscape | z < |landscapeGain L 0 1 zero_lt_one x y|} :=
    measurableSet_lt measurable_const (measurable_gain_eval 0 1 zero_lt_one x y).norm
  have he := measure_translate_eq hm (htr 0 x) (hA 0 (y - x))
  have hs := measure_shear_eq hm.fst (hsh (x - y)) (hA 0 0)
  simp only [mem_ofPred_eq, gain_translate, add_zero, zero_add, sub_add_cancel] at he
  simp only [mem_ofPred_eq, unit_gain_shear, zero_sub, neg_sub] at hs
  exact he.trans hs

end KPZ.WindowProof
