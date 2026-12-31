module

public import KPZ.Proofs.Sec07.Skew.TimeKernel

/-! The two time orders of the past heat kernel in Step 2 of the proof of Lemma 7.4. -/

open MeasureTheory Set

namespace KPZ.Skew

/-- The order difference with the correction in the first position. -/
public theorem first_position_difference {a b t : ℝ} (hab : 0 < a + b) (ht : 0 ≤ t) :
    (∫ s in Iio t, firstOrder a b t s) - (∫ s in Iio 0, firstOrder b a t s) =
      (2 * b / (a + b)) * timeKernel a b t := by
  have hba : 0 < b + a := by rwa [add_comm]
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio,
    integral_firstOrder_recent hab ht, integral_firstOrder_past hba ht]
  rw [add_comm b a, add_sub_right_comm, ← sub_div, timeKernel_past_difference hab]
  field_simp [hab.ne']
  ring

/-- The order difference with the correction in either of the other positions. -/
public theorem other_position_difference {a b t : ℝ} (hab : 0 < a + b) (ht : 0 ≤ t) :
    (∫ s in Iio 0, firstOrder a b t s) - (∫ s in Iio t, firstOrder b a t s) =
      -(2 * a / (a + b)) * timeKernel a b t := by
  have hba : 0 < b + a := by rwa [add_comm]
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio,
    integral_firstOrder_past hab ht, integral_firstOrder_recent hba ht]
  rw [add_comm b a, sub_add_eq_sub_sub, ← sub_div, timeKernel_past_difference hab,
    timeKernel_swap]
  field_simp [hab.ne']
  ring

end KPZ.Skew
