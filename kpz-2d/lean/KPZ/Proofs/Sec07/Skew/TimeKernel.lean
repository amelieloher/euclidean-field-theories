module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The two time orders of the past heat convolution in Steps 2 and 3 of the proof of Lemma 7.4.
The rates are half the squared length at the first test and half the sum at the other tests. -/

open MeasureTheory Set intervalIntegral

namespace KPZ.Skew

/-- The portion of the past integral lying between the two observation times. -/
@[expose] public noncomputable def timeKernel (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s) - b * s)

/-- The integrand in the first time order of (7.5). -/
@[expose] public noncomputable def firstOrder (a b t s : ℝ) : ℝ :=
  Real.exp (-a * |t - s| - b * |s|)

private theorem firstOrder_of_nonpos {a b t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ 0) :
    firstOrder a b t s = Real.exp (-a * t) * Real.exp ((a + b) * s) := by
  rw [firstOrder, abs_of_nonneg (sub_nonneg.mpr (hs.trans ht)), abs_of_nonpos hs,
    ← Real.exp_add]
  congr 1
  ring

private theorem firstOrder_of_mem {a b t s : ℝ} (hs : s ∈ Icc 0 t) :
    firstOrder a b t s = Real.exp (-a * (t - s) - b * s) := by
  rw [firstOrder, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]

private theorem firstOrder_integrableOn {a b t : ℝ} (hab : 0 < a + b) (ht : 0 ≤ t) :
    IntegrableOn (firstOrder a b t) (Iic t) := by
  have hp : IntegrableOn (firstOrder a b t) (Iic 0) :=
    ((integrableOn_exp_mul_Iic hab 0).const_mul (Real.exp (-a * t))).congr <|
      (ae_restrict_iff' measurableSet_Iic).2 (Filter.Eventually.of_forall
        (fun _ hs => (firstOrder_of_nonpos ht hs).symm))
  have hc : Continuous (firstOrder a b t) := by unfold firstOrder; fun_prop
  have hi : IntegrableOn (firstOrder a b t) (Ioc 0 t) :=
    (hc.intervalIntegrable 0 t).1
  simpa only [Iic_union_Ioc_eq_Iic ht] using hp.union hi

public theorem integral_firstOrder_past {a b t : ℝ} (hab : 0 < a + b) (ht : 0 ≤ t) :
    (∫ s in Iic 0, firstOrder a b t s) = Real.exp (-a * t) / (a + b) := by
  calc
    _ = ∫ s in Iic 0, Real.exp (-a * t) * Real.exp ((a + b) * s) :=
      setIntegral_congr_fun measurableSet_Iic (fun _ hs => firstOrder_of_nonpos ht hs)
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hab]
      simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, one_mul]

public theorem integral_firstOrder_recent {a b t : ℝ} (hab : 0 < a + b) (ht : 0 ≤ t) :
    (∫ s in Iic t, firstOrder a b t s) =
      Real.exp (-a * t) / (a + b) + timeKernel a b t := by
  have h := integral_Iic_sub_Iic ((firstOrder_integrableOn hab ht).mono_set
    (Iic_subset_Iic.mpr ht)) (firstOrder_integrableOn hab ht)
  rw [integral_firstOrder_past hab ht] at h
  have he : (∫ s in (0 : ℝ)..t, firstOrder a b t s) = timeKernel a b t :=
    integral_congr (fun _ hs => firstOrder_of_mem (by simpa only [uIcc_of_le ht] using hs))
  linarith only [h, he]

public theorem timeKernel_swap (a b t : ℝ) : timeKernel b a t = timeKernel a b t := by
  have h := integral_comp_sub_left (a := 0) (b := t)
    (fun s : ℝ => Real.exp (-a * (t - s) - b * s)) t
  rw [sub_self, sub_zero] at h
  unfold timeKernel
  rw [← h]
  congr 1
  funext s
  congr 1
  ring

public theorem timeKernel_past_difference {a b t : ℝ} (hab : 0 < a + b) :
    (Real.exp (-a * t) - Real.exp (-b * t)) / (a + b) =
      ((b - a) / (a + b)) * timeKernel a b t := by
  let f := fun s : ℝ => Real.exp (-a * (t - s) - b * s)
  have hd (s : ℝ) : HasDerivAt f ((a - b) * f s) s := by
    have hg : HasDerivAt (fun s : ℝ => -a * (t - s) - b * s) (a - b) s := by
      convert (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-a)).sub
        ((hasDerivAt_id s).const_mul b) using 1
      · rfl
      · ring
    simpa only [f, mul_comm (a - b)] using hg.exp
  have hf : Continuous (fun s => (a - b) * f s) := by unfold f; fun_prop
  have h := integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hf.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at h
  change (a - b) * timeKernel a b t = f t - f 0 at h
  simp only [f, sub_self, mul_zero, zero_sub, sub_zero] at h
  field_simp [hab.ne']
  rw [show -(t * b) = -(b * t) by ring]
  rw [show -(b * t) = -b * t by ring, show -(a * t) = -a * t by ring]
  rw [show (b - a) * timeKernel a b t = -((a - b) * timeKernel a b t) by ring, h]
  simp only [neg_sub]
  congr 2
  ring

public theorem timeKernel_error {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ t - timeKernel a b t ∧ t - timeKernel a b t ≤ (a + b) * t ^ 2 / 2 := by
  let e := fun s : ℝ => Real.exp (-a * (t - s) - b * s)
  let g := fun s : ℝ => a * (t - s) + b * s
  have he : Continuous e := by unfold e; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h1 : (∫ s in (0 : ℝ)..t, (1 : ℝ) - e s) = t - timeKernel a b t := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 t)
      (he.intervalIntegrable 0 t), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one, timeKernel, e]
  have h2 : (∫ s in (0 : ℝ)..t, g s) = (a + b) * t ^ 2 / 2 := by
    let F := fun s : ℝ => a * t * s + (b - a) * (s ^ 2 / 2)
    have hF (s : ℝ) : HasDerivAt F (g s) s := by
      convert ((hasDerivAt_id s).const_mul (a * t)).add
        ((((hasDerivAt_pow 2 s).div_const 2).const_mul (b - a))) using 1
      · rfl
      · dsimp only [g]
        norm_num
        ring
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hg.intervalIntegrable 0 t)]
    unfold F
    ring
  rw [← h1, ← h2]
  constructor
  · apply intervalIntegral.integral_nonneg ht
    intro s hs
    have hpos : 0 ≤ g s := add_nonneg (mul_nonneg ha (sub_nonneg.mpr hs.2)) (mul_nonneg hb hs.1)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by unfold g at hpos; linarith only [hpos]))
  · apply intervalIntegral.integral_mono_on ht
      ((continuous_const.sub he).intervalIntegrable 0 t) (hg.intervalIntegrable 0 t)
    intro s _
    have h := Real.add_one_le_exp (-a * (t - s) - b * s)
    change 1 - e s ≤ g s
    unfold e g
    linarith only [h]

end KPZ.Skew
