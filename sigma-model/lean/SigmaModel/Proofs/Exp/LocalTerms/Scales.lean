module

public import SigmaModel.Statements.Exp.Scales

/-! # Scale conversion for LocalTerms (L1594–L1596). -/

public section

namespace SigmaModel.ExpLocalTerms

theorem local_scale (X : StepData) {K : ℝ} (hK : 1 ≤ K) (h : X.IsLarge 2 K) :
    0 < X.eps ∧ X.p ≤ X.big ∧ (X.M : ℝ) ≤ X.big ∧
    X.b * X.eps ^ 2 = 1 ∧ X.u ^ 2 ≤ 4 * X.big ^ 2 * X.eps ^ 2 ∧
    X.b * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K)) ≤
      17 * X.big ^ 4 * X.eps ^ 2 := by
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have he : 0 < X.eps := by unfold StepData.eps; positivity
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hM : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith [h.one_le_p]
  have hbe : X.b * X.eps ^ 2 = 1 := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt hb.le, mul_inv_cancel₀ hb.ne']
  have hU : X.u ≤ 2 * X.big * X.eps := by
    calc
      _ ≤ 2 * (X.eps * X.p) := h.window.2
      _ = 2 * X.p * X.eps := by ring
      _ ≤ _ := by gcongr
  have hu2 : X.u ^ 2 ≤ 4 * X.big ^ 2 * X.eps ^ 2 := by
    calc
      _ ≤ (2 * X.big * X.eps) ^ 2 := pow_le_pow_left₀ h.ratioU.1.le hU 2
      _ = _ := by ring
  have hu4 : X.b * X.u ^ 4 ≤ 16 * X.big ^ 4 * X.eps ^ 2 := by
    calc
      _ ≤ X.b * (2 * X.big * X.eps) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.ratioU.1.le hU 4) hb.le
      _ = 16 * X.big ^ 4 * X.eps ^ 2 * (X.b * X.eps ^ 2) := by ring
      _ = _ := by rw [hbe, mul_one]
  have htail : X.b ^ 2 * Real.exp (-(X.M : ℝ) / K) ≤ 1 := by
    refine le_trans ?_ h.tail
    have hfactor : 1 ≤ K * X.big ^ 2 := one_le_mul_of_one_le_of_one_le hK
      (one_le_pow₀ h.normal.big)
    nlinarith [mul_nonneg (sub_nonneg.mpr hfactor)
      (show 0 ≤ X.b ^ 2 * Real.exp (-(X.M : ℝ) / K) by positivity)]
  have htail' : X.b * Real.exp (-(X.M : ℝ) / K) ≤ X.eps ^ 2 := by
    apply le_of_mul_le_mul_left _ hb
    rw [hbe]
    nlinarith
  have hbig : 1 ≤ X.big ^ 4 := one_le_pow₀ h.normal.big
  refine ⟨he, hp, hM, hbe, hu2, ?_⟩
  rw [mul_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (sq_nonneg X.eps)]

theorem local_small (X : StepData) {K J : ℝ} (hK : 16 ≤ K)
    (hJ : 0 ≤ J) (hKJ : 16 * J ≤ K) (h : X.IsLarge 2 K) :
    X.u' ≤ 1 ∧ J * X.u ^ 2 ≤ 1 / 2 := by
  have hpos : 0 < X.eps := by
    have := h.normal.strength
    unfold StepData.eps
    positivity
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hbig : X.big ≤ X.big ^ 2 := le_self_pow₀ h.normal.big (by decide)
  have hU : K * X.u ≤ 2 := by
    have hh := h.window.2
    have hle : K * X.u ≤ 2 * (K * X.big ^ 2 * X.eps) := by
      calc
        _ ≤ K * (2 * (X.eps * X.p)) := mul_le_mul_of_nonneg_left hh (by linarith)
        _ ≤ 2 * (K * X.big ^ 2 * X.eps) := by
          rw [show K * (2 * (X.eps * X.p)) = 2 * (K * X.p * X.eps) by ring]
          gcongr
          exact hp.trans hbig
    linarith [h.small]
  have hu : X.u ≤ 1 / 8 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) h.ratioU.1.le]
  constructor
  · linarith [h.ratioU.2.2]
  · have hju : J * X.u ≤ 1 / 8 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hKJ) h.ratioU.1.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hJ h.ratioU.1.le)]

end SigmaModel.ExpLocalTerms

