module

public import SigmaModel.Statements.Step.Low
public import SigmaModel.Statements.Exp.Scales

/-! Scalar and cutoff scale bounds used in nominal regularity (L2088–L2090). -/

public section

namespace SigmaModel.NominalFold

theorem eps_bounds {X : StepData} (h : X.IsNormal) : 0 ≤ X.eps ∧ X.eps ≤ 1 := by
  have hb : 1 ≤ Real.sqrt X.b := Real.one_le_sqrt.mpr h.strength
  unfold StepData.eps
  exact ⟨by positivity, inv_le_one_of_one_le₀ hb⟩

theorem drop_bound {X : StepData} {n : ℕ} {K : ℝ} (h : X.IsNormal)
    (hK : |(X.formalOut n).d₂| + |(X.formalOut n).d₄| ≤ K) :
    |X.drop n| ≤ K * X.eps ^ 2 := by
  obtain ⟨he, he'⟩ := eps_bounds h
  have hp : X.eps ^ 4 ≤ X.eps ^ 2 := pow_le_pow_of_le_one he he' (by decide)
  unfold StepData.drop
  calc
    _ ≤ |X.eps ^ 2 * (X.formalOut n).d₂| + |X.eps ^ 4 * (X.formalOut n).d₄| :=
      abs_add_le _ _
    _ ≤ X.eps ^ 2 * (|(X.formalOut n).d₂| + |(X.formalOut n).d₄|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg he _),
        abs_of_nonneg (pow_nonneg he _), mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
    _ ≤ _ := by rw [mul_comm K]; gcongr

theorem u'_sq_bound {X : StepData} {m : ℕ} {K : ℝ} (h : X.IsLarge m K) :
    X.u' ^ 2 ≤ 16 * X.eps ^ 2 * X.big ^ 2 := by
  have he := (eps_bounds h.normal).1
  have hp : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hu : X.u' ≤ 4 * (X.eps * X.big) := by
    calc
      X.u' ≤ 2 * X.u := h.ratioU.2.2
      _ ≤ 2 * (2 * (X.eps * X.p)) := mul_le_mul_of_nonneg_left h.window.2 (by norm_num)
      _ ≤ 4 * (X.eps * X.big) := by
        rw [show (2 : ℝ) * (2 * (X.eps * X.p)) = 4 * (X.eps * X.p) by ring]
        gcongr
  calc
    _ ≤ (4 * (X.eps * X.big)) ^ 2 :=
      pow_le_pow_left₀ (h.ratioU.1.trans_le h.ratioU.2.1).le hu 2
    _ = _ := by ring


end SigmaModel.NominalFold
