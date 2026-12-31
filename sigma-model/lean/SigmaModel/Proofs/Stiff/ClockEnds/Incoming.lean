module

public import SigmaModel.Defs.Hist.Hypotheses

/-! Monotonicity of the incoming history estimates (P2:L1968–1980, L2459–2463). -/

public section

open SigmaModel.Compact

namespace SigmaModel.Hist.Incoming

/-- Increasing the prefactor, exponent, or starting margin, or decreasing the rate, preserves
the incoming bounds when the strength is at least one. -/
theorem mono {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData X Y (Site R R) J n} {C C' α α' : ℝ} {P P' s s' : ℕ}
    (h : Incoming d C P α s) (hb : 1 ≤ d.b) (hC₀ : 0 ≤ C)
    (hC : C ≤ C') (hP : P ≤ P') (hα : α' ≤ α) (hs : s ≤ s') :
    Incoming d C' P' α' s' := by
  have hb₀ : 0 ≤ d.b := zero_le_one.trans hb
  have hC' : 0 ≤ C' := hC₀.trans hC
  have hpow := pow_le_pow_right₀ hb hP
  have hbase := mul_le_mul hC hpow (pow_nonneg hb₀ P) hC'
  have hdecay (l : ℕ) : Real.exp (-α * l) ≤ Real.exp (-α' * l) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hα) (Nat.cast_nonneg l))
  refine
    { bounds := fun r hr m I v hI hv =>
        (h.bounds r hr m I v hI hv).trans
          (mul_le_mul hbase (hdecay _) (Real.exp_nonneg _) (mul_nonneg hC' (pow_nonneg hb₀ _)))
      jetAgreement := fun r hr r' hr' m I v hI hv i l hI' hi =>
        (h.jetAgreement r hr r' hr' m I v hI hv i l hI' hi).trans
          (mul_le_mul hbase (hdecay _) (Real.exp_nonneg _) (mul_nonneg hC' (pow_nonneg hb₀ _)))
      increment := fun A l hl r₀ h₀ r₁ h₁ r₀' h₀' r₁' h₁' e₀ e₁ f₀ f₁ =>
        (h.increment A l (hs.trans hl) r₀ h₀ r₁ h₁ r₀' h₀' r₁' h₁' e₀ e₁ f₀ f₁).trans ?_ }
  exact mul_le_mul (mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg A.card)) (hdecay _)
    (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hC' (pow_nonneg hb₀ _)) (Nat.cast_nonneg A.card))

end SigmaModel.Hist.Incoming
