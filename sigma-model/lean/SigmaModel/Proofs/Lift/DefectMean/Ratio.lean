module

public import SigmaModel.Proofs.Cost.LabelOne.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Statements.Lift.Error

/-! Consecutive strengths of a regular history are comparable (L3090–L3100, L4020): the bulk strengths differ by a
bounded increment (L2723), and each strength is within `M₀` of its bulk value. -/

public section

namespace SigmaModel.LiftDefectMean
open Tools

/-- The strengths of consecutive steps of a regular history have a bounded quotient. -/
theorem history_ratio {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L) {H M₀ : ℝ} (hH : 2 ≤ H) (hM : 0 ≤ M₀) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      ∀ {K : StepRules} {P Dlog C_L Pper : ℝ} {s : StepScales n} {β : ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
        {J m₀ : ℕ} {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
        LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
        1 ≤ B m₀ → ∀ i < m₀, b i ≤ Q * b (i + 1) ∧ b (i + 1) ≤ Q * b i := by
  let a := ((n : ℝ) - 2) * Real.log L / (2 * Real.pi - 1)
  have ha : 0 ≤ a := by
    have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    have h3 := Real.pi_gt_three
    exact div_nonneg (mul_nonneg (by linarith) h2) (by linarith)
  refine ⟨1 + a + 2 * M₀, by linarith, ?_⟩
  intro K P Dlog C_L Pper s β b B Y J m₀ t w _ _ hist hBm i hi
  have hsc := hist.1
  have hmN : m₀ ≤ s.N := hist.2.2.2.2.1.le.trans hist.2.1.le
  have hsL : s.L = L := congrArg StepScales.L hsc.1
  have hsH : s.H = H := congrArg StepScales.H hsc.1
  obtain ⟨hr, hB, hd⟩ := hsc.2.2.2 i (by omega)
  obtain ⟨hr', hB', hd'⟩ := hsc.2.2.2 (i + 1) (by omega)
  have hγ : 0 ≤ stiffGamma n s.L := by rw [hsL]; exact stiffGamma_nonneg hn (by omega)
  have hb : 1 ≤ b i := one_le_strength hγ (by rwa [hsH]) hr
  have hb' : 1 ≤ b (i + 1) := one_le_strength hγ (by rwa [hsH]) hr'
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hmono : B (i + 1) ≤ B i :=
    CostLabelOne.remaining_le hn hB hB' (pow_le_pow_right₀ hLr (Nat.le_succ i))
  have hgrow : B i ≤ B (i + 1) + a := by
    have hBi : 1 ≤ B (i + 1) := hBm.trans
      (CostLabelOne.remaining_le hn hB' (hsc.2.2.2 m₀ hmN).2.1 (pow_le_pow_right₀ hLr (by omega)))
    have h := CostLabelOne.strength_growth hn hL hBi (Nat.le_succ i) hB' hB
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Nat.cast_one, mul_one] using h
  have h1 := abs_le.mp hd
  have h2 := abs_le.mp hd'
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ a + 2 * M₀ by linarith) (show 0 ≤ b (i + 1) - 1 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ a + 2 * M₀ by linarith) (show 0 ≤ b i - 1 by linarith)]

end SigmaModel.LiftDefectMean
