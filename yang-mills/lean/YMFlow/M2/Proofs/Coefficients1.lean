module

public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Proposition p.coefficients, first half

`a_{m,1} → -κ log b` at an exponential rate, and the convergence of `s_m`: the limit `a_{∞,1}` is
`-κ log b` by p.oneloop, and the rate is that of the named limits of the flow (`Fd.isLimit`).
-/

public section

namespace YMFlow.M2.Proofs.Coefficients1

open YMFlow Filter Topology

/-- A sequence bounded by `C e^{-r m}`, `r > 0`, is summable and tends to zero. -/
private theorem summable_of_rate {f : ℕ → ℝ} {r C : ℝ} (hr : 0 < r)
    (hf : ∀ m : ℕ, |f m| ≤ C * Real.exp (-(r * m))) :
    Summable f ∧ Tendsto f atTop (𝓝 0) := by
  have hg : Summable fun m : ℕ => C * Real.exp (-(r * m)) := by
    refine (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hr)).mul_left C |>.congr fun m => ?_
    congr 2
    ring
  have hs : Summable f := Summable.of_norm_bounded hg fun m => by simpa using hf m
  exact ⟨hs, hs.tendsto_atTop_zero⟩

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.OneLoop.Stmt N ε K) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) →
    _root_.YMFlow.M2.Coefficients1.Stmt N ε K := by
  intro N ε K hOne _ q hq Fd
  have hinf : Fd.ainf 1 = -(kappa N * Real.log K.b) := hOne q hq Fd
  obtain ⟨c', ν, hc', -, ⟨C, hC⟩, -⟩ := Fd.isLimit
  have hb : ∀ m : ℕ, |Fd.a m 1 + kappa N * Real.log K.b| ≤ C * Real.exp (-(c' * m)) := by
    intro m
    have := hC m 1 le_rfl hq
    rwa [hinf, sub_neg_eq_add] at this
  obtain ⟨hs, ht⟩ := summable_of_rate hc' hb
  refine ⟨hinf, ⟨c', C, hc', hb⟩, ?_, ⟨-∑' i, (Fd.a i 1 + kappa N * Real.log K.b), ?_⟩⟩
  · have := ht.add_const (-(kappa N * Real.log K.b))
    simpa using this
  · exact hs.hasSum.tendsto_sum_nat.neg

end YMFlow.M2.Proofs.Coefficients1
