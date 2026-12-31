module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.OneStep.OneStep01

/-!
# YMFlow.Lib.OneStep.OneStep03

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Local`
- `YMFlow.M3.Proofs.Spin.Frame`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Σ_X (1 + d(X))^k ‖a_X‖_{C^j}` converges. -/
theorem summable_pow_cNorm (W : LocalTerms N c Cj) (k j : ℕ) :
    Summable fun X : Finset (Link ℤ) => (1 + (dOrigin X : ℝ)) ^ k * (cNorm (W.a X) X j).toReal := by
  have hs := ENNReal.summable_toReal (weighted_ne_top W j)
  refine Summable.of_nonneg_of_le (fun X => by positivity) (fun X => ?_)
    (hs.mul_left (k.factorial * Real.exp c / c ^ k))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((YMFlow.Lib.Misc.pow_le_exp _ W.c_pos k _ (Nat.cast_nonneg _))) ENNReal.toReal_nonneg

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `w_{i'}(e') = [e'.2 = i']`. -/
def wv (i' : Dir) (e' : Link ℤ) : ℝ := if e'.2 = i' then 1 else 0

theorem abs_wv_le (i' : Dir) (e' : Link ℤ) : |wv i' e'| ≤ 1 := by
  unfold wv; split_ifs <;> simp

end YMFlow.Lib.OneStep
