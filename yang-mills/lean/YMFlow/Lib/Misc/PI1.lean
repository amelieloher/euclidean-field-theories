module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Ring
public import YMFlow.Paper.Defs.AppB

/-!
# The continuum quantities of Appendix B scale (from x.scaling and x.extension)

From the proofs of x.scaling (M3, `YMFlow.M3.Proofs.Scaling`, file `Cont.lean`) and x.extension
(`YMFlow.M3.Proofs.Extension`), used also for l.annulus, moved unchanged except for the namespace
: `|cx|² = c²|x|²`, `|cx| = c|x|` (`c ≥ 0`), `ς_{cR}(cx) = ς_R(x)` (`c > 0`),
`𝔮(cx) = c²𝔮(x)`, `(cx)^⊥ = c x^⊥`, `𝔷_X(ct) = c 𝔷_X(t)`, and the continuity of `|·|` (`continuous_enorm4`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ}

theorem esq_smul (c : ℝ) (x : Dir → ℝ) : esq (c • x) = c ^ 2 * esq x := by
  simp only [esq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem enorm4_smul {c : ℝ} (hc : 0 ≤ c) (x : Dir → ℝ) : enorm4 (c • x) = c * enorm4 x := by
  rw [enorm4, esq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, enorm4]

theorem varsig_smul {c : ℝ} (hc : 0 < c) (R : ℝ) (x : Dir → ℝ) : varsig (c * R) (c • x) = varsig R x := by
  rw [varsig, enorm4_smul hc.le, mul_div_mul_left _ _ hc.ne', varsig]

theorem qfrak_smul (c : ℝ) (x : Dir → ℝ) : qfrak (c • x) = c ^ 2 * qfrak x := by
  simp only [qfrak, Pi.smul_apply, smul_eq_mul]
  ring

theorem perpV_smul (c : ℝ) (x : Dir → ℝ) (i : Dir) : perpV (c • x) i = c * perpV x i := by
  simp only [perpV, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem zfrak_mul (X : Lie N) (c t : ℝ) : zfrak X (c * t) = c • zfrak X t := by
  simp only [zfrak, smul_smul]

theorem continuous_enorm4 : Continuous enorm4 := by
  unfold enorm4 esq; fun_prop

end YMFlow.Lib.Misc
