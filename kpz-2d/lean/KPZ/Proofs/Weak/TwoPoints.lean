module

public import KPZ.Statements.Weak.TwoPointsSteps
import KPZ.Proofs.Weak.TwoPoints.Reduction
import KPZ.Proofs.Weak.TwoPoints.Density

/-!
# Paper 1, Remark 6.7: what is proved

* `KPZ.Weak.TwoPoints.integrable_twoPointsDensity`: the density `p_1(y) p_1(z) a(y,z)` of
  `(e.ex.a)` (`paper-weak/sections/06-expansion.tex:72-77`) is integrable on `(ℝ²)²`.
* `KPZ.Weak.twoPoints_of_steps`: Remark 6.7 (`KPZ.Weak.TwoPoints.Stmt`) follows from the
  identification of the coefficient of order one at fixed cutoff and side
  (`KPZ.Weak.TwoPoints.FixedCutoff.Stmt`) and the limit of these coefficients
  (`KPZ.Weak.TwoPoints.Limit.Stmt`), by the uniqueness of coefficients and of their limits
  (`06-expansion.tex:79-83`).
-/

namespace KPZ.Weak

/-- **Remark 6.7 of paper 1, reduced to its two steps.** -/
public theorem twoPoints_of_steps (h1 : TwoPoints.FixedCutoff.Stmt)
    (h2 : TwoPoints.Limit.Stmt) : TwoPoints.Stmt :=
  TwoPoints.twoPoints_of_integrable_of_steps TwoPoints.integrable_twoPointsDensity h1 h2

end KPZ.Weak
