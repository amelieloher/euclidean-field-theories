module

public import KPZ.Statements.Sec05.Basic

/-! A lower bound for the logarithmic coupling factor. -/

namespace KPZ

/-- The coupling factor is at least one at radii at most one. -/
public theorem one_le_gammaFactor {η : Mollifier} {u₀ d v h : ℝ}
    (hw : WeakCoupling η u₀ d v) (hh : h ≤ 1) : 1 ≤ gammaFactor η d v h := by
  have hm : 0 < max h d := hw.d_pos.trans_le (le_max_right _ _)
  have hl : 0 ≤ Real.log (1 / max h d) :=
    Real.log_nonneg ((le_div_iff₀ hm).2 (by simpa using max_le hh hw.d_le_one))
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hw.coupling_pos.le (by positivity)) hl)

end KPZ
