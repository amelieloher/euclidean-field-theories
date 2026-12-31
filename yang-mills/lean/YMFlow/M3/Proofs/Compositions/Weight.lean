module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.Lib.Series.PK1

/-!
# l.compositions, helper: the weights

`W(v) = 1 + ‖v‖` and `L_R(v) = log R + log(2 + ‖v‖)` (sup norm). Peetre's inequality
`W(w-u)^e ≤ W(w)^e W(u)^{|e|}`, `L_R(w-u) ≤ L_R(w) W(u)`; an exponential absorbs a power of `W`; the weighted
counting `Σ_s W(x - pos s)^M exp(-c‖x - pos s‖) ≤ K` uniformly in `x`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

theorem Wt_rpow_mono {e e' : ℝ} (h : e ≤ e') (v : Dir → ℝ) : Lib.Series.Wt v ^ e ≤ Lib.Series.Wt v ^ e' :=
  Real.rpow_le_rpow_of_exponent_le (Lib.Series.one_le_Wt v) h

end YMFlow.M3.Proofs.Compositions
