module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M1.Statements.OneStep
import YMFlow.Lib.Misc.Misc07

/-!
# YMFlow.Lib.Misc.XU3

Library subject `Misc`: small lemmas with the same type in an M1 and an M2 proof, copied here from the M2 proof unchanged
except for the namespace (and `private` dropped). Sources:

- `one_lt_log`: `YMFlow.M2.Proofs.ThirdOrder` (this text) and `YMFlow.M1.Proofs.PolyZero` (`one_lt_log_of_three_le`)
- `fullJoint_map_fst`, `div_le_ofReal`: `YMFlow.M2.Proofs.JensenP` (this text) and `YMFlow.M1.Proofs.Jensen` (`Ident.lean`)
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem one_lt_log {β : ℝ} (hβ : 3 ≤ β) : 1 < Real.log β := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

/-- `U_m` has the law `law m`. -/
theorem fullJoint_map_fst (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    (F.fullJoint m hm1).map (fun p => p.1.1) = F.law m hm1.prev := by
  haveI := F.isProbabilityMeasure_chainLaw m hm1.prev
  have h : (F.fullJoint m hm1).map (fun p => p.1.1) =
      ((F.law m hm1.prev).prod ((noiseField N (F.side (m + 1)) (F.βs m)).prod
        (omegaLaw (F.side (m + 1))))).map Prod.fst := by
    rw [Flow.fullJoint, Measure.map_map (by fun_prop) (Lib.Misc.measurable_phi F m hm1)]
    rfl
  rw [h, Measure.map_fst_prod]
  simp

theorem div_le_ofReal {a b : ℝ≥0∞} {x y : ℝ} (hy : 0 < y) (ha : a ≤ ENNReal.ofReal x)
    (hb : ENNReal.ofReal y ≤ b) : a / b ≤ ENNReal.ofReal (x / y) := by
  rw [ENNReal.ofReal_div_of_pos hy]
  exact ENNReal.div_le_div ha hb

end YMFlow.Lib.Misc
