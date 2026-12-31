module

public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.Misc.Misc09

/-!
# YMFlow.Lib.Misc.XS1

Library subject `Misc`: a lemma with the same type in two M2 proofs, copied here unchanged except for its
namespace. Sources:

- `YMFlow.M2.Proofs.HSEquation` (`Kern.lean`: `condLaw_univ_le`, this proof)
- `YMFlow.M2.Proofs.JensenP` (`JensenP.lean`: `condLaw_univ_le`, private, another proof of the same type)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **`P̃_V` has mass at most one.** -/
theorem condLaw_univ_le (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    F.condLaw m hm1 V Set.univ ≤ 1 := by
  unfold Flow.condLaw
  rw [Measure.smul_apply, smul_eq_mul]
  set a := ((Lib.Misc.nu F m).withDensity (F.condDensity m hm1 V)) Set.univ
  rcases eq_or_ne a 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne a ⊤ with ht | ht
  · simp [ht]
  rw [ENNReal.inv_mul_cancel h0 ht]

end YMFlow.Lib.Misc
