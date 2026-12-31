module

public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.SUChart.SUChart05

/-!
# YMFlow.Lib.Taylor.XT1

Library subject `Taylor`: a lemma held by two M3 proofs, copied here from one of them unchanged except for its
namespace. Sources:

- `YMFlow.M3.Proofs.Insert.Ga` (`smoothM_frame`: the canonical copy, proved from library lemmas only)
- `YMFlow.M3.Proofs.Planes.Coef` (`smoothM_frame`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable {N : ℕ}

/-- The value of a kernel in transport frames is smooth in `t`. -/
theorem smoothM_frame {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S')
    (s : S) (s' : S') : YMFlow.Lib.Taylor.SmoothM fun t => F.frame X dS dS' t s s' := by
  unfold TKer.frame
  simp only [YMFlow.Lib.SUChart.Upsilon_eq_Ex]
  exact (YMFlow.Lib.Taylor.smoothM_Ex X _).mul (YMFlow.Lib.Taylor.SmoothM.sum _ fun n _ => YMFlow.Lib.Taylor.SmoothM.smul (contDiff_id.pow (n : ℕ)) (YMFlow.Lib.Taylor.SmoothM.const _))

end YMFlow.Lib.Taylor
