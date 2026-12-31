module

public import SigmaModel.Statements.Cal.Support

/-!
# CalConstantSupport, P2:L4651–4654

Constant cutoff factors keep every running input in the closed support.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

noncomputable section

theorem CalConstantSupport.proof : CalConstantSupport.Stmt := by
  intro s hs D r _ _ ref i
  let _ := s.levelNeZero hs ref i
  intro V hV hχ
  refine subset_closure ?_
  change 0 < compactWeight r.t (D.b i.val) ((D.laws ref).U i) V
  unfold compactWeight
  rw [ite_eq_left hV, Finset.prod_congr rfl (fun x _ => hχ x), Finset.prod_const_one, mul_one]
  exact Real.exp_pos _

end
end SigmaModel
