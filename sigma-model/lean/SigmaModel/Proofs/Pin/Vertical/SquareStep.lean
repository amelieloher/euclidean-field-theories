module

public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Proofs.Pin.Vertical.SupNorm

/-! PinSquareStep, L4653–L4659: the labelwise gradient and square comparisons. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel

theorem PinSquareStep.proof : PinSquareStep.Stmt := by
  intro n L J _ R X Cfree k A p C ρ E hp hC hρ hρ₁
  dsimp only
  intro hm hs
  unfold PinSquareStepAt
  dsimp only
  intro i hi
  obtain ⟨he, he₁, hde, hdf, he₂⟩ := hs i.val hi
  let μ := R.law X J
  let h := fun l x q => liftAtSite (R.atLevel X k A l q).1 x
  let f := fun x q => ∑ y, X.liftPred R.grid Cfree i.val 1 x y • h (i.val + 1) y q
  let e := fun x q => h i.val x q - f x q
  let de := liftSpatialGrad (X.per i.val).step e
  let df := liftSpatialGrad (X.per i.val).step f
  have hgrad : liftSpatialGrad (X.per i.val).step (h i.val) =
      fun x q => de x q + df x q := by
    funext x q
    dsimp [de, df, e, liftSpatialGrad]
    abel
  have ht := pinSup_add_le μ p (by linarith : 1 ≤ p) de df
  have hK : ENNReal.ofReal (2 * C * E i.val) =
      2 * ENNReal.ofReal (C * E i.val) := by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨?_, ?_, he₂⟩
  · rw [hK]
    exact he₁.trans (by rw [mul_assoc, two_mul]; exact le_add_right le_rfl)
  · change pinSup μ p (liftSpatialGrad (X.per i.val).step (h i.val)) ≤ _
    rw [hgrad]
    refine ht.trans ?_
    rw [hK, mul_assoc]
    exact (add_le_add (hde.trans (mul_le_mul_right he₁ 2)) hdf).trans
      (le_of_eq (add_comm _ _))

end SigmaModel
