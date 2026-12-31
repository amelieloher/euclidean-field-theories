module

public import SigmaModel.Proofs.Screen.CommTwo.Fields

/-! Identify the finite plane sum with the commutator source at L6026. -/

@[expose] public section

namespace SigmaModel.ScreenCommTwo

open FormCalc

noncomputable section

variable {n t w : ℕ}

def commCoeff (A : Fin n × Fin n) (P : (Fin n × Fin n) × (Fin n × Fin n)) : ℂ :=
  ↑(((planeGen A.1 A.2).transpose *
    screenComm (planeGen P.1.1 P.1.2) (planeGen P.2.1 P.2.2)).trace / 4)

private theorem wedge_glue (X : Finset (Site t w)) (B B' : Matrix (Fin n) (Fin n) ℝ)
    (η : Config (Site t w) n) (q : Config X n) (x y : X) (I : Idx X n 2) :
    screenRotationWedge x.val y.val B B' (glue X q η) (fun i => ((I i).1.val, (I i).2)) =
      screenRotationWedge x y B B' q I := by
  simp only [screenRotationWedge, wedgeArr, Bg.wedgeCoeffs, rotArr, oneArr,
    Subtype.coe_inj]
  rw [glue_of_mem q η (I 0).1.property, glue_of_mem q η (I 1).1.property]

private theorem wedgeField_box (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site t w) n) (q : Config X n)
    (I : Idx X n 2) :
    boxArr X (wedgeField X f B B') η q I =
      ↑(∑ x : X, ∑ y : X, f x y * screenRotationWedge x y B B' q I) := by
  unfold boxArr wedgeField
  congr 1
  rw [Finset.sum_subtype X (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_subtype X (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro y _
  rw [wedge_glue]

theorem commField_box (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (A : Fin n × Fin n) (η : Config (Site t w) n) (q : Config X n) (I : Idx X n 2) :
    boxArr X (fun q I => ∑ P ∈ planes n ×ˢ planes n, commCoeff A P *
      wedgeField X f (planeGen P.1.1 P.1.2) (planeGen P.2.1 P.2.2) q I) η q I =
      ↑(screenCommForm (fun x y : X => f x y) (planeGen A.1 A.2) q I) := by
  classical
  have hsum : boxArr X (fun q I => ∑ P ∈ planes n ×ˢ planes n, commCoeff A P *
      wedgeField X f (planeGen P.1.1 P.1.2) (planeGen P.2.1 P.2.2) q I) η q I =
      ∑ P ∈ planes n ×ˢ planes n, commCoeff A P *
        boxArr X (wedgeField X f (planeGen P.1.1 P.1.2) (planeGen P.2.1 P.2.2)) η q I := rfl
  rw [hsum]
  simp_rw [wedgeField_box]
  simp only [commCoeff, screenCommForm, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_product]
  simp only [Finset.mul_sum, Finset.sum_div]
  simp_rw [Finset.sum_comm (s := planes n) (t := (Finset.univ : Finset X))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

end

end SigmaModel.ScreenCommTwo
