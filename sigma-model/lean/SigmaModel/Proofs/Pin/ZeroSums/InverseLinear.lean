module

public import SigmaModel.Proofs.Lift.VectorPatch.Angle
public import SigmaModel.Defs.Lift.Gaussian

/-! Linearity of the common vector inverse in PinPatchZeroSums, L4528–L4531. -/

public section

namespace SigmaModel.PinZeroSums

open Bg Bg.Homotopy LiftVectorPatchTools Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

omit [DecidableEq I] in
private theorem sum_jets (F : K → (I → ℝ) → I → ℝ)
    (hF : ∀ k j, HasPolynomialJets (fun z => F k z j)) (j : I) :
    HasPolynomialJets (fun z => ∑ k, F k z j) := by
  rw [show (fun z => ∑ k, F k z j) = ∑ k, (fun z => F k z j) by
    funext z; simp only [Finset.sum_apply]]
  exact jets_sum univ fun k _ => hF k j

private theorem angle_sum (P : Matrix I I ℝ) (m : I → ℝ)
    (F : K → (I → ℝ) → I → ℝ)
    (hF : ∀ k j, HasPolynomialJets (fun z => F k z j)) (z : I → ℝ) (i j : I) :
    gaussianG1 P m (fun z j => ∑ k, F k z j) z i j =
      ∑ k, gaussianG1 P m (F k) z i j := by
  rw [gaussianG1_weighted _ _ _ (sum_jets F hF)]
  simp_rw [gaussianG1_weighted _ _ _ (hF _)]
  have h (a b : I) :
      weightedAngle P m Real.cos (fun x => ∑ k, F k x b) z a =
        ∑ k, weightedAngle P m Real.cos (fun x => F k x b) z a := by
    simpa only [one_mul] using weightedAngle_sum P m z Real.cos
      Real.continuous_cos (fun _ : K => 1) (fun k x => F k x b) (fun k => hF k b) a
  rw [h, h, sum_sub_distrib]

omit [Fintype K] in
private theorem step_jets (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (F : (I → ℝ) → I → ℝ) (hP : P.PosDef)
    (hW : HasPolynomialJets W) (hF : ∀ j, HasPolynomialJets (fun z => F z j)) (j : I) :
    HasPolynomialJets (fun z => liftInverseVectorStep P m W F z j) := by
  have hG := (GaussianHomotopyVector.proof P m F hP hF).2.1
  have hsum := jets_sum univ fun i _ => jets_mul (jets_coordDeriv hW i) (hG i j)
  have he : (fun z => liftInverseVectorStep P m W F z j) = (fun _ => (-1 : ℝ)) *
      ∑ i, (coordDeriv i W * fun z => gaussianG1 P m F z i j) := by
    funext z
    simp [liftInverseVectorStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

private theorem step_sum (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (F : K → (I → ℝ) → I → ℝ)
    (hF : ∀ k j, HasPolynomialJets (fun z => F k z j)) :
    liftInverseVectorStep P m W (fun z j => ∑ k, F k z j) =
      fun z j => ∑ k, liftInverseVectorStep P m W (F k) z j := by
  funext z j
  simp only [liftInverseVectorStep, angle_sum P m F hF, mul_sum]
  rw [sum_comm, sum_neg_distrib]

/-- The finite vector inverse commutes with finite sums of sources with polynomial jets. -/
theorem vector_inverse_sum (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (hP : P.PosDef) (hW : HasPolynomialJets W) (F : K → (I → ℝ) → I → ℝ)
    (hF : ∀ k j, HasPolynomialJets (fun z => F k z j)) (J : ℕ) (z : I → ℝ) (i j : I) :
    liftInverseVector P m W (fun z j => ∑ k, F k z j) J z i j =
      ∑ k, liftInverseVector P m W (F k) J z i j := by
  let T := liftInverseVectorStep P m W
  have hjets (h : ℕ) (k : K) : ∀ j, HasPolynomialJets (fun z => T^[h] (F k) z j) := by
    induction h with
    | zero => exact hF k
    | succ h ih =>
      rw [Function.iterate_succ_apply']
      exact step_jets P m W _ hP hW ih
  have hsum (h : ℕ) : T^[h] (fun z j => ∑ k, F k z j) =
      fun z j => ∑ k, T^[h] (F k) z j := by
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact step_sum P m W _ (hjets h)
  unfold liftInverseVector
  change (∑ h ∈ range (J + 1), gaussianG1 P m (T^[h] (fun z j => ∑ k, F k z j)) z i j)
    = ∑ k, ∑ h ∈ range (J + 1), gaussianG1 P m (T^[h] (F k)) z i j
  simp_rw [hsum, angle_sum P m _ (hjets _)]
  exact sum_comm

end SigmaModel.PinZeroSums
