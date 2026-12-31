module

public import SigmaModel.Proofs.Pin.SourceDivergence.RotationFrame
public import SigmaModel.Proofs.Cost.FixedRotation.RotationAlgebra
public import SigmaModel.Proofs.Lift.Growth.WordBounds
public import SigmaModel.Proofs.Lift.FlatCost.MeanBranch

/-! PinSourceDivergence, L4443–L4457. Uniform coefficient and count bounds
for the projected and bracket sources. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg CostFixedRotation
open scoped RealInnerProductSpace Matrix

noncomputable section

variable {X : Type} [Fintype X] {n : ℕ}

omit [Fintype X] in
theorem vertical_basis_bound (V : Config X n) (a b : LiftLabel X n) :
    |pinVertical V (pinBasis a) b| ≤ 1 := by
  classical
  have h := (vertical_properties V (pinBasis a) b.1).2
  have hcoef : |pinVertical V (pinBasis a) b| ≤
      ‖liftAtSite (pinVertical V (pinBasis a)) b.1‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (liftAtSite (pinVertical V (pinBasis a)) b.1) b.2
  have hbas : ‖liftAtSite (pinBasis a) b.1‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold liftAtSite
    rw [PiLp.norm_sq_eq_of_L2]
    by_cases h : b.1 = a.1
    · rw [show b.1 = a.1 from h]
      rw [Finset.sum_eq_single a.2]
      · simp [pinBasis]
      · intro c _ hc
        have he : (a.1,c) ≠ a := fun h => hc (congrArg Prod.snd h)
        simp [pinBasis, he]
      · simp
    · have hz (c : RotPlane n) : (b.1,c) ≠ a := by
        intro he
        exact h (Prod.ext_iff.mp he).1
      simp [pinBasis, hz]
  exact hcoef.trans (h.trans hbas)

omit [Fintype X] in
theorem comm_basis_bound [DecidableEq X] (a b x : LiftLabel X n) :
    |pinComm (pinBasis a) (pinBasis b) x| ≤ 2 := by
  let A := liftGenerator (pinBasis a) x.1
  let B := liftGenerator (pinBasis b) x.1
  have hA : ‖A‖ ≤ 1 := by
    dsimp [A]
    rw [basis_generator]
    split
    · exact (LiftGrowth.plane_unit _).2
    · simp
  have hB : ‖B‖ ≤ 1 := by
    dsimp [B]
    rw [basis_generator]
    split
    · exact (LiftGrowth.plane_unit _).2
    · simp
  have hnorm : ‖A * B - B * A‖ ≤ 2 := by
    calc
      _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 2 := by nlinarith [mul_le_mul hA hB (norm_nonneg B) zero_le_one,
        mul_le_mul hB hA (norm_nonneg A) zero_le_one]
  let v := EuclideanSpace.single x.2.1.1 (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  change |((A * B - B * A) v) x.2.1.2| ≤ 2
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (((A * B - B * A).le_opNorm v).trans (by rwa [hv, mul_one]))

theorem label_counts (n L : ℕ) [NeZero L] {b : ℝ} (hs : 1 ≤ Real.log b) :
    let X := liftAux L b
    (Fintype.card (LiftLabel (X.Grp 0) n) : ℝ) ≤
      (4*(L:ℝ)^2 * Fintype.card (RotPlane n)) * Real.log b ^ 80 ∧
    (Fintype.card (LiftLabel (X.Grp 1) n) : ℝ) ≤
      (4*(Fintype.card (RotPlane n) : ℝ)) * Real.log b ^ 80 := by
  intro X'
  have h := LiftFlat.auxiliary_card (L := L) hs
  constructor
  · change (Fintype.card ((liftAux L b).Grp 0 × RotPlane n) : ℝ) ≤ _
    rw [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ (4*(L:ℝ)^2 * Real.log b ^ 80) * Fintype.card (RotPlane n) :=
        mul_le_mul_of_nonneg_right h.1 (by positivity)
      _ = _ := by ring
  · change (Fintype.card ((liftAux L b).Grp 1 × RotPlane n) : ℝ) ≤ _
    rw [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ (4 * Real.log b ^ 80) * Fintype.card (RotPlane n) :=
        mul_le_mul_of_nonneg_right h.2 (by positivity)
      _ = _ := by ring

end

end SigmaModel.PinSourceDivergenceProof

