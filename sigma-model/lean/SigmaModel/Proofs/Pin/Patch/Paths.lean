module

public import SigmaModel.Proofs.Lift.Edge.Geometry

/-! PinPatchTensor, L4521: coordinate paths in a receiving patch of arbitrary radius.
Adapted from the in-repository Lift/Edge/Geometry.lean receiving-patch walk. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix
open Tools LiftOneProof LiftEdge

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : LiftEdge.Patch D X i)

include H

/-- A coordinate segment from the parent block to another block cannot increase the
centre distance beyond that of the other block. -/
theorem centre_mono (x : Lattice) {v w : Lattice}
    (hw : ∀ j, min 0 (v j) ≤ w j ∧ w j ≤ max 0 (v j)) :
    D.grid.centreDist x (D.grid.index x + w) ≤
      D.grid.centreDist x (D.grid.index x + v) := by
  let k := x - D.grid.mat *ᵥ D.grid.index x
  have hk := ObsEnergy.offset_mem H.lawful x
  change k ∈ D.grid.block at hk
  rw [H.grid] at hk
  have hb := (ObsGrid.ordinary_mem_block H.phi (NeZero.pos L) k).mp hk
  have hx : k + D.grid.mat *ᵥ D.grid.index x = x := sub_add_cancel _ _
  have he (z : Lattice) : D.grid.centreDist x (D.grid.index x + z) =
      D.grid.centreDist k z := by
    rw [add_comm (D.grid.index x) z, ← LiftFlat.centreDist_shift D.grid k z (D.grid.index x), hx]
  rw [he, he]
  have hc (z : Lattice) (j : Fin 2) :
      D.grid.centre z j = (L : ℝ) * z j + ((L : ℝ) - 1) / 2 := by
    rw [H.grid]
    fin_cases j <;> simp [StepGrid.centre, StepGrid.twiceCentre, StepGrid.mat,
      ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hL : 0 < (L : ℝ) := by linarith [H.side]
  have ha (j : Fin 2) :
      |(k j : ℝ) - D.grid.centre w j| ≤ |(k j : ℝ) - D.grid.centre v j| := by
    rw [hc, hc]
    have hk0 : 0 ≤ (k j : ℝ) := by exact_mod_cast (hb j).1
    have hk1 : (k j : ℝ) ≤ (L : ℝ) - 1 := by
      exact_mod_cast (show k j ≤ (L : ℤ) - 1 by have := (hb j).2; omega)
    by_cases hv : 0 ≤ v j
    · have hw0 : 0 ≤ w j := by have := (hw j).1; omega
      have hw1 : w j ≤ v j := by have := (hw j).2; omega
      by_cases hv0 : v j = 0
      · have : w j = 0 := by omega
        simp [hv0, this]
      have hv1 : (1 : ℝ) ≤ v j := by exact_mod_cast (show (1 : ℤ) ≤ v j by omega)
      have hw0' : 0 ≤ (w j : ℝ) := by exact_mod_cast hw0
      have hw1' : (w j : ℝ) ≤ v j := by exact_mod_cast hw1
      have hprod := mul_le_mul_of_nonneg_left hv1 hL.le
      have hprod₀ := mul_nonneg hL.le hw0'
      have hprod₁ := mul_le_mul_of_nonneg_left hw1' hL.le
      rw [abs_le, abs_of_nonpos (show (k j : ℝ) -
        ((L : ℝ) * v j + ((L : ℝ) - 1) / 2) ≤ 0 by nlinarith)]
      constructor <;> nlinarith
    · have hw0 : w j ≤ 0 := by have := (hw j).2; omega
      have hw1 : v j ≤ w j := by have := (hw j).1; omega
      have hv1 : (v j : ℝ) ≤ -1 := by exact_mod_cast (show v j ≤ -1 by omega)
      have hw0' : (w j : ℝ) ≤ 0 := by exact_mod_cast hw0
      have hw1' : (v j : ℝ) ≤ w j := by exact_mod_cast hw1
      have hprod := mul_le_mul_of_nonneg_left hv1 hL.le
      have hprod₀ := mul_nonpos_of_nonneg_of_nonpos hL.le hw0'
      have hprod₁ := mul_le_mul_of_nonneg_left hw1' hL.le
      rw [abs_le, abs_of_nonneg (show 0 ≤ (k j : ℝ) -
        ((L : ℝ) * v j + ((L : ℝ) - 1) / 2) by nlinarith)]
      constructor <;> nlinarith
  unfold StepGrid.centreDist
  apply Real.sqrt_le_sqrt
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (ha 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (ha 1) 2
  rw [sq_abs, sq_abs] at h0 h1
  exact add_le_add h0 h1

/-- A point in the receiving patch has a short representative relative to the parent.
The entire coordinate segment of this representative belongs to the patch. -/
theorem block_walk (R : ℝ) (x : X.Grp i) (Z : X.Grp (i + 1))
    (hZ : Z ∈ X.liftBlocks D.grid i x R) :
    ∃ v : Lattice, H.U.proj (anchor D X i x + v) = Z ∧
      (L : ℝ) * euclNorm v ≤ L * (2 + H.U.dist (H.T.blockOf D.grid H.U x) Z) ∧
      ∀ w : Lattice, (∀ j, min 0 (v j) ≤ w j ∧ w j ≤ max 0 (v j)) →
        H.U.proj (anchor D X i x + w) ∈ X.liftBlocks D.grid i x R := by
  classical
  obtain ⟨z, hz, he⟩ := H.centre_witness x Z
  let o := anchor D X i x
  let v := z - o
  have hv : o + v = z := by dsimp [v]; abel
  refine ⟨v, by rw [hv, hz], ?_, ?_⟩
  · have h := LiftGluingProof.coarseNorm_le_centres D.grid H.lawful (H.T.lift x) z o
    rw [H.side_eq] at h
    have hown := (IndexSpread.proof D.grid H.lawful (H.T.lift x) (H.T.lift x)).2.1
    rw [H.side_eq] at hown
    change (L : ℝ) * euclNorm v ≤ D.grid.centreDist (H.T.lift x) z +
      D.grid.centreDist (H.T.lift x) o at h
    rw [he] at h
    have hh := H.parentDist_upper x Z
    change D.grid.centreDist (H.T.lift x) o ≤ L at hown
    linarith
  · intro w hw
    have hm := centre_mono H (H.T.lift x) hw
    change D.grid.centreDist (H.T.lift x) (o + w) ≤
      D.grid.centreDist (H.T.lift x) (o + v) at hm
    rw [hv, he] at hm
    have hs : X.liftParentDist D.grid i x Z ≤ R := by
      simpa [TorusChain.liftBlocks] using hZ
    simpa [TorusChain.liftBlocks] using
      (parentDist_le X D.grid i x _ (o + w) rfl).trans (hm.trans hs)

end SigmaModel.PinPatch
