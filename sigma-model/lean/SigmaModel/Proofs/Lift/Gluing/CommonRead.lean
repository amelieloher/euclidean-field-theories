module

public import SigmaModel.Proofs.Lift.Gluing.PeriodGeometry
public import SigmaModel.Proofs.Drift.MapFolding.Winding

/-! Reading the common completion on a short representative (L4018 and L4058). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open Tools ObsTorus

variable {n L : ℕ} [NeZero L]

theorem aux_long (D : LiftStepData n L) (hs : 1 ≤ Real.log D.strength) :
    ((liftAux L D.strength).per 0).Long (Real.log D.strength ^ 30) := by
  let m := towerSide L (liftAuxSide D.strength) 1 0
  have h := DriftMapFold.square_long m
  have hm : Real.log D.strength ^ 30 ≤ (m : ℝ) := by
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have hsize : Real.log D.strength ^ 40 ≤ liftAuxSide D.strength := by
      unfold liftAuxSide
      rw [Nat.cast_max]
      exact (Nat.le_ceil _).trans (le_max_right _ _)
    simp only [m, towerSide, Nat.cast_mul, Nat.sub_zero, pow_one]
    calc
      _ ≤ Real.log D.strength ^ 40 := pow_le_pow_right₀ hs (by decide)
      _ ≤ (liftAuxSide D.strength : ℝ) := hsize
      _ ≤ (L : ℝ) * liftAuxSide D.strength := by nlinarith
  intro z hz hp
  exact hm.trans (h z hz hp)

theorem index_norm_le (g : StepGrid) (hg : g.IsLawful) (v : Lattice) :
    (g.side : ℝ) * euclNorm (g.index v) ≤ 4 * (g.side + euclNorm v) := by
  have h := (IndexSpread.proof g hg v 0).1
  rw [hg.origin, sub_zero, sub_zero] at h
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  calc
    _ ≤ (g.side : ℝ) * (stepNorm (g.index v) : ℝ) :=
      mul_le_mul_of_nonneg_left (ObsLoads.euclNorm_le_stepNorm _) hs.le
    _ ≤ (g.side : ℝ) * (4 * (1 + euclNorm v / g.side)) :=
      mul_le_mul_of_nonneg_left h hs.le
    _ = _ := by field_simp

/-- Coarse representatives in the common patch evaluate to the original output spin. -/
theorem output_read (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (Y : X.Grp (i + 1)) (V : Config (X.Grp (i + 1)) n) (w : Lattice)
    (hw : 2 * euclNorm w < liftAuxSide D.strength)
    (hmem : (L : ℝ) * euclNorm w ≤ Real.log D.strength ^ 20) :
    let U := X.per (i + 1)
    let A := (liftAux L D.strength).per 1
    liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V (A.proj w) =
      V (U.proj (U.lift Y + w)) := by
  classical
  intro U A
  have hrep : A.lift (A.proj w) = w := by
    apply square_lift_proj
    simpa [A, towerSide] using hw
  have hd : U.dist (U.proj (U.lift Y + w)) Y ≤ euclNorm w := by
    rw [dist_symm]
    apply ObsTorus.dist_le U
    simp [U.proj_lift]
  have hm : U.proj (U.lift Y + w) ∈ liftGluingBlocks D X i Y := by
    simp only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans hmem
  unfold liftCompleteOutput
  change (if U.proj (U.lift Y + A.lift (A.proj w)) ∈ liftGluingBlocks D X i Y
    then V (U.proj (U.lift Y + A.lift (A.proj w))) else V Y) = _
  rw [hrep, ite_eq_left hm]

/-- Fine representatives in full blocks of the common patch evaluate to the original input spin. -/
theorem input_read (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : D.grid.IsLawful)
    (hc : (X.per i).IsCoarse D.grid (X.per (i + 1)))
    (v : Lattice)
    (hv : 2 * euclNorm v < (L : ℝ) * liftAuxSide D.strength)
    (hp : 2 * euclNorm (D.grid.index v) < liftAuxSide D.strength)
    (hmem : (L : ℝ) * euclNorm (D.grid.index v) ≤ Real.log D.strength ^ 20) :
    let T := X.per i
    let U := X.per (i + 1)
    let A := (liftAux L D.strength).per 0
    liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V (A.proj v) =
      q (T.proj (D.grid.mat *ᵥ U.lift Y + v)) := by
  classical
  intro T U A
  have hrep := inputLift_proj D v hv hp
  change D.inputLift (A.proj v) = v at hrep
  have hpar : T.blockOf D.grid U (T.proj (D.grid.mat *ᵥ U.lift Y + v)) =
      U.proj (U.lift Y + D.grid.index v) := by
    rw [blockOf_proj hg hc, add_comm (D.grid.mat *ᵥ U.lift Y), hg.index_add,
      add_comm (D.grid.index v) (U.lift Y)]
  have hd : U.dist (U.proj (U.lift Y + D.grid.index v)) Y ≤ euclNorm (D.grid.index v) := by
    rw [dist_symm]
    apply ObsTorus.dist_le U
    simp [U.proj_lift]
  have hm : T.blockOf D.grid U (T.proj (D.grid.mat *ᵥ U.lift Y + v)) ∈
      liftGluingBlocks D X i Y := by
    rw [hpar]
    simp only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans hmem
  unfold liftCompleteInput
  dsimp only
  rw [hrep, ite_eq_left hm]

end SigmaModel.LiftGluingProof
