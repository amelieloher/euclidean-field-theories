module

public import SigmaModel.Statements.Lift.One
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-! Completion geometry for LiftOneEquivariance and LiftOneHorizontal, L4018–L4020. -/

@[expose] public section

open scoped Matrix
namespace SigmaModel.LiftOneProof

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

abbrev AuxFine := (liftAux L D.strength).Grp 0
abbrev AuxCoarse := (liftAux L D.strength).Grp 1

def anchor (x : X.Grp i) : Lattice := D.grid.index ((X.per i).lift x)

def patch (x : X.Grp i) : Finset (X.Grp (i + 1)) :=
  X.liftBlocks D.grid i x (Real.log D.strength ^ 14)

def pull (x : X.Grp i) (j : AuxCoarse D) : X.Grp (i + 1) :=
  (X.per (i + 1)).proj (anchor D X i x + ((liftAux L D.strength).per 1).lift j)

def pullFine (x : X.Grp i) (y : AuxFine D) : X.Grp i :=
  (X.per i).proj (D.grid.mat *ᵥ anchor D X i x + D.inputLift y)

def auxAnchor (x : X.Grp i) : AuxFine D :=
  ((liftAux L D.strength).per 0).proj
    ((X.per i).lift x - D.grid.mat *ᵥ anchor D X i x)

def completeV (x : X.Grp i) (V : Config (X.Grp (i + 1)) n) : Config (AuxCoarse D) n :=
  open Classical in
  fun j => if pull D X i x j ∈ patch D X i x then V (pull D X i x j)
    else V ((X.per (i + 1)).proj (anchor D X i x))

def completeQ (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) : Config (AuxFine D) n :=
  open Classical in
  fun y => if (X.per i).blockOf D.grid (X.per (i + 1)) (pullFine D X i x y) ∈
    patch D X i x then q (pullFine D X i x y) else completeV D X i x V (D.chart.parent y)

theorem aux_coarse {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L) :
    ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1) := by
  rw [hg]
  let t := towerSide L (liftAuxSide D.strength) 1
  have ht : ∀ j < 1, t j = L * t (j + 1) := fun _ hj => towerSide_eq_mul L _ hj
  exact rectChain_isCompatible φ L t t 1 ht ht 0 (by omega)

private theorem index_inputLift (hg : D.grid.IsLawful) (y : AuxFine D) :
    D.grid.index (D.inputLift y) =
      ((liftAux L D.strength).per 1).lift (D.chart.parent y) := by
  let T := (liftAux L D.strength).per 0
  let U := (liftAux L D.strength).per 1
  let v := T.lift y
  let o := D.grid.index v
  change D.grid.index (D.grid.mat *ᵥ U.lift (U.proj o) + (v - D.grid.mat *ᵥ o)) =
    U.lift (U.proj o)
  have hzero : D.grid.index (v - D.grid.mat *ᵥ o) = 0 := by
    have h := hg.index_add (v - D.grid.mat *ᵥ o) o
    rw [sub_add_cancel] at h
    exact add_right_cancel (h.symm.trans (zero_add o).symm)
  rw [add_comm, hg.index_add, hzero, zero_add]

theorem parent_pull (hg : D.grid.IsLawful) (hT : LiftPatchPeriod D X i)
    (x : X.Grp i) (y : AuxFine D) :
    (X.per i).blockOf D.grid (X.per (i + 1)) (pullFine D X i x y) =
      pull D X i x (D.chart.parent y) := by
  unfold pullFine pull
  rw [Tools.blockOf_proj hg hT.1, add_comm (D.grid.mat *ᵥ anchor D X i x),
    hg.index_add, index_inputLift D hg]
  congr 1
  abel

private theorem inputLift_proj (hc :
    ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1))
    (y : AuxFine D) : ((liftAux L D.strength).per 0).proj (D.inputLift y) = y := by
  let T := (liftAux L D.strength).per 0
  let U := (liftAux L D.strength).per 1
  let v := T.lift y
  let o := D.grid.index v
  change T.proj (D.grid.mat *ᵥ U.lift (U.proj o) + (v - D.grid.mat *ᵥ o)) = y
  have hz : U.proj (U.lift (U.proj o) - o) = 0 := by rw [map_sub, U.proj_lift, sub_self]
  have hp := (hc _).mpr ⟨_, hz, rfl⟩
  rw [show D.grid.mat *ᵥ U.lift (U.proj o) + (v - D.grid.mat *ᵥ o) =
    v + D.grid.mat *ᵥ (U.lift (U.proj o) - o) by rw [Matrix.mulVec_sub]; abel,
    map_add, hp, add_zero, T.proj_lift]

theorem pull_auxAnchor {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (x : X.Grp i) : pullFine D X i x (auxAnchor D X i x) = x := by
  let T := (liftAux L D.strength).per 0
  let U := (liftAux L D.strength).per 1
  let v := (X.per i).lift x
  let o := D.grid.index v
  let k := v - D.grid.mat *ᵥ o
  let y := T.proj k
  have hl := ordinaryGrid_isLawful φ (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [← hg] at hl
  have hk : D.grid.index k = 0 := by
    have h := hl.index_add k o
    change D.grid.index (v - D.grid.mat *ᵥ o + D.grid.mat *ᵥ o) = _ at h
    rw [sub_add_cancel] at h
    exact add_right_cancel (h.symm.trans (zero_add o).symm)
  have hpar : D.chart.parent y = U.proj 0 := by
    change T.blockOf D.grid U (T.proj k) = _
    rw [Tools.blockOf_proj hl (aux_coarse D hg), hk]
  have hidx := index_inputLift D hl y
  rw [hpar] at hidx
  have hz : T.proj (D.inputLift y - k) = 0 := by
    rw [map_sub, inputLift_proj D (aux_coarse D hg)]
    exact sub_self _
  obtain ⟨j, hj, he⟩ := (aux_coarse D hg _).mp hz
  have hdiff : D.inputLift y = k + D.grid.mat *ᵥ j := by rw [← he]; abel
  -- Both representatives have the same index up to the chosen lift of zero.
  have hj' : j = U.lift (U.proj 0) := by
    rw [hdiff, hl.index_add, hk, zero_add] at hidx
    exact hidx
  have hzero : U.lift (U.proj 0) = 0 := by
    simp [U, liftAux, rectChain, Periods.square]
  rw [hzero] at hj'
  have heq : D.inputLift y = k := by simp [hdiff, hj']
  change (X.per i).proj (D.grid.mat *ᵥ o + D.inputLift y) = x
  rw [heq]
  change (X.per i).proj (D.grid.mat *ᵥ o + (v - D.grid.mat *ᵥ o)) = x
  rw [add_comm, sub_add_cancel, (X.per i).proj_lift]

theorem anchor_mem {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (hs : (L : ℝ) ≤ Real.log D.strength ^ 14) (x : X.Grp i) :
    (X.per i).blockOf D.grid (X.per (i + 1)) x ∈ patch D X i x := by
  classical
  have hl := ordinaryGrid_isLawful φ (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [← hg] at hl
  let v := (X.per i).lift x
  have hdist := (IndexSpread.proof D.grid hl v v).2.1
  have hside : (D.grid.side : ℝ) = L := by rw [hg]; rfl
  rw [hside] at hdist
  unfold patch TorusChain.liftBlocks
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold TorusChain.liftParentDist
  apply le_trans (ciInf_le (show BddBelow (Set.range
    (fun z : {z : Lattice // (X.per (i + 1)).proj z =
      (X.per i).blockOf D.grid (X.per (i + 1)) x} => D.grid.centreDist v z)) from
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Real.sqrt_nonneg _⟩)
    ⟨D.grid.index v, rfl⟩)
  exact hdist.trans hs

theorem completeQ_anchor {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (hs : (L : ℝ) ≤ Real.log D.strength ^ 14) (x : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    completeQ D X i x q V (auxAnchor D X i x) = q x := by
  classical
  unfold completeQ
  rw [pull_auxAnchor D X i hg]
  exact ite_eq_left (anchor_mem D X i hg hs x)

def prediction : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp (i + 1)) n) ℝ :=
  liftPlaneKernel (foldKernel (X.per i).lift (X.per (i + 1)).proj
    (liftTruncatedPred D.grid D.covariance (Real.log D.strength)))

open Classical in
theorem kernel_entry (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n) :
    (D.kernel X i q V - prediction D X i) x α =
      X.liftCutoff D.grid D.strength D.nextStrength i x.1 q V *
        ∑ j, if pull D X i x.1 j = α.1 then
          D.uncutCorrection (completeQ D X i x.1 q V) (completeV D X i x.1 V)
            (auxAnchor D X i x.1, x.2) (j, α.2) else 0 := by
  classical
  unfold LiftStepData.kernel prediction
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, add_sub_cancel_left]
  split_ifs with h
  · rw [h, zero_mul]
  · rfl

end
end SigmaModel.LiftOneProof
