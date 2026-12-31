module

public import SigmaModel.Proofs.Pin.GoodPatch.Geometry

/-! Short representatives in the two periods for PinGoodPatchResidual, L4551–L4552. -/

public section

open scoped Matrix
namespace SigmaModel.PinGoodPatch

open LiftGluingProof Tools ObsTorus

/-- The quotient distance of a displacement shorter than half the period is its length. -/
theorem dist_eq_of_short {G : Type} [AddCommGroup G] (T : Periods G)
    {r : ℝ} (hT : T.Long r) {x y : G} (v : Lattice)
    (hv : T.proj v = y - x) (hshort : 2 * euclNorm v < r) :
    T.dist x y = euclNorm v := by
  obtain ⟨w, hw, hd⟩ := ObsTorus.exists_shortest T x y
  have hle : euclNorm w ≤ euclNorm v := hd.trans_le (ObsTorus.dist_le T hv)
  have he := short_proj_eq T hT (hw.trans hv.symm) (by linarith)
  rw [he] at hd
  exact hd.symm

/-- A fine representative close to the centre of a coarse block realizes the parent distance. -/
theorem parentDist_eq_of_short (X : TorusChain) (i : ℕ) (g : StepGrid)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    {r : ℝ} (hlong : (X.per i).Long r) (v w : Lattice)
    (hshort : 2 * (g.centreDist v 0 + g.side) < r) :
    X.liftParentDist g i ((X.per i).proj (g.mat *ᵥ w + v)) ((X.per (i + 1)).proj w) =
      g.centreDist v 0 := by
  obtain ⟨u, hu, hd⟩ := parentDist_witness X g i hc
    ((X.per i).proj (g.mat *ᵥ w + v)) ((X.per (i + 1)).proj w) w rfl
  have hle : X.liftParentDist g i ((X.per i).proj (g.mat *ᵥ w + v))
      ((X.per (i + 1)).proj w) ≤ g.centreDist v 0 := by
    have h := parentDist_le_of_proj X g i hc (v + g.mat *ᵥ w) w
    have he := LiftFlat.centreDist_shift g v 0 w
    rw [zero_add] at he
    rw [he, add_comm v (g.mat *ᵥ w)] at h
    exact h
  have hproj : (X.per i).proj u = (X.per i).proj v := by
    simpa only [map_add, add_right_inj] using hu
  have he := short_proj_eq _ hlong hproj (by
    linarith [centre_norm_le g hg u, centre_norm_le g hg v])
  rw [he] at hd
  exact hd.symm

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (H : PatchContext D X i)

theorem fine_dist (Y : X.Grp (i + 1)) (v w : Lattice)
    (hv : euclNorm v ≤ H.s ^ 19) (hw : euclNorm w ≤ H.s ^ 19) :
    H.T.dist (H.sourceSite Y v) (H.sourceSite Y w) = H.A.dist (H.A.proj v) (H.A.proj w) := by
  have hnorm : euclNorm (w-v) ≤ 2 * H.s ^ 19 := by
    have h := euclNorm_add_le w (-v)
    rw [← sub_eq_add_neg, euclNorm_neg] at h
    linarith
  have hshort : 2 * euclNorm (w-v) < H.s ^ 30 := by
    have hpos : 0 < H.s ^ 19 := pow_pos (by linarith [H.log]) _
    calc
      _ ≤ 4 * H.s ^ 19 := by linarith
      _ < H.s * H.s ^ 19 :=
        mul_lt_mul_of_pos_right (by linarith [H.log]) hpos
      _ = H.s ^ 20 := by ring
      _ ≤ _ := H.pow_mono 20 30 (by decide)
  rw [dist_eq_of_short H.T H.long (w-v) (by simp [PatchContext.sourceSite]) hshort,
    dist_eq_of_short H.A (aux_long D (by linarith [H.log])) (w-v) (by simp) hshort]

theorem centre_short {v w : Lattice}
    (hv : euclNorm v ≤ H.s ^ 19) (hw : (L : ℝ) * euclNorm w ≤ H.s ^ 20) :
    2 * (D.grid.centreDist (v - D.grid.mat *ᵥ w) 0 + D.grid.side) < H.s ^ 30 := by
  have h := LiftFlat.centreDist_add_le D.grid 0 (v - D.grid.mat *ᵥ w) 0
  rw [zero_add] at h
  have hd := euclNorm_add_le v (-(D.grid.mat *ᵥ w))
  rw [← sub_eq_add_neg, euclNorm_neg, norm_mat H.lawful, H.side] at hd
  have h0 := (IndexSpread.proof D.grid H.lawful 0 0).2.1
  rw [H.lawful.origin, H.side] at h0
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 20 (by decide))
  have hh : 2 * (D.grid.centreDist (v - D.grid.mat *ᵥ w) 0 + D.grid.side) ≤
      8 * H.s ^ 20 := by rw [H.side]; linarith [H.pow_mono 19 20 (by decide)]
  have hpos : 0 < H.s ^ 20 := pow_pos (by linarith [H.log]) _
  exact hh.trans_lt ((mul_lt_mul_of_pos_right (by linarith [H.log] : (8 : ℝ) < H.s) hpos).trans_le
    (by rw [← pow_succ']; exact H.pow_mono 21 30 (by decide)))

theorem parent_dist (Y : X.Grp (i + 1)) (v w : Lattice)
    (hv : euclNorm v ≤ H.s ^ 19) (hw : (L : ℝ) * euclNorm w ≤ H.s ^ 20) :
    X.liftParentDist D.grid i (H.sourceSite Y v) (H.U.proj (H.U.lift Y + w)) =
      (liftAux L D.strength).liftParentDist D.grid 0 (H.A.proj v) (H.B.proj w) := by
  have hvs : D.grid.mat *ᵥ w + (v - D.grid.mat *ᵥ w) = v := by abel
  have hreal := parentDist_eq_of_short X i D.grid H.lawful H.coarse H.long
    (v - D.grid.mat *ᵥ w) (H.U.lift Y + w) (centre_short H hv hw)
  rw [Matrix.mulVec_add, add_assoc, hvs] at hreal
  have haux := parentDist_eq_of_short (liftAux L D.strength) 0 D.grid H.lawful H.auxCoarse
    (aux_long D (by linarith [H.log])) (v - D.grid.mat *ᵥ w) w (centre_short H hv hw)
  rw [hvs] at haux
  exact hreal.trans haux.symm

end SigmaModel.PinGoodPatch

