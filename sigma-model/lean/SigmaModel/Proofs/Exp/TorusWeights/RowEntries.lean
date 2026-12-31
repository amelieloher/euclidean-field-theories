module

public import SigmaModel.Proofs.Exp.TorusWeights.CutFold
public import SigmaModel.Proofs.Exp.TorusWeights.Places
public import SigmaModel.Proofs.Exp.FarPrediction.StepAlgebra

/-! Comparison of the affine row entries on the common lift (paper L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open ObsTorus ExpTranslation

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (U : Periods G')
    {O : StepOps Lattice Lattice} {g : StepGrid} {s c₀ : ℝ}

/-- The cut gradient row, periodized on fine sites, agrees on the common lift. -/
theorem row_project (hg : g.IsLawful) (hs₀ : 0 ≤ s) {ε : EdgeCoef}
    (hr : O.root = edgeKer ε) (ha : O.avg = g.avg) (habs : ObsFold.AbsBound O.root)
    {p : ℝ} (hl : T.Long p) (r : RowOf Lattice) (x : Lattice)
    (hs : placeDist (edgePlace r.2) (2 • x) + (s + g.side + 1) < p) :
    rowKer T.step c₀ ((O.cut g s).fold T U).root (r.1, T.projEdge r.2) (T.proj x) =
      rowKer unitStep c₀ (O.cut g s).root r x := by
  let P := coarseSites T
  let A := rowKer unitStep c₀ (O.cut g s).root
  have hroot : ObsFold.AbsBound (O.cut g s).root := by
    simpa only [fold_plane] using
      FarPrediction.cut_root_abs Periods.plane Periods.plane g hr habs s
  have hgrad := grad_invariant P T.proj.ker.subtype (fun _ _ => rfl)
  have hInv : P.edges.Invariant P.edges (O.cut g s).root := by
    intro γ e f
    change (O.cut g s).root (γ.val + e.1, e.2) (γ.val + f.1, f.2) = _
    simpa only [add_comm γ.val] using cutRoot_shift hr γ.val e f
  have hf := fold_row P T rfl c₀ hroot hgrad
  change rowKer T.step c₀ (P.edges.fold P.edges (O.cut g s).root)
    (P.rows.proj r) (P.proj x) = A r x
  rw [← hf]
  apply fold_range_eq P.rows P A (row_invariant P hInv hgrad) (fun r => edgePlace r.2)
    (fun x => 2 • x) Subtype.val (fun γ x => ?_) (fun γ hγ => ?_)
    (fun r x hn => ?_) r x hs
  · change 2 • (γ.val + x) = _
    abel
  · exact hl γ.val (fun he => hγ (Subtype.ext he)) γ.property
  · have hstep : Periods.plane.step = unitStep := by
      funext i
      simp [Periods.step, Periods.plane]
    have h := Tools.row_range (T := Periods.plane) (T' := Periods.plane) c₀ hs₀
      (plane_coarse g) hg ha (Sum.inl r) x (by simpa [fold_plane, A, hstep] using hn)
    change Periods.plane.placeDist (2 • x) (edgePlace r.2) ≤ _ at h
    rw [Tools.placeDist_symm, plane_place_eq] at h
    exact h

/-- The block-average row agrees on the common lift. -/
theorem avg_project (hg : g.IsLawful) (hc : T.IsCoarse g U) (ha : O.avg = g.avg)
    {p : ℝ} (hl : U.Long p) (r x : Lattice)
    (hs : placeDist (g.blockPlace r) (2 • x) + g.side < g.side * p) :
    ((O.cut g s).fold T U).avg (U.proj r) (T.proj x) = O.avg r x := by
  let P := coarseSites U
  let Q := fineSites T U hg hc
  change P.fold Q O.avg (P.proj r) (Q.proj x) = _
  apply fold_range_eq P Q O.avg (fun γ r x => ?_) g.blockPlace (fun x => 2 • x)
    (fun γ => g.mat *ᵥ γ.val) (fun γ x => ?_) (fun γ hγ => ?_) (fun r x hn => ?_) r x hs
  · change O.avg (γ.val + r) (g.mat *ᵥ γ.val + x) = _
    simp [ha, StepGrid.avg, Matrix.mulVec_add]
  · change 2 • (g.mat *ᵥ γ.val + x) = _
    abel
  · rw [norm_mat hg]
    exact mul_le_mul_of_nonneg_left (hl γ.val (fun he => hγ (Subtype.ext he)) γ.property)
      (Nat.cast_nonneg _)
  · rw [ha] at hn
    have he : g.index x = r := by
      by_contra h
      exact hn (ObsFold.avg_eq_zero_of_index_ne hg h)
    have h := Tools.place_near_parent hg Periods.plane Periods.plane (plane_coarse g) x
    change Periods.plane.placeDist (2 • x) (g.blockPlace (g.index x)) ≤ _ at h
    rw [he, Tools.placeDist_symm, plane_place_eq] at h
    exact h

end SigmaModel.TorusWeightsProof
