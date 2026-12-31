module

public import SigmaModel.Proofs.Exp.TorusWeights.CutFold
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-! Truncated root and isometry kernels on matching lifts (paper L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open ObsTorus ExpTranslation

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (U : Periods G')
    {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}

/-- Fine root entries survive folding unchanged at sufficiently small relative displacements. -/
theorem root_project {ε : EdgeCoef} (hr : O.root = edgeKer ε) {p : ℝ}
    (hl : T.Long p) (e f : EdgeOf Lattice)
    (hs : placeDist (edgePlace e) (edgePlace f) + s < p) :
    ((O.cut g s).fold T U).root (T.projEdge e) (T.projEdge f) = (O.cut g s).root e f := by
  let Q := (coarseSites T).edges
  change Q.fold Q (O.cut g s).root (Q.proj e) (Q.proj f) = _
  apply fold_range_eq Q Q _ (fun γ e f => ?_) edgePlace edgePlace Subtype.val
      (fun γ f => ?_) (fun γ hγ => ?_) (fun e f hn => ?_) e f hs
  · change (O.cut g s).root (γ.val + e.1, e.2) (γ.val + f.1, f.2) = _
    simpa only [add_comm γ.val] using cutRoot_shift hr γ.val e f
  · change edgePlace (γ.val + f.1, f.2) = _
    rw [add_comm γ.val, edgePlace_shift]
  · exact hl γ.val (fun he => hγ (Subtype.ext he)) γ.property
  · by_contra hn'
    exact hn (by simp [StepOps.cut, hn'])

/-- Coarse root entries survive folding unchanged on a corresponding small lift. -/
theorem root'_project {ε : EdgeCoef} (hr : O.root' = edgeKer ε) (hg : g.IsLawful)
    {p : ℝ} (hl : U.Long p) (e f : EdgeOf Lattice)
    (hs : placeDist (g.coarsePlace e) (g.coarsePlace f) + s < g.side * p) :
    ((O.cut g s).fold T U).root' (U.projEdge e) (U.projEdge f) = (O.cut g s).root' e f := by
  let Q := (coarseSites U).edges
  change Q.fold Q (O.cut g s).root' (Q.proj e) (Q.proj f) = _
  apply fold_range_eq Q Q _ (fun γ e f => ?_) g.coarsePlace g.coarsePlace
      (fun γ => g.mat *ᵥ γ.val) (fun γ f => ?_) (fun γ hγ => ?_) (fun e f hn => ?_) e f hs
  · change (O.cut g s).root' (γ.val + e.1, e.2) (γ.val + f.1, f.2) = _
    simpa only [add_comm γ.val] using cutRoot'_shift hr γ.val e f
  · change g.coarsePlace (γ.val + f.1, f.2) = _
    rw [add_comm γ.val, coarsePlace_shift]
  · rw [norm_mat hg]
    exact mul_le_mul_of_nonneg_left (hl γ.val (fun he => hγ (Subtype.ext he)) γ.property)
      (Nat.cast_nonneg _)
  · by_contra hn'
    exact hn (by simp [StepOps.cut, hn'])

/-- The fine-row part of the cut isometry agrees with its fold on a small lift. -/
theorem isoM_fine_project (hg : g.IsLawful) (hc : T.IsCoarse g U) (hO : O.IsCovariant g)
    {p : ℝ} (hl : U.Long p) (r t : RowOf Lattice)
    (hs : placeDist (edgePlace r.2) (g.coarsePlace t.2) + s < g.side * p) :
    ((O.cut g s).fold T U).isoM (Sum.inl (r.1, T.projEdge r.2))
      (t.1, U.projEdge t.2) = (O.cut g s).isoM (Sum.inl r) t := by
  let P := (fineSites T U hg hc).rows
  let Q := (coarseSites U).rows
  change P.fold Q (fun r t => (O.cut g s).isoM (Sum.inl r) t) (P.proj r) (Q.proj t) = _
  apply fold_range_eq P Q _ (fun γ r t => ?_) (fun r => edgePlace r.2)
    (fun t => g.coarsePlace t.2) (fun γ => g.mat *ᵥ γ.val)
    (fun γ t => ?_) (fun γ hγ => ?_) (fun r t hn => ?_) r t hs
  · change (O.cut g s).isoM (Sum.inl (r.1, (g.mat *ᵥ γ.val + r.2.1, r.2.2)))
      (t.1, (γ.val + t.2.1, t.2.2)) = _
    rw [add_comm (g.mat *ᵥ γ.val), add_comm γ.val]
    exact cutIsoM_fine_shift hO γ.val r t
  · change g.coarsePlace (γ.val + t.2.1, t.2.2) = _
    rw [add_comm γ.val, coarsePlace_shift]
  · rw [norm_mat hg]
    exact mul_le_mul_of_nonneg_left (hl γ.val (fun he => hγ (Subtype.ext he)) γ.property)
      (Nat.cast_nonneg _)
  · by_contra hn'
    exact hn (by simp [StepOps.cut, hn'])

/-- The block-row part of the cut isometry agrees with its fold on a small lift. -/
theorem isoM_block_project (hg : g.IsLawful) {c : ℝ}
    (hO : O.IsExact unitStep unitStep c) {ε : EdgeCoef} (hr : O.root' = edgeKer ε)
    {p : ℝ} (hl : U.Long p) (r : Lattice) (t : RowOf Lattice)
    (hs : placeDist (g.blockPlace r) (g.coarsePlace t.2) + s < g.side * p) :
    ((O.cut g s).fold T U).isoM (Sum.inr (U.proj r))
      (t.1, U.projEdge t.2) = (O.cut g s).isoM (Sum.inr r) t := by
  let P := coarseSites U
  let Q := P.rows
  change P.fold Q (fun r t => (O.cut g s).isoM (Sum.inr r) t) (P.proj r) (Q.proj t) = _
  apply fold_range_eq P Q _ (fun γ r t => ?_) g.blockPlace
    (fun t => g.coarsePlace t.2) (fun γ => g.mat *ᵥ γ.val)
    (fun γ t => ?_) (fun γ hγ => ?_) (fun r t hn => ?_) r t hs
  · change (O.cut g s).isoM (Sum.inr (γ.val + r)) (t.1, (γ.val + t.2.1, t.2.2)) = _
    rw [add_comm γ.val r, add_comm γ.val t.2.1]
    exact cutIsoM_coarse_shift hO hr γ.val r t
  · change g.coarsePlace (γ.val + t.2.1, t.2.2) = _
    rw [add_comm γ.val, coarsePlace_shift]
  · rw [norm_mat hg]
    exact mul_le_mul_of_nonneg_left (hl γ.val (fun he => hγ (Subtype.ext he)) γ.property)
      (Nat.cast_nonneg _)
  · by_contra hn'
    exact hn (by simp [StepOps.cut, hn'])

/-- The edge-row part of the cut normal map agrees with its fold on a small lift. -/
theorem isoN_edge_project (hg : g.IsLawful) (hO : O.IsCovariant g)
    {p : ℝ} (hl : U.Long p) (r t : RowOf Lattice)
    (hs : placeDist (g.coarsePlace r.2) (g.coarsePlace t.2) + s < g.side * p) :
    ((O.cut g s).fold T U).isoN (Sum.inl (r.1, U.projEdge r.2))
      (t.1, U.projEdge t.2) = (O.cut g s).isoN (Sum.inl r) t := by
  let Q := (coarseSites U).rows
  change Q.fold Q (fun r t => (O.cut g s).isoN (Sum.inl r) t) (Q.proj r) (Q.proj t) = _
  apply fold_range_eq Q Q _ (fun γ r t => ?_) (fun r => g.coarsePlace r.2)
    (fun t => g.coarsePlace t.2) (fun γ => g.mat *ᵥ γ.val)
    (fun γ t => ?_) (fun γ hγ => ?_) (fun r t hn => ?_) r t hs
  · change (O.cut g s).isoN (Sum.inl (r.1, (γ.val + r.2.1, r.2.2)))
      (t.1, (γ.val + t.2.1, t.2.2)) = _
    rw [add_comm γ.val r.2.1, add_comm γ.val t.2.1]
    exact cutIsoN_edge_shift hO γ.val r t
  · change g.coarsePlace (γ.val + t.2.1, t.2.2) = _
    rw [add_comm γ.val, coarsePlace_shift]
  · rw [norm_mat hg]
    exact mul_le_mul_of_nonneg_left (hl γ.val (fun he => hγ (Subtype.ext he)) γ.property)
      (Nat.cast_nonneg _)
  · by_contra hn'
    exact hn (by simp [StepOps.cut, hn'])

/-- The plaquette-row part of the cut normal map agrees with its fold on a small lift. -/
theorem isoN_plaquette_project (hg : g.IsLawful) (hO : O.IsCovariant g)
    {p : ℝ} (hl : U.Long p) (r : Lattice) (t : RowOf Lattice)
    (hs : placeDist (g.plaquettePlace r) (g.coarsePlace t.2) + s < g.side * p) :
    ((O.cut g s).fold T U).isoN (Sum.inr (U.proj r))
      (t.1, U.projEdge t.2) = (O.cut g s).isoN (Sum.inr r) t := by
  let P := coarseSites U
  let Q := P.rows
  change P.fold Q (fun r t => (O.cut g s).isoN (Sum.inr r) t) (P.proj r) (Q.proj t) = _
  apply fold_range_eq P Q _ (fun γ r t => ?_) g.plaquettePlace
    (fun t => g.coarsePlace t.2) (fun γ => g.mat *ᵥ γ.val)
    (fun γ t => ?_) (fun γ hγ => ?_) (fun r t hn => ?_) r t hs
  · change (O.cut g s).isoN (Sum.inr (γ.val + r)) (t.1, (γ.val + t.2.1, t.2.2)) = _
    rw [add_comm γ.val r, add_comm γ.val t.2.1]
    exact cutIsoN_plaquette_shift hO γ.val r t
  · change g.coarsePlace (γ.val + t.2.1, t.2.2) = _
    rw [add_comm γ.val, coarsePlace_shift]
  · rw [norm_mat hg]
    exact mul_le_mul_of_nonneg_left (hl γ.val (fun he => hγ (Subtype.ext he)) γ.property)
      (Nat.cast_nonneg _)
  · by_contra hn'
    exact hn (by simp [StepOps.cut, hn'])

end SigmaModel.TorusWeightsProof
