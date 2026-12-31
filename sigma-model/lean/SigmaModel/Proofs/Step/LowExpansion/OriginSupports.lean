module

public import SigmaModel.Proofs.Step.LowExpansion.FiniteRows
public import SigmaModel.Proofs.Step.FormalContraction.Adapted
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport
public import SigmaModel.Proofs.Loc.Near.PolygonGeometry

/-! Finite sets of weighted origins and bounded displacement templates (L1924, L2057). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

/-- All sites in a fixed block form a finite set even on the plane. -/
theorem site_weight_finite (I : SigmaModel.FormalInput Lattice Lattice)
    (hg : I.grid.IsLawful) (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane) :
    FiniteKernelRows I.siteWeight := by
  classical
  intro Y
  let S := sitesOf I.grid I.fine I.coarse {Y}
  refine S.finite_toSet.subset fun x hx => ?_
  have h : I.parent x = Y := by
    by_contra hn
    exact hx (by simp [SigmaModel.FormalInput.siteWeight, hn])
  have hcc : I.fine.IsCoarse I.grid I.coarse := by
    rw [hf,hc]
    exact FormalContraction.plane_coarse _
  exact (Tools.mem_sites_iff hg hcc {Y} x).mpr (Finset.mem_singleton.mpr h)

private theorem fine_incident (T : Periods Lattice) (S : Finset Lattice) :
    {e : EdgeOf Lattice | e.1 ∈ S ∨ T.tip e ∈ S}.Finite := by
  classical
  let E := S.biUnion fun x => (Finset.univ : Finset (Fin 2)).biUnion fun i =>
    {(x,i), (x - T.step i,i)}
  apply E.finite_toSet.subset
  intro e he
  rcases he with h | h
  · exact Finset.mem_biUnion.mpr ⟨e.1,h,Finset.mem_biUnion.mpr
      ⟨e.2,Finset.mem_univ _,Finset.mem_insert_self _ _⟩⟩
  · refine Finset.mem_biUnion.mpr ⟨T.tip e,h,Finset.mem_biUnion.mpr
      ⟨e.2,Finset.mem_univ _,?_⟩⟩
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext
      (by simp [Periods.tip]) rfl)))

theorem row_weight_finite (I : SigmaModel.FormalInput Lattice Lattice)
    (hg : I.grid.IsLawful) (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane) :
    FiniteKernelRows I.rowWeight := by
  classical
  intro Y
  let S := sitesOf I.grid I.fine I.coarse {Y}
  have hcc : I.fine.IsCoarse I.grid I.coarse := by
    rw [hf,hc]
    exact FormalContraction.plane_coarse _
  let E := (fine_incident I.fine S).toFinset
  let R := (Finset.univ : Finset (Fin 2)) ×ˢ E
  apply ((R.image (Sum.inl : RowOf Lattice → RowOf Lattice ⊕ Lattice)) ∪
    {Sum.inr Y}).finite_toSet.subset
  intro h hh
  cases h with
  | inl r =>
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨r,Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    apply (Set.Finite.mem_toFinset (fine_incident I.fine S)).mpr
    change r.2.1 ∈ S ∨ I.fine.tip r.2 ∈ S
    by_contra! hn
    have h₁ : I.fine.blockOf I.grid I.coarse r.2.1 ≠ Y := fun h => hn.1
      ((Tools.mem_sites_iff hg hcc {Y} r.2.1).mpr (by simpa using h))
    have h₂ : I.fine.blockOf I.grid I.coarse (I.fine.tip r.2) ≠ Y := fun h => hn.2
      ((Tools.mem_sites_iff hg hcc {Y} (I.fine.tip r.2)).mpr (by simpa using h))
    exact hh (by simp [SigmaModel.FormalInput.rowWeight, endWeight,h₁,h₂])
  | inr Z =>
    have h : Z = Y := by
      by_contra hn
      exact hh (by simp [SigmaModel.FormalInput.rowWeight, hn])
    exact Finset.mem_union_right _ (by simp [h])

theorem bond_weight_finite (I : SigmaModel.FormalInput Lattice Lattice) :
    FiniteKernelRows I.bondWeight := by
  classical
  intro Y
  let E := (fine_incident I.coarse {Y}).toFinset
  apply ((Finset.univ : Finset (Fin 2)) ×ˢ E).finite_toSet.subset
  intro r hr
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
  apply (Set.Finite.mem_toFinset (fine_incident I.coarse {Y})).mpr
  change r.2.1 ∈ ({Y} : Finset Lattice) ∨ I.coarse.tip r.2 ∈ ({Y} : Finset Lattice)
  by_contra! hn
  have h₁ : r.2.1 ≠ Y := by simpa using hn.1
  have h₂ : I.coarse.tip r.2 ≠ Y := by simpa using hn.2
  exact hr (by simp [SigmaModel.FormalInput.bondWeight, coarseEndWeight,h₁,h₂])

theorem normal_weight_finite (I : SigmaModel.FormalInput Lattice Lattice) :
    FiniteKernelRows I.normalWeight := by
  classical
  intro Y
  let S : Finset Lattice :=
    {Y,Y-I.coarse.step 0,Y-I.coarse.step 1,Y-I.coarse.step 0-I.coarse.step 1}
  apply (((bond_weight_finite I Y).toFinset.image
    (Sum.inl : RowOf Lattice → RowOf Lattice ⊕ Lattice)) ∪
    (S.image Sum.inr)).finite_toSet.subset
  intro h hh
  cases h with
  | inl r =>
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨r,(Set.Finite.mem_toFinset (bond_weight_finite I Y)).mpr hh,rfl⟩)
  | inr Z =>
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨Z,?_ ,rfl⟩
    have h : Z = Y ∨ Z + I.coarse.step 0 = Y ∨ Z + I.coarse.step 1 = Y ∨
        Z + I.coarse.step 0 + I.coarse.step 1 = Y := by
      by_contra! hn
      exact hh (by simp [SigmaModel.FormalInput.normalWeight,cornerWeight,
        hn.1,hn.2.1,hn.2.2.1,hn.2.2.2])
    rcases h with h | h | h | h
    · simp [S,h]
    · simp [S,eq_sub_of_add_eq h]
    · simp [S,eq_sub_of_add_eq h]
    · have he : Z = Y-I.coarse.step 0-I.coarse.step 1 := by
        rw [← h]; abel
      simp [S,he]

/-- The cut in total external displacement leaves a finite set of templates. -/
theorem displacement_finite (k : ℕ) (t : ℝ) :
    {r : Fin k → Site 0 0 × Site 0 0 | LocNear.polyLength r ≤ t}.Finite := by
  classical
  let B : Finset (Site 0 0) := (planeBall 0 t).image toPlane
  let S : Set (Site 0 0 × Site 0 0) := (B : Set _) ×ˢ (B : Set _)
  refine (Set.Finite.pi' (fun _ : Fin k => B.finite_toSet.prod B.finite_toSet)).subset ?_
  intro r hr i
  change LocNear.polyLength r ≤ t at hr
  have hsum : Real.sqrt (sqNorm (r i).1) + Real.sqrt (sqNorm (r i).2) ≤
      LocNear.polyLength r := by
    unfold LocNear.polyLength
    exact Finset.single_le_sum (f := fun j => √(sqNorm (r j).1) + √(sqNorm (r j).2))
      (fun j _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ i)
  have h₁ : Real.sqrt (sqNorm (r i).1) ≤ t := by linarith [hsum,Real.sqrt_nonneg (sqNorm (r i).2)]
  have h₂ : Real.sqrt (sqNorm (r i).2) ≤ t := by linarith [hsum,Real.sqrt_nonneg (sqNorm (r i).1)]
  have hm (v : Site 0 0) (hv : √(sqNorm v) ≤ t) : v ∈ B := by
    apply Finset.mem_image.mpr
    refine ⟨toLattice v,(Tools.mem_plane_ball _ _ _).mpr ?_,?_⟩
    · simpa only [sub_zero, LiftFlat.euclNorm_displacement] using hv
    · rcases v with ⟨a,b⟩
      rfl
  exact ⟨hm _ h₁, hm _ h₂⟩

end SigmaModel.LowExpansionAux
