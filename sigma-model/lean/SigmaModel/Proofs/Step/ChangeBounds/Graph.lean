module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Loc.Score.PolySites
public import SigmaModel.Proofs.Exp.PolynomialTerms.Paths
public import SigmaModel.Proofs.Step.FormalContraction.Square
public import SigmaModel.Proofs.Tools.Place.Place

/-! # Restoration graphs and the support of the unit-bond test (L2068–L2080, L2121). -/

public section

namespace SigmaModel.ChangeBoundsProof
open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem positive_path (o : Site 0 0) (i : Fin 2) :
    pathBonds o (step 0 0 i) = {(o, i)} := by
  have h : Finset.Ico (min (0 : ℤ) 1) (max 0 1) = {0} := by decide
  have hz : Finset.Ico (min (0 : ℤ) 0) (max 0 0) = ∅ := by decide
  fin_cases i
  · change ((Finset.Ico (min (0 : ℤ) 1) (max 0 1) ×ˢ {0, 0}).image _) ∪
      (({0, 1} ×ˢ Finset.Ico (min (0 : ℤ) 0) (max 0 0)).image _) = _
    rw [h, hz]
    simp
    rfl
  · change ((Finset.Ico (min (0 : ℤ) 0) (max 0 0) ×ˢ {0, 1}).image _) ∪
      (({0, 0} ×ˢ Finset.Ico (min (0 : ℤ) 1) (max 0 1)).image _) = _
    rw [h, hz]
    simp
    rfl

private theorem negative_path (o : Site 0 0) (i : Fin 2) :
    pathBonds o (-step 0 0 i) = {(o - step 0 0 i, i)} := by
  have h : Finset.Ico (min (0 : ℤ) (-1)) (max 0 (-1)) = {-1} := by decide
  have hz : Finset.Ico (min (0 : ℤ) 0) (max 0 0) = ∅ := by decide
  fin_cases i
  · change ((Finset.Ico (min (0 : ℤ) (-1)) (max 0 (-1)) ×ˢ {0, 0}).image _) ∪
      (({0, -1} ×ˢ Finset.Ico (min (0 : ℤ) 0) (max 0 0)).image _) = _
    rw [h, hz]
    simp [sub_eq_add_neg, step]
    rfl
  · change ((Finset.Ico (min (0 : ℤ) 0) (max 0 0) ×ˢ {0, -1}).image _) ∪
      (({0, 0} ×ˢ Finset.Ico (min (0 : ℤ) (-1)) (max 0 (-1))).image _) = _
    rw [h, hz]
    simp [sub_eq_add_neg, step]
    rfl

theorem star_eq (Y : Lattice) :
    R.star Y = Finset.univ.biUnion (fun i : Fin 2 => {(Y, i), (Y - unitStep i, i)}) := by
  classical
  unfold Restoration.star Restoration.graph polyGraphOn
  simp only [Finset.univ_eq_empty, Finset.biUnion_empty]
  have hempty : R.sym.biUnion (fun _ => (∅ : Finset (Bond 0))) = ∅ := by ext; simp
  rw [hempty, Finset.empty_union, Finset.biUnion_image]
  congr 1
  funext i
  rw [positive_path, negative_path]
  simp only [Finset.image_union, Finset.image_singleton, toLattice_toPlane]
  rw [sub_eq_add_neg, toLattice_add]
  have h : toLattice (-step 0 0 i) = -unitStep i := by
    fin_cases i <;> ext j <;> fin_cases j <;> rfl
  rw [h, ← sub_eq_add_neg]
  ext e
  simp [toLattice_toPlane]

theorem star_mem (Y : Lattice) (e : EdgeOf Lattice) :
    e ∈ R.star Y ↔ e.1 = Y ∨ Periods.plane.tip e = Y := by
  rw [star_eq]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl rfl
    · right
      simp [Periods.tip, Periods.step, Periods.plane]
  · rintro (h | h)
    · exact ⟨e.2, Or.inl (Prod.ext h rfl)⟩
    · refine ⟨e.2, Or.inr (Prod.ext ?_ rfl)⟩
      change e.1 + unitStep e.2 = Y at h
      rw [← h, add_sub_cancel_right]

theorem star_subset_graph (Y : Lattice) {k : ℕ}
    (d : Fin k → Site 0 0 × Site 0 0) : R.star Y ⊆ R.graph Y d := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  apply Finset.mem_image_of_mem
  change f ∈ polyGraphOn R.sym (Fin.elim0 : Fin 0 → _) (toPlane Y) at hf
  unfold polyGraphOn at hf ⊢
  simp only [Finset.univ_eq_empty, Finset.biUnion_empty] at hf
  have he : R.sym.biUnion (fun _ => (∅ : Finset (Bond 0))) = ∅ := by ext; simp
  rw [he, Finset.empty_union] at hf
  exact Finset.mem_union_right _ hf

theorem graph_anchor (Y : Lattice) {k : ℕ}
    (d : Fin k → Site 0 0 × Site 0 0) : Y ∈ Periods.plane.sites (R.graph Y d) := by
  simpa [Restoration.graph, toLattice_toPlane] using
    LocScore.polyGraphSites_map (toPlane Y) _ (LocScore.polyAnchor_mem R.sym d (toPlane Y))

theorem graph_connected (Y : Lattice) {k : ℕ}
    (d : Fin k → Site 0 0 × Site 0 0) :
    Periods.plane.Connected (Periods.plane.sites (R.graph Y d)) := by
  classical
  let P := Periods.plane.sites (R.graph Y d)
  let rel : Lattice → Lattice → Prop := fun x y =>
    x ∈ P ∧ y ∈ P ∧ Periods.plane.Adj x y
  let : Std.Symm rel := ⟨fun _ _ h => ⟨h.2.1, h.1, by
    obtain ⟨i, hi⟩ := h.2.2
    exact ⟨i, hi.symm⟩⟩⟩
  have hb (e : Bond 0) (he : e ∈ polyGraphOn R.sym d (toPlane Y)) :
      rel (toLattice e.1) (toLattice e.tip) := by
    refine ⟨LocScore.polyGraphSites_map _ _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem Prod.fst he)),
      LocScore.polyGraphSites_map _ _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem Bond.tip he)), e.2, Or.inl ?_⟩
    rw [Bond.tip, toLattice_add, toLattice_step]
    rfl
  have hmem (x : Lattice) (hx : x ∈ P) :
      ∃ a ∈ bondSites (polyGraphOn R.sym d (toPlane Y)), toLattice a = x := by
    let : DecidableEq (EdgeOf Lattice) := inferInstance
    let : DecidableEq Lattice := Classical.decEq Lattice
    change x ∈ Periods.plane.sites (R.graph Y d) at hx
    unfold Periods.sites at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      exact ⟨f.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hf), rfl⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      refine ⟨f.tip, Finset.mem_union_right _ (Finset.mem_image_of_mem Bond.tip hf), ?_⟩
      rw [Bond.tip, toLattice_add, toLattice_step]
      rfl
  have hr (x : Lattice) (hx : x ∈ P) : Relation.ReflTransGen rel Y x := by
    obtain ⟨a, ha, rfl⟩ := hmem x hx
    simpa only [toLattice_toPlane] using
      ExpPolynomialTerms.graph_reach (R := rel) toLattice (toPlane Y) R.sym d hb a ha
  intro x hx y hy
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _
    ((symm (hr x hx)).trans (hr y hy))

theorem squareGraph_reads (Y : Lattice) (f h : EdgeOf Lattice)
    {γ : Bool × Bool × Bool} (hγ : γ ∈ R.sym) :
    let P := Periods.plane.sites (R.squareGraph Y f h)
    (Y + symMap γ (f.1 - Y)) ∈ P ∧
    (Y + symMap γ (Periods.plane.tip f - Y)) ∈ P ∧
    (Y + symMap γ (h.1 - Y)) ∈ P ∧
    (Y + symMap γ (Periods.plane.tip h - Y)) ∈ P := by
  let d : Fin 2 → Site 0 0 × Site 0 0 :=
    ![(toPlane (f.1 - Y), toPlane (f.1 + unitStep f.2 - Y)),
      (toPlane (h.1 - Y), toPlane (h.1 + unitStep h.2 - Y))]
  have hread (i : Fin 2) :=
    LocScore.polyOffsets_mem R.sym d (toPlane Y) hγ i
  have ha := LocScore.polyGraphSites_map _ _ (hread 0).1
  have hb := LocScore.polyGraphSites_map _ _ (hread 0).2
  have hc := LocScore.polyGraphSites_map _ _ (hread 1).1
  have hd := LocScore.polyGraphSites_map _ _ (hread 1).2
  simpa [Restoration.squareGraph, Restoration.graph, d, symMap, Periods.tip, Periods.step,
    Periods.plane, toLattice_add, toLattice_toPlane] using And.intro ha (And.intro hb
      (And.intro hc hd))

end SigmaModel.ChangeBoundsProof
