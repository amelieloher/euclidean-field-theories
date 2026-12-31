module

public import SigmaModel.Proofs.Step.FoldGather.Geometry

/-! A small anchored fold fiber has one possible nonzero term (L1048, L1055, L2108–L2114).
This proves FoldSmallCovariant and supplies the finite regrouping for FoldGather. -/

public section

namespace SigmaModel.FoldGather

open scoped Classical

variable {G : Type} [AddCommGroup G] {T : Periods G}
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {r M : ℕ} {u s δ : ℝ}
variable {F : TermFamily 𝕜 n Lattice}

theorem bonds_of_sites {P : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    (h : Periods.plane.sites E ⊆ P) : E ⊆ Periods.plane.bondsIn P := by
  classical
  intro e he
  apply mem_bonds.mpr
  constructor
  · apply h
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨e, he, rfl⟩
  · apply h
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨e, he, rfl⟩

theorem lift_key_subset (hF : F.IsRegular Periods.plane r M u s δ)
    {w : ℝ} (hw : 2 < w) (hT : T.Long w) {B Q : Finset Lattice}
    (hB : IsSmallSet w B) {a : Lattice} (ha : a ∈ B)
    {E : Finset (EdgeOf Lattice)} (h : F a Q E ≠ 0)
    (him : Q.image T.proj ⊆ B.image T.proj) :
    Q ⊆ B ∧ E ⊆ Periods.plane.bondsIn B := by
  obtain ⟨haE, hEP, hc⟩ := hF.supp a Q E h
  have hQ := lift_subset hw hT hB ha (hEP haE) hc him
  exact ⟨hQ, bonds_of_sites (hEP.trans hQ)⟩

theorem image_edge_subset {B : Finset Lattice}
    (hi : Set.InjOn T.proj (B : Set Lattice))
    {E D : Finset (EdgeOf Lattice)} (hE : E ⊆ Periods.plane.bondsIn B)
    (hD : D ⊆ Periods.plane.bondsIn B)
    (h : E.image T.projEdge ⊆ D.image T.projEdge) : E ⊆ D := by
  intro e he
  obtain ⟨d, hd, hh⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ he))
  have heq := edge_inj hi (mem_bonds.mp (hD hd)).1 (mem_bonds.mp (hE he)).1 hh
  rwa [heq] at hd

theorem fold_eq_small (hF : F.IsRegular Periods.plane r M u s δ)
    {w : ℝ} (hw : 2 < w) (hT : T.Long w) {B : Finset Lattice}
    (hB : IsSmallSet w B) {Y : G} (ha : T.lift Y ∈ B)
    {P : Finset Lattice} (hP : P ⊆ B)
    {E : Finset (EdgeOf Lattice)} (hE : E ⊆ Periods.plane.bondsIn B) (V : Config G n) :
    T.foldTerms F Y (P.image T.proj) (E.image T.projEdge) V =
      F (T.lift Y) P E (fun x => V (T.proj x)) := by
  classical
  let p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
      p.1.image T.proj = P.image T.proj ∧ p.2.image T.projEdge = E.image T.projEdge} :=
    ⟨(P, E), rfl, rfl⟩
  unfold Periods.foldTerms
  rw [tsum_eq_single p]
  intro q hq
  by_contra hn
  have hne : F (T.lift Y) q.1.1 q.1.2 ≠ 0 := by
    intro hz
    exact hn (congrFun hz _)
  have him : q.1.1.image T.proj ⊆ B.image T.proj := by
    rw [q.property.1]
    exact Finset.image_subset_image hP
  obtain ⟨hQ, hD⟩ := lift_key_subset hF hw hT hB ha hne him
  have hi := small_inj (by linarith : 0 < w) hT hB
  have hp : q.1.1 = P := le_antisymm
    (image_subset_lift hi hQ hP q.property.1.le)
    (image_subset_lift hi hP hQ q.property.1.ge)
  have he : q.1.2 = E := le_antisymm
    (image_edge_subset hi hD hE q.property.2.le)
    (image_edge_subset hi hE hD q.property.2.ge)
  exact hq (Subtype.ext (Prod.ext hp he))

end SigmaModel.FoldGather
