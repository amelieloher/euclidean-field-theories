module

public import SigmaModel.Statements.Exp.ProductStages

/-!
# PatternRegroup, finite regrouping of the product expansion (L1483–L1486)

Every valid selection determines its marks and old cover. The output marks determine the
output test, and the sums are regrouped along these two finite maps.
-/

public section

namespace SigmaModel

namespace ExpProductIdentity

open Classical

variable {G G' : Type} [Fintype G]

private noncomputable def oldCover (C : Finset (StepLabel G G')) :
    Finset (Finset G × Finset (EdgeOf G)) :=
  Finset.univ.filter fun a => StepLabel.old a.1 a.2 ∈ C

private theorem oldCover_mem {C : Finset (StepLabel G G')}
    (a : Finset G × Finset (EdgeOf G)) :
    a ∈ oldCover C ↔ StepLabel.old a.1 a.2 ∈ C := by
  simp [oldCover]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G']
  (X : StepOn 𝕜 n G G')

omit [Fintype G'] in
private theorem oldCover_admissible {C : Finset (StepLabel G G')} (h : X.ValidSel C) :
    oldCover C ∈ X.patternCovers (StepOn.patternOf C) := by
  rw [StepOn.patternCovers, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    exact h.disjoint a.1 a.2 b.1 b.2 (oldCover_mem a |>.mp ha)
      (oldCover_mem b |>.mp hb) (by simpa using hab)
  · intro a ha
    exact (h.old a.1 a.2 ((oldCover_mem a).mp ha)).1
  · intro e
    exact Finset.mem_biUnion
  · intro e he
    obtain ⟨a, ha, hae⟩ := Finset.mem_biUnion.mp he
    have hm := (h.assigned e).mpr ⟨a.1, a.2, (oldCover_mem a).mp ha, hae⟩
    exact Finset.mem_biUnion.mpr ⟨.fineMark e true, hm, by simp [StepLabel.marks]⟩

omit [Fintype G] [Fintype G'] in
private theorem output_mem (C : Finset (StepLabel G G')) (f : EdgeOf G') :
    Sum.inr (Sum.inr f) ∈ StepOn.patternOf C ↔ f ∈ X.selections.outsOf C := by
  simp only [StepOn.patternOf, Selections.outsOf, StepOn.selections, Finset.mem_biUnion]
  constructor <;> rintro ⟨l, hl, hf⟩ <;> refine ⟨l, hl, ?_⟩ <;>
    cases l <;> simp_all [StepLabel.marks, StepLabel.outs]

omit [Fintype G] in
private theorem output_iff (V : Config G' n) (C : Finset (StepLabel G G')) :
    (∀ f, Sum.inr (Sum.inr f) ∈ StepOn.patternOf C ↔ X.u' < ‖X.T'.diff V f‖) ↔
      X.selections.outsOf C = Finset.univ.filter (fun f => X.u' < ‖X.T'.diff V f‖) := by
  constructor
  · intro h
    ext f
    rw [← output_mem X C f, Finset.mem_filter]
    simpa using h f
  · intro h f
    rw [output_mem X C f, h]
    simp

private noncomputable def eligible (V : Config G' n) : Finset (Finset (StepLabel G G')) :=
  Finset.univ.filter fun C =>
    X.selections.valid C ∧ X.selections.test X.T' X.u' V C ∧
      X.selections.outsOf C = Finset.univ.filter fun f => X.u' < ‖X.T'.diff V f‖

private theorem selection_fiber (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G)))
    (ht : ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) :
    X.patternSelections m Γ =
      ((eligible X V).filter fun C => StepOn.patternOf C = m).filter
        (fun C => oldCover C = Γ) := by
  ext C
  simp only [StepOn.patternSelections, eligible, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hp, ho⟩
    have hout := (output_iff X V C).mp (by simpa only [hp] using ht)
    have htest : X.selections.test X.T' X.u' V C := by
      constructor
      · intro f hf
        rw [hout] at hf
        exact (Finset.mem_filter.mp hf).2
      · intro f _ hf
        rw [hout]
        simp [hf]
    have heq : oldCover C = Γ := by
      ext a
      exact (oldCover_mem a).trans (ho a.1 a.2)
    exact ⟨⟨⟨hv, htest, hout⟩, hp⟩, heq⟩
  · rintro ⟨⟨⟨hv, _, _⟩, hp⟩, heq⟩
    refine ⟨hv, hp, fun P J => ?_⟩
    rw [← heq, oldCover_mem]

private theorem sum_for_pattern (V : Config G' n) (m : Finset (Mark G G'))
    (w : Finset (StepLabel G G') → 𝕜)
    (ht : ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) :
    ∑ Γ ∈ X.patternCovers m, ∑ C ∈ X.patternSelections m Γ, w C =
      ∑ C ∈ (eligible X V).filter (fun C => StepOn.patternOf C = m), w C := by
  let s := (eligible X V).filter (fun C => StepOn.patternOf C = m)
  have hmap : ∀ C ∈ s, oldCover C ∈ X.patternCovers m := by
    intro C hC
    obtain ⟨hE, hp⟩ := Finset.mem_filter.mp hC
    have hv : X.ValidSel C := (Finset.mem_filter.mp hE).2.1
    rw [← hp]
    exact oldCover_admissible X hv
  calc
    _ = ∑ Γ ∈ X.patternCovers m, ∑ C ∈ s.filter (fun C => oldCover C = Γ), w C := by
      apply Finset.sum_congr rfl
      intro Γ _
      rw [selection_fiber X V m Γ ht]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap w

end ExpProductIdentity

open ExpProductIdentity in
theorem PatternRegroup.proof : PatternRegroup.Stmt := by
  classical
  intro 𝕜 _ n G G' _ _ _ _ X V w
  let good := fun m : Finset (Mark G G') =>
    ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
  change (∑ m, if good m then
      ∑ Γ ∈ X.patternCovers m, ∑ C ∈ X.patternSelections m Γ, w C else 0) =
      ∑ C ∈ eligible X V, w C
  rw [← Finset.sum_filter]
  have hmap : ∀ C ∈ eligible X V, StepOn.patternOf C ∈ Finset.univ.filter good := by
    intro C hC
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (output_iff X V C).mpr (Finset.mem_filter.mp hC).2.2.2
  calc
    _ = ∑ m ∈ Finset.univ.filter good,
        ∑ C ∈ (eligible X V).filter (fun C => StepOn.patternOf C = m), w C := by
      apply Finset.sum_congr rfl
      intro m hm
      exact sum_for_pattern X V m w (Finset.mem_filter.mp hm).2
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap w

end SigmaModel
