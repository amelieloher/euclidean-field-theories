module

public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Step.SmoothSinglesAgreement.Geometry

/-! Guard transport for TorusSelectionIntegral (paper L1471, L1505, L2112). -/

public section

namespace SigmaModel.TorusWeightsProof

open Classical in
/-- The output marks in a projected selection are exactly the projected output marks. -/
theorem outMark_image {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (U : Periods G') (C : Finset (StepLabel Lattice Lattice))
    (e : EdgeOf G') :
    Sum.inr (Sum.inr e) ∈ StepOn.patternOf (C.image (projLabel T U)) ↔
      ∃ f : EdgeOf Lattice, Sum.inr (Sum.inr f) ∈ StepOn.patternOf C ∧ U.projEdge f = e := by
  classical
  simp only [StepOn.patternOf, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, he⟩
    cases l <;> simp [projLabel, StepLabel.map, StepLabel.marks] at he
    case outMark f =>
      exact ⟨f, ⟨.outMark f, hl, by simp [StepLabel.marks]⟩, he.symm⟩
  · rintro ⟨f, ⟨l, hl, hf⟩, rfl⟩
    cases l <;> simp [StepLabel.marks] at hf
    case outMark e =>
      subst e
      exact ⟨_, ⟨.outMark f, hl, rfl⟩, by simp [projLabel, StepLabel.map, StepLabel.marks]⟩

open Classical Bg.Polymer in
/-- Projection transports the unmarked short-chord test of a selection on a small patch. -/
theorem goodOutput_iff {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜 n Lattice Lattice)
    (C : Finset (StepLabel Lattice Lattice)) {w : ℝ} (hw : 2 < w)
    (hT : X.T'.Long w) (hY : Y.T' = Periods.plane) (hu : X.u' = Y.u')
    (hsmall : IsSmallSet w (supportUnion Y.supp C))
    (hSupp : ∀ l ∈ C, X.supp (projLabel X.T X.T' l) = (Y.supp l).image X.T'.proj)
    (hOut : ∀ f : EdgeOf Lattice, StepLabel.outMark f ∈ C →
      f.1 ∈ supportUnion Y.supp C)
    (V : Config G' n) :
    X.GoodOutput (C.image (projLabel X.T X.T')) V ↔
      Y.GoodOutput C (fun o => V (X.T'.proj o)) := by
  classical
  have hBond (l) (hl : l ∈ C) :
      (Y.T'.bondsIn (Y.supp l)).image X.T'.projEdge =
        X.T'.bondsIn (X.supp (projLabel X.T X.T' l)) := by
    rw [hSupp l hl, hY]
    exact X.T'.bondsIn_image_small hw hT
      (by
        obtain ⟨c, hc⟩ := hsmall
        refine ⟨c, fun x hx => hc x ?_⟩
        simp only [supportUnion, Finset.mem_biUnion]
        exact ⟨l, hl, hx⟩)
  have hm (l) (hl : l ∈ C) (f : EdgeOf Lattice) (hf : f ∈ Y.T'.bondsIn (Y.supp l)) :
      Sum.inr (Sum.inr (X.T'.projEdge f)) ∈
          StepOn.patternOf (C.image (projLabel X.T X.T')) ↔
        Sum.inr (Sum.inr f) ∈ StepOn.patternOf C := by
    rw [outMark_image]
    constructor
    · rintro ⟨e, he, hproj⟩
      have he' : StepLabel.outMark e ∈ C := by
        have hex := he
        simp only [StepOn.patternOf, Finset.mem_biUnion] at hex
        obtain ⟨k, hk, hm⟩ := hex
        cases k <;> simp [StepLabel.marks] at hm
        case outMark a =>
          subst a
          exact hk
      have hf' : f.1 ∈ Y.supp l := by
        simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true] at hf
        exact hf.1
      have hfu : f.1 ∈ supportUnion Y.supp C := by
        simp only [supportUnion, Finset.mem_biUnion]
        exact ⟨l, hl, hf'⟩
      have hEq := X.T'.projEdge_injOn_small (lt_trans (by norm_num) hw) hT hsmall
        (hOut e he') hfu hproj
      simpa [hEq] using he
    · intro hf
      exact ⟨f, hf, rfl⟩
  constructor
  · intro h l hl f hf hm'
    have hmem : X.T'.projEdge f ∈ X.T'.bondsIn (X.supp (projLabel X.T X.T' l)) := by
      rw [← hBond l hl]
      exact Finset.mem_image_of_mem _ hf
    have hh := h _ (Finset.mem_image_of_mem _ hl) _ hmem
      (fun ht => hm' ((hm l hl f hf).mp ht))
    rw [hY, Periods.diff_periodic, ← hu]
    exact hh
  · intro h l hl f hf hm'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
    rw [← hBond k hk] at hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    have hh := h k hk e he (fun ht => hm' ((hm k hk e he).mpr ht))
    rw [hY, Periods.diff_periodic, ← hu] at hh
    exact hh

/-- Mark projection, induced by fine and coarse bond projection. -/
@[expose] def projMark {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (U : Periods G') : Mark Lattice Lattice → Mark G G' :=
  Sum.map T.projEdge (Sum.map U.proj U.projEdge)

open Classical in
/-- The full pattern of a selection transports with its labels. -/
theorem pattern_image {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (U : Periods G') (C : Finset (StepLabel Lattice Lattice)) :
    StepOn.patternOf (C.image (projLabel T U)) = (StepOn.patternOf C).image (projMark T U) := by
  classical
  have h (l : StepLabel Lattice Lattice) :
      (projLabel T U l).marks = l.marks.image (projMark T U) := by
    cases l <;> simp [projLabel, StepLabel.map, StepLabel.marks, projMark]
  ext k
  simp only [StepOn.patternOf, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hk⟩
    rw [h] at hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨a, ⟨l, hl, ha⟩, rfl⟩
  · rintro ⟨a, ⟨l, hl, ha⟩, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, (h l).symm ▸ Finset.mem_image_of_mem _ ha⟩

end SigmaModel.TorusWeightsProof

