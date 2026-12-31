module

public import SigmaModel.Proofs.Count.RawKept.TranslationFrame
public import SigmaModel.Proofs.Count.RawKept.Geometry

/-! Translation to a finite reference list of selections at L7073. -/

public section

namespace SigmaModel.CountRawKept

open Finset
open scoped Classical

variable {n : ℕ} {X Y : StepOn ℂ n Lattice Lattice}

/-- Shifting preserves whether a label marks an output bond. -/
theorem shiftLabel_outs_empty (g : StepGrid) (a : Lattice) (l : StepLabel Lattice Lattice) :
    (shiftLabel g a l).outs = ∅ ↔ l.outs = ∅ := by
  cases l <;> simp [shiftLabel, StepLabel.map, StepLabel.outs]

/-- In the translated reference list, every selection with support in the prescribed region
is represented by a selection in the original finite list. -/
theorem PlaneTranslation.labels (h : PlaneTranslation X) (B : Finset Lattice)
    (ls : Finset (StepLabel Lattice Lattice))
    (hls : ∀ C, X.ValidSel C → X.selections.support C ⊆ B → C ⊆ ls)
    (a : Lattice) (C : Finset (StepLabel Lattice Lattice)) (hC : X.ValidSel C)
    (hCB : X.selections.support C ⊆ B.image (· + a)) :
    C ⊆ ls.image (shiftLabel X.g a) := by
  let C₀ := C.image (shiftLabel X.g (-a))
  have hv := (h.valid C (-a)).2 hC
  have he : C₀.image (shiftLabel X.g a) = C := by
    rw [show C₀ = C.image (shiftLabel X.g (-a)) from rfl, Finset.image_image]
    have hfun : (shiftLabel X.g a ∘ shiftLabel X.g (-a)) = id := by
      funext l
      simpa using shiftLabel_inv X.g (-a) l
    rw [hfun, Finset.image_id]
  have hsub : X.selections.support C₀ ⊆ B := by
    intro x hx
    have hx' : x + a ∈ X.selections.support C := by
      rw [← he, h.support hv a]
      exact mem_image_of_mem _ hx
    obtain ⟨y, hy, heq⟩ := mem_image.mp (hCB hx')
    rwa [add_right_cancel heq] at hy
  rw [← he]
  exact image_subset_image (hls C₀ hv hsub)

/-- The selection-weight comparison at all translated reference patterns, with unchanged jet
budget at the translated anchor. -/
theorem plane_selection_near (hX : PlaneTranslation X) (hY : PlaneTranslation Y)
    (hg : X.g = Y.g)
    (C : Finset (StepLabel Lattice Lattice)) (a : Lattice)
    (hC : X.ValidSel C) (hC' : Y.ValidSel C)
    (τ : ℝ)
    (hj : (∀ l ∈ C, l.outs = ∅) → ∀ o ∈ X.selections.support C,
      X.T'.JetLe 7 X.u' o (X.selections.graph X.T' C)
        (fun q => X.selections.weight C q - Y.selections.weight C q) τ)
    (hv : ∀ q, ‖X.selections.weight C q - Y.selections.weight C q‖ ≤ τ) :
    let C' := C.image (shiftLabel X.g a)
    ((∀ l ∈ C', l.outs = ∅) → ∀ o ∈ X.selections.support C',
      X.T'.JetLe 7 X.u' o (X.selections.graph X.T' C')
        (fun q => X.selections.weight C' q - Y.selections.weight C' q) τ) ∧
      ∀ q, ‖X.selections.weight C' q - Y.selections.weight C' q‖ ≤ τ := by
  intro C'
  have he : (fun q => X.selections.weight C' q - Y.selections.weight C' q) =
      fun q => X.selections.weight C (fun x => q (x + a)) -
        Y.selections.weight C (fun x => q (x + a)) := by
    funext q
    change X.selections.weight (C.image (shiftLabel X.g a)) q -
      Y.selections.weight (C.image (shiftLabel X.g a)) q = _
    rw [hX.weight C a hC, hg, hY.weight C a hC']
  refine ⟨?_, ?_⟩
  · intro hout o ho
    have hmark : ∀ l ∈ C, l.outs = ∅ := by
      intro l hl
      exact (shiftLabel_outs_empty X.g a l).1 (hout _ (mem_image_of_mem _ hl))
    rw [hX.support hC a] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := mem_image.mp ho
    rw [hX.graph hC a, he]
    convert jetLe_translate a (hj hmark o₀ ho₀) using 1
    congr 1
    exact Subsingleton.elim _ _
  · intro q
    rw [show X.selections.weight C' q - Y.selections.weight C' q =
      (fun q => X.selections.weight C' q - Y.selections.weight C' q) q from rfl, he]
    exact hv _

end SigmaModel.CountRawKept
