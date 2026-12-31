module

public import SigmaModel.Proofs.Exp.TorusWeights.Region

/-! Reindexing auxiliary choices in TorusSelectionIntegral (paper L1485, L2112). -/

public section

open scoped Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)

include h

/-- The membership predicate of the draw indices is preserved on the region. -/
theorem RegionLift.drawn_mem_iff {o : Lattice} (ho : o ∈ P) :
    X.T'.proj o ∈ X.drawn P' m' ↔ o ∈ Y.drawn P m := by
  rw [← h.drawn_image]
  constructor
  · intro hs
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hs
    have ha' := ha
    simp only [StepOn.drawn, Finset.mem_filter] at ha'
    rwa [h.patch.coarse_inj ha'.1 ho he] at ha
  · exact Finset.mem_image_of_mem _

/-- The two offset sets are equal as finite indexed sets. -/
@[expose] noncomputable def RegionLift.offsetEquiv : Y.g.block ≃ X.g.block :=
  finsetImageEquiv _ _ id (by rw [h.geometry.grid_eq]; ext x; simp)
    (fun _ _ _ _ he => he)

/-- A full set of auxiliary choices transports by the draw-index and offset bijections. -/
@[expose] noncomputable def RegionLift.choiceEquiv :
    (Y.drawn P m → Option Y.g.block) ≃ (X.drawn P' m' → Option X.g.block) :=
  Equiv.arrowCongr h.drawnEquiv (Equiv.optionCongr h.offsetEquiv)

/-- Matching auxiliary choices read the same offsets in corresponding blocks. -/
theorem RegionLift.choice_eq (σ : Y.drawn P m → Option Y.g.block) {o : Lattice}
    (ho : o ∈ P) :
    X.choice P' m' (h.choiceEquiv σ) (X.T'.proj o) = Y.choice P m σ o := by
  unfold StepOn.choice
  by_cases hm : o ∈ Y.drawn P m
  · have hm' := (h.drawn_mem_iff ho).mpr hm
    rw [dite_eq_left hm, dite_eq_left hm']
    have he : h.drawnEquiv ⟨o, hm⟩ = ⟨X.T'.proj o, hm'⟩ := rfl
    rw [← he]
    unfold RegionLift.choiceEquiv
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply]
    cases σ ⟨o, hm⟩ <;> rfl
  · rw [dite_eq_right hm, dite_eq_right (mt (h.drawn_mem_iff ho).mp hm)]

end SigmaModel.TorusWeightsProof
