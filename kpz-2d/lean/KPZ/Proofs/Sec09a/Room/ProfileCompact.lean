module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec09a.Room.Fields
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Bounded profiles on compact squares

The countable profiles implement the maxima of
Steps 1 and 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The boundedness of the height profile follows from continuity on the
compact product of the two squares. -/
public theorem bounded_square_profile (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {a b : ℝ} (hab : a + 2 ≤ b) {c₁ c₂ : Plane} {r₁ r₂ : ℝ}
    {x y : ℕ → Plane} {α : ℕ → ℝ} (hx : ∀ i, x i ∈ closedSquare c₁ r₁)
    (hy : ∀ i, y i ∈ closedSquare c₂ r₂) (hα : BddAbove (range α)) :
    ∀ ω, BddAbove (range fun i => twoEndedHeight η d v ξ a b (x i) (y i) ω + α i) := by
  intro ω
  let H : Plane × Plane → ℝ := fun z => twoEndedHeight η d v ξ a b z.1 z.2 ω
  have hc : Continuous H :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.2.2 ω
  have hK : IsCompact (closedSquare c₁ r₁ ×ˢ closedSquare c₂ r₂) :=
    (isCompact_closedSquare_room c₁ r₁).prod (isCompact_closedSquare_room c₂ r₂)
  have hImg : IsCompact (H '' (closedSquare c₁ r₁ ×ˢ closedSquare c₂ r₂)) := hK.image hc
  obtain ⟨A, hA⟩ := hImg.bddAbove
  obtain ⟨B, hB⟩ := hα
  refine ⟨A + B, forall_mem_range.mpr fun i => ?_⟩
  have hmem : (x i, y i) ∈ closedSquare c₁ r₁ ×ˢ closedSquare c₂ r₂ := ⟨hx i, hy i⟩
  have h₁ : H (x i, y i) ≤ A := hA (mem_image_of_mem H hmem)
  have h₂ : α i ≤ B := hB (mem_range_self i)
  exact add_le_add h₁ h₂

end KPZ.Room
