module

public import SigmaModel.Defs.Gap.Annulus
public import SigmaModel.Proofs.Gap.GoodRing.SideRatio

/-!
# The bad-side test is local (used by GapPairsFail, P2:L5982–5986)

`VertexLaw.badSide Y U` reads only the coordinates in `Y ∪ U`, so it can be tested on the
restriction of an array to any set which contains them.
-/

public section

namespace SigmaModel.GapPairsFail

open Gap

/-- The array which equals `f` on `S`. -/
def ext {I X : Type*} [DecidableEq I] (S : Finset I) (x₀ : X) (f : S → X) : I → X :=
  fun y => if h : y ∈ S then f ⟨y, h⟩ else x₀

theorem measurable_ext {I X : Type*} [DecidableEq I] [MeasurableSpace X] (S : Finset I) (x₀ : X) :
    Measurable (ext S x₀) := by
  refine measurable_pi_iff.2 fun y => ?_
  by_cases hy : y ∈ S
  · simp only [ext, dite_eq_left hy]
    exact measurable_pi_apply _
  · simp only [ext, dite_eq_right hy]
    exact measurable_const

/-- The bad-side test reads only the piece and the outer set. -/
theorem badSide_congr {X : Type*} [MeasurableSpace X] (v : VertexLaw X) {Y U : v.Sites}
    {q q' : v.Array} (h : ∀ x ∈ Y ∪ U, q x = q' x) : v.badSide Y U q ↔ v.badSide Y U q' := by
  have h' : ∀ z : v.Array, probPatch Y q z = probPatch Y q' z := by
    intro z
    funext y
    by_cases hy : y ∈ Y
    · simp [probPatch, hy, h y (Finset.mem_union_left _ hy)]
    · simp [probPatch, hy]
  unfold VertexLaw.badSide
  simp only [GapBadSide.sideRatio_congr v h, h']

theorem badSide_ext {X : Type*} [MeasurableSpace X] (v : VertexLaw X) {Y U S : v.Sites}
    (hS : Y ∪ U ⊆ S) (x₀ : X) (q : v.Array) :
    v.badSide Y U (ext S x₀ fun x : S => q x) ↔ v.badSide Y U q :=
  badSide_congr v fun x hx => by simp [ext, hS hx]

end SigmaModel.GapPairsFail
