module

public import SigmaModel.Proofs.Cluster.Selection.CornerGeometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
`ScreenBadRestore` at L6153. The restoration argument comes from the same repository's
earlier development.
-/

public section

namespace SigmaModel

theorem ScreenBadRestore.proof : ScreenBadRestore.Stmt := by
  classical
  intro a b _ _ _ _ F ⟨C, f, hF, hf⟩ ε v old ⟨g, h, hgh, hε⟩
  let r : ScreenLabels (Site a b) → ScreenLabels (Site a b) :=
    fun g x => if x ∈ screenUnitBall v then g x else old x
  have key : F g - F h = F (r g) - F (r h) := by
    simp only [hF, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : v ∈ screenCorners z
    · rw [hf z (r g) g fun x hx => by
            simp [r, ScreenSelection.corner_mem_unitBall hz hx],
          hf z (r h) h fun x hx => by
            simp [r, ScreenSelection.corner_mem_unitBall hz hx]]
    · have hne : ∀ x ∈ screenCorners z, x ≠ v := fun x hx h => hz (h ▸ hx)
      rw [hf z g h fun x hx => hgh x (hne x hx), hf z (r g) (r h) fun x hx => by
        simp only [r]
        split_ifs
        · exact hgh x (hne x hx)
        · rfl]
      simp
  have hoff : ∀ g, screenAgreesOff (screenUnitBall v) old (r g) :=
    fun g x hx => by simp [r, hx]
  by_contra hcon
  push Not at hcon
  have h1 := hcon (r g) (hoff g)
  have h2 := hcon (r h) (hoff h)
  rw [key] at hε
  have : F (r g) - F (r h) = (F (r g) - F old) - (F (r h) - F old) := by ring
  rw [this] at hε
  linarith [abs_sub (F (r g) - F old) (F (r h) - F old)]

end SigmaModel
