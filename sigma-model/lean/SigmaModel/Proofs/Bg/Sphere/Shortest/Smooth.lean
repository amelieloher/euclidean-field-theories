module

public import SigmaModel.Statements.Bg.Sphere.ShortestRotation

/-!
# ShortestRotationSmooth

The local rotation in the frame of L4407–L4434 is smooth wherever its denominator is positive.

-/

public section

namespace SigmaModel.Bg

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

namespace Shortest

theorem rotation_contDiffOn {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {a b : E → Amb n} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b U) (h : ∀ x ∈ U, -1 < inner ℝ (a x) (b x)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => shortestRotation (a x) (b x)) U := by
  have hSL := (innerSL ℝ (E := Amb n)).contDiff (n := smoothOrder)
  have hi : ContDiffOn ℝ smoothOrder (fun x => inner ℝ (a x) (b x)) U :=
    (hSL.comp_contDiffOn ha).clm_apply hb
  have hden : ContDiffOn ℝ smoothOrder (fun x => (1 + inner ℝ (a x) (b x))⁻¹) U :=
    (contDiffOn_const.add hi).inv fun x hx => ne_of_gt (by linarith only [h x hx])
  have hs := ha.add hb
  have h₁ := (hSL.comp_contDiffOn hs).smulRight hs
  have h₂ := ((hSL.comp_contDiffOn ha).smulRight hb).const_smul (2 : ℝ)
  exact (contDiffOn_const.sub (hden.smul h₁)).add h₂

end Shortest

theorem ShortestRotationSmooth.proof : ShortestRotationSmooth.Stmt := by
  intro n
  exact Shortest.rotation_contDiffOn contDiff_fst.contDiffOn contDiff_snd.contDiffOn
    (fun _ hp => hp)

end SigmaModel.Bg
