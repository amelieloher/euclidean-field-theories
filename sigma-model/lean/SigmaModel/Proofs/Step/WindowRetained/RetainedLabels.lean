module

public import SigmaModel.Defs.Exp.Weight

/-! Finite retained labels in LowWindowRetainedBound, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Finset

/-- Only ordinary exponent labels can have order below six. Each of their
origin and block set is contained in its support. -/
theorem retained_labels_finite {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G') :
    {l : StepLabel G G' | l.order < 6 ∧ X.supp l ⊆ B}.Finite := by
  classical
  let D := ((univ : Finset TermKind) ×ˢ B) ×ˢ (B.powerset ×ˢ (univ : Finset (Fin 3)))
  let labels : Finset (StepLabel G G') :=
    D.image fun p => .term p.1.1 p.1.2 p.2.1 p.2.2
  refine labels.finite_toSet.subset ?_
  intro l hl
  have ho : l.order < 6 := hl.1
  cases l with
  | term κ o P r =>
    have hp : insert o P ⊆ X.supp (.term κ o P r) := by
      intro y hy
      unfold StepOn.supp wide
      refine mem_biUnion.mpr ⟨y, hy, mem_image.mpr
        ⟨X.T'.lift y, ?_, X.T'.proj_lift y⟩⟩
      unfold planeBall
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · intro i
        simp
      · intro i
        simp
      · rw [sub_self]
        simp [euclNorm]
        positivity
    have hB : insert o P ⊆ B := hp.trans hl.2
    have hoB : o ∈ B := hB (mem_insert_self _ _)
    have hPB : P ⊆ B := (subset_insert _ _).trans hB
    exact mem_image.mpr ⟨((κ, o), (P, r)),
      by simp [D, hoB, mem_powerset.mpr hPB], rfl⟩
  | _ => simp [StepLabel.order] at ho

end SigmaModel.WindowRetained
