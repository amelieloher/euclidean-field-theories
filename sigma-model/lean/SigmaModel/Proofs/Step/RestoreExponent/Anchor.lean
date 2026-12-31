module

public import SigmaModel.Proofs.Exp.Tests.SelectionTests
public import SigmaModel.Defs.Exp.Selections

/-! The anchor of a nonzero raw term lies in its support (L1680–L1684, L1752, L2114). -/

public section

namespace SigmaModel

open Classical Bg.Polymer

/-- Grouped smooth terms vanish if their anchor is outside the support, provided
the primitive anchor weights are supported on their respective places. -/
theorem Selections.smoothPart_zero_off_anchor {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G Λ : Type} [AddCommGroup G] (S : Selections 𝕜 n G Λ) (T : Periods G)
    (u : ℝ) (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G)
    (E : Finset (EdgeOf G)) (ha : ∀ l, S.anchor l o ≠ 0 → o ∈ S.supp l)
    (ho : o ∉ P) : S.smoothPart T u sel o P E = 0 := by
  funext V
  unfold Selections.smoothPart
  split
  · have hz (c : Tuple (Finset Λ)) : S.smoothSummand T sel o P E c V = 0 := by
      unfold Selections.smoothSummand
      split
      · rename_i hc
        have hzero (i : Fin (c.1 + 1)) (l : Λ) (hl : l ∈ c.2 i) :
            S.anchor l o = 0 := by
          by_contra hn
          apply ho
          rw [← hc.2.2.1]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨l, hl, ha l hn⟩⟩
        have hsum : (∑ i, ∑ l ∈ c.2 i, S.anchor l o) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero (hzero i)
        simp [Selections.tupleAnchor, hsum]
      · rfl
    simp [hz]
  · rfl

/-- The raw output support contains its anchor, independently of bounds on its weights. -/
theorem StepOn.smoothOut_zero_off_anchor {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (o : G') (P : Finset G') (E : Finset (EdgeOf G')) (ho : o ∉ P) :
    X.smoothOut o P E = 0 := by
  change X.selections.smoothPart X.T' X.u' (fun _ => True) o P E = 0
  exact X.selections.smoothPart_zero_off_anchor X.T' X.u' _ o P E
    (fun l => (SelectionTests.proof 𝕜 n G G' X).2.2.2.1 l o) ho

end SigmaModel
