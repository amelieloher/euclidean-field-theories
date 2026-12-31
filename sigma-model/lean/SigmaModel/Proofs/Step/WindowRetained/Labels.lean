module

public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! The ordinary label list used in LowWindowRetainedBound, L2008–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical

/-- The only orders of exponent kinds, including exceptional kinds. -/
theorem kind_order_cases (k : TermKind) : k.order = 2 ∨ k.order = 4 ∨ k.order = 6 := by
  cases k with
  | mat j => fin_cases j <;> decide
  | poly j => fin_cases j <;> decide
  | _ => decide

/-- All label orders are at least two. -/
theorem label_order_ge_two {G G' : Type} (a : StepLabel G G') : 2 ≤ a.order := by
  cases a with
  | term k o P r =>
    simp only [StepLabel.order]
    rcases kind_order_cases k with h | h | h <;> rw [h] <;> omega
  | _ => simp [StepLabel.order]

/-- A retained pair necessarily consists of two first powers of order two. -/
theorem order_two_label {G G' : Type} (a : StepLabel G G') (ha : a.order = 2) :
    ∃ k o P, a = .term k o P 0 ∧ k.order = 2 := by
  cases a with
  | term k o P r =>
    simp only [StepLabel.order] at ha
    rcases kind_order_cases k with h | h | h <;> rw [h] at ha
    · have hr : r = 0 := Fin.ext (by omega)
      subst r
      exact ⟨k, o, P, rfl, h⟩
    · omega
    · omega
  | _ => simp [StepLabel.order] at ha

open Bg.Polymer in
/-- Every ordinary term is an admissible background singleton. -/
theorem base_term_single {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (k : TermKind) (o : G') (P : Finset G') (r : Fin 3) :
    X.selections.IsBase {StepLabel.term k o P r} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold connected
    rw [SimpleGraph.connected_iff]
    constructor
    · intro a b
      have he : a = b := Subtype.ext (by
        have ha := a.property
        have hb := b.property
        simpa using (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
      exact he ▸ SimpleGraph.Reachable.refl _
    · exact ⟨⟨StepLabel.term k o P r, by simp⟩⟩
  · change X.ValidSel {StepLabel.term k o P r}
    constructor <;> simp
    aesop
  · simp [Selections.outsOf, StepOn.selections, StepLabel.outs]

open Bg.Polymer in
/-- A pair with intersecting supports is connected in the overlap graph. -/
theorem connected_pair_of_overlap {Λ G : Type} (supp : Λ → Finset G)
    (a b : Λ) (h : ¬ Disjoint (supp a) (supp b)) : connected supp {a, b} := by
  classical
  unfold connected
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    by_cases he : x = y
    · subst y
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      simp only [SimpleGraph.induce_adj, overlapGraph, SimpleGraph.fromRel_adj]
      have hn : (x : Λ) ≠ (y : Λ) := fun hv => he (Subtype.ext hv)
      refine ⟨hn, ?_⟩
      have hx : (x : Λ) = a ∨ (x : Λ) = b := by simpa using x.property
      have hy : (y : Λ) = a ∨ (y : Λ) = b := by simpa using y.property
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (hn (hx.trans hy.symm)).elim
      · rw [hx, hy]
        exact Or.inl h
      · rw [hx, hy]
        exact Or.inr h
      · exact (hn (hx.trans hy.symm)).elim
  · exact ⟨⟨a, by simp⟩⟩

/-- Intersecting first-power exponent factors form a valid background pair. -/
theorem base_term_pair {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (k k' : TermKind) (o o' : G') (P P' : Finset G')
    (h : ¬ Disjoint (X.supp (.term k o P 0)) (X.supp (.term k' o' P' 0))) :
    X.selections.IsBase {StepLabel.term k o P 0, StepLabel.term k' o' P' 0} := by
  classical
  refine ⟨connected_pair_of_overlap X.supp _ _ h, ?_, ?_⟩
  · change X.ValidSel {StepLabel.term k o P 0, StepLabel.term k' o' P' 0}
    constructor <;> simp
    aesop
  · simp [Selections.outsOf, StepOn.selections, StepLabel.outs]

end SigmaModel.WindowRetained
