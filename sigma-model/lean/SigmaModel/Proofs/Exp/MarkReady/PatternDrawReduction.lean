module

public import SigmaModel.Statements.Exp.ProductStages

/-!
# Restriction of auxiliary draws to the marked blocks

`PatternDrawReduction.Stmt` (L1441–L1444, L1494–L1497).
Every draw contributing to the full profile uses the mean outside the retained blocks.
Restriction to the retained blocks and extension by the mean reindex their sum.
-/

public section

open MeasureTheory

namespace SigmaModel

namespace MarkReady

open Classical in
private theorem sum_extend_none {ι α R : Type} [Fintype ι] [Fintype α] [AddCommMonoid R]
    (D : Finset ι) (f : (ι → Option α) → R)
    (hzero : ∀ σ, (¬ ∀ i, i ∉ D → σ i = none) → f σ = 0) :
    (∑ σ, f σ) = ∑ τ : D → Option α, f (fun i => if h : i ∈ D then τ ⟨i, h⟩ else none) := by
  classical
  let S := Finset.univ.filter (fun σ : ι → Option α => ∀ i, i ∉ D → σ i = none)
  have hS : ∀ σ ∈ S, ∀ i, i ∉ D → σ i = none :=
    fun σ hσ => (Finset.mem_filter.mp hσ).2
  let extend (τ : D → Option α) (i : ι) := if h : i ∈ D then τ ⟨i, h⟩ else none
  calc
    (∑ σ, f σ) = ∑ σ ∈ S, f σ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ => hzero σ ?_)
      intro h
      exact hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    _ = ∑ τ : D → Option α, f (extend τ) := by
      refine Finset.sum_bij' (fun σ _ i => σ i) (fun τ _ => extend τ)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
      · intro τ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [extend, hi]⟩
      · intro σ hσ
        funext i
        by_cases hi : i ∈ D
        · simp [extend, hi]
        · simp [extend, hi, hS σ hσ i hi]
      · intro τ _
        funext i
        simp [extend, i.property]
      · intro σ hσ
        congr 1
        funext i
        by_cases hi : i ∈ D
        · simp [extend, hi]
        · simp [extend, hi, hS σ hσ i hi]

end MarkReady

theorem PatternDrawReduction.proof : PatternDrawReduction.Stmt := by
  classical
  intro h n Cl hn hCl
  refine Uniformly.mono (by omega) (h n Cl hn hCl) ?_
  intro _ _ _ _ _ hsupp 𝕜 _ G G' _ _ X r δ κ hData hReg _ _ vol V m Γ hm
  have hsupp' := hsupp 𝕜 G G' X r δ κ hData hReg
  let D := X.drawn Finset.univ m
  let f (σ : G' → Option X.g.block) :=
    X.patternInput vol V m Γ (fun Y => (σ Y).map Subtype.val)
  have hzero (σ : G' → Option X.g.block) (hσ : ¬ ∀ i, i ∉ D → σ i = none) :
      f σ = 0 := by
    have hpoint (q : Config G n) :
        X.patternIntegrand vol V m Γ (fun Y => (σ Y).map Subtype.val) q = 0 := by
      let s : StepState n G G' := ⟨Finset.univ, m, V, q⟩
      let A (Y : G') : Option Lattice := (σ Y).map Subtype.val
      have htests : X.allTests s (Γ.biUnion Prod.snd) A = 0 := by
        by_contra hne
        have hc (Y : G') (k : Lattice) (hk : A Y = some k) : k ∈ X.g.block := by
          obtain ⟨z, _, hz⟩ := Option.map_eq_some_iff.mp hk
          exact hz ▸ z.property
        have ht : X.IsTested s Finset.univ := by
          intro e _
          exact hm e
        have hfar := (hsupp' s (Γ.biUnion Prod.snd) A rfl ht hc hne).2
        apply hσ
        intro i hi
        have hnot : ¬ X.Near m 14 (X.g.blockPlace (X.T'.lift i)) := by
          intro hn
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
        exact Option.map_eq_none_iff.mp (hfar i hnot)
      change X.patternIntegrand vol V m Γ A q = 0
      unfold StepOn.patternIntegrand
      dsimp only
      rw [show X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A = 0 from htests]
      simp
    change (∫ q, X.patternIntegrand vol V m Γ (fun Y => (σ Y).map Subtype.val) q
      ∂productUnif G n) = 0
    simp only [hpoint, integral_zero]
  calc
    (∑ σ : G' → Option X.g.block, f σ) =
        ∑ τ : D → Option X.g.block, f (fun i => if h : i ∈ D then τ ⟨i, h⟩ else none) :=
      MarkReady.sum_extend_none D f hzero
    _ = _ := by
      apply Finset.sum_congr rfl
      intro τ _
      dsimp only [f]
      congr 1
      funext i
      unfold StepOn.choice
      by_cases hi : i ∈ D <;> simp [hi, D]

end SigmaModel
