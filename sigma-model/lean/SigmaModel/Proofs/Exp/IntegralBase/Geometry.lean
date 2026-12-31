module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Proofs.Obs.Loads.LoadUnion
import SigmaModel.Proofs.Obs.Loads.Distance

/-! Size and diameter estimates for SelectionIntegralBase, L1664–L1668 and L1675. -/

public section

namespace SigmaModel.IntegralBase

open Bg.Polymer

theorem support_geometry : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G Λ : Type} [AddCommGroup G] (T : Periods G) (M : ℕ) (S : Λ → Finset G)
      (D : Finset Λ), 1 ≤ M → connected S D →
      let h : ℝ := ∑ l ∈ D, (T.load M (S l) : ℝ)
      (D.card : ℝ) ≤ h ∧
      ((supportUnion S D).card : ℝ) ≤ C * M ^ 2 * h ∧
      ∀ x ∈ supportUnion S D, ∀ y ∈ supportUnion S D,
        (T.graphDist x y : ℝ) ≤ C * M * h := by
  obtain ⟨C₀, hC₀, hload⟩ := LoadSize.proof
  obtain ⟨C₁, hC₁, hunion⟩ := LoadUnion.proof 0
  refine ⟨max 1 (max C₀ (C₀ * C₁)), le_max_left _ _, ?_⟩
  intro G Λ _ T M S D hM hconn h
  classical
  have hC : C₀ ≤ max 1 (max C₀ (C₀ * C₁)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC' : C₀ * C₁ ≤ max 1 (max C₀ (C₀ * C₁)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hcard (l : Λ) : (1 : ℝ) ≤ T.load M (S l) :=
    by exact_mod_cast (hload G T M (S l) hM).1
  have hD : (D.card : ℝ) ≤ h := by
    simpa [h] using Finset.sum_le_sum (s := D) (fun l _ => hcard l)
  refine ⟨hD, ?_, ?_⟩
  · calc
      _ ≤ ∑ l ∈ D, ((S l).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := D) (t := S)
      _ ≤ ∑ l ∈ D, (C₀ * (M : ℝ) ^ 2) * T.load M (S l) :=
        Finset.sum_le_sum fun l _ => (hload G T M (S l) hM).2.2.2.1
      _ = C₀ * M ^ 2 * h := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr
  · have hU := hunion G Λ T M S D (supportUnion S D) hM hconn
        (fun y hy => by
          obtain ⟨l, hl, hy'⟩ := Finset.mem_biUnion.mp hy
          exact ⟨l, hl, y, hy', by simp [ObsLoads.graphDist_self]⟩)
    intro x hx y hy
    calc
      _ ≤ C₀ * M * T.load M (supportUnion S D) :=
        (hload G T M (supportUnion S D) hM).2.2.2.2 x hx y hy
      _ ≤ C₀ * M * (C₁ * h) := by gcongr
      _ = C₀ * C₁ * M * h := by ring
      _ ≤ _ := by gcongr

end SigmaModel.IntegralBase

