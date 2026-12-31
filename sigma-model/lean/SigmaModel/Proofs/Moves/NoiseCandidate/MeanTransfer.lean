module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# CompactNoiseCandidate: block means under a correspondence of blocks (P2:L973–978, L1769)

A general lemma for any two grids: a correspondence of the fine sites of two blocks which keeps
the unnormalised weights and the spins keeps the block mean.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactNoiseCandidate

variable {n : ℕ} {φ : ℝ → ℝ}

/-- Block means agree under a correspondence of the two blocks. -/
theorem mean_transfer {g g' : Grid} {Y : g.Y} {Y' : g'.Y}
    (e : {x : g.X // g.index x = Y} ≃ {x : g'.X // g'.index x = Y'})
    (hraw : ∀ x, g'.raw φ Y' (e x).1 = g.raw φ Y x.1)
    {q : Config g.X n} {q' : Config g'.X n} (hq : ∀ x, q' (e x).1 = q x.1) :
    g.mean φ q Y = g'.mean φ q' Y' := by
  have hrestrict : ∀ (g : Grid) (Y : g.Y) (E : Type) [AddCommMonoid E] (f : g.X → E),
      (∀ x, g.index x ≠ Y → f x = 0) → ∑ x, f x = ∑ x : {x : g.X // g.index x = Y}, f x.1 := by
    intro g Y E _ f hf
    rw [← Finset.sum_subtype (Finset.univ.filter fun x => g.index x = Y) (by simp) f]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x fun h => hx ?_).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hsum : ∑ z, g'.raw φ Y' z = ∑ z, g.raw φ Y z := by
    rw [hrestrict g' Y' ℝ _ fun x hx => by exact ite_eq_right hx,
      hrestrict g Y ℝ _ fun x hx => by exact ite_eq_right hx,
      ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ => hraw x
  unfold Grid.mean
  rw [hrestrict g Y (Amb n) _ fun x hx => by
      rw [CompactMargins.Q_zero_of_outside g φ Y x hx, zero_smul],
    hrestrict g' Y' (Amb n) _ fun x hx => by
      rw [CompactMargins.Q_zero_of_outside g' φ Y' x hx, zero_smul],
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Grid.Q
  rw [hraw, hsum, hq]

end SigmaModel.CompactNoiseCandidate
