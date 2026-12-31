module

public import SigmaModel.Proofs.Exp.PolynomialTerms.Grouping
public import SigmaModel.Proofs.Exp.MatrixTerms.Counts
public import SigmaModel.Proofs.Exp.Marginals.Buffers

/-! Finite regional walk counts and polynomial charges, independent of the
number of potential support labels, LowWindowRetainedBound, L2030–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpPolynomialTerms LocSiteSums

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- A sum over distinct regional keys uses each walk at most once. -/
theorem regional_walk_count (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (L : Finset (G' × Finset G')) (k : ℕ)
    (hL : ∀ l ∈ L, l.2 ⊆ B) :
    ∑ l ∈ L, ExpMatrixTerms.walkCount X k l.1 l.2 ≤ ((X.sites B).card : ℝ) ^ (k+1) := by
  refine (ExpMatrixTerms.counts_le X hg hc k L (X.sites B)
    (fun l hl => ExpMarginals.sites_mono X (hL l hl)) univ (fun _ _ _ _ => mem_univ _)).trans ?_
  calc
    _ ≤ ∑ _ : Fin (k + 1) → X.sites B, (1 : ℝ) := by
      apply sum_le_sum
      intro v hv
      split <;> norm_num
    _ = _ := by simp [Fintype.card_coe]

/-- For each displacement template the distinct keys partition its possible origins.
This bound also permits an arbitrary restriction on the displacements. -/
theorem regional_grouped_restricted (B : Finset G') (L : Finset (G' × Finset G'))
    (p : ℕ × ℕ) (A : Set (Fin p.2 → Site 0 0 × Site 0 0))
    (hcharge : Summable (charge X.poly p)) (hL : ∀ l ∈ L, l.1 ∈ B)
    (hA : ∀ l ∈ L, ∀ r, r ∉ A → origins X r l = ∅) :
    ∑ l ∈ L, grouped X p l ≤ ((X.sites B).card : ℝ) *
      ∑' r, if r ∈ A then charge X.poly p r else 0 := by
  have hs : Summable (fun r => if r ∈ A then charge X.poly p r else 0) :=
    hcharge.of_nonneg_of_le (fun r => by split <;> simp [charge_nonneg])
      (fun r => by split <;> simp [charge_nonneg])
  unfold grouped
  rw [← Summable.tsum_finsetSum (fun l _ => grouped_summable X p hcharge l)]
  rw [← tsum_mul_left]
  refine (summable_sum (s := L) (fun l _ => grouped_summable X p hcharge l)).tsum_le_tsum
    (fun r => ?_) (hs.mul_left ((X.sites B).card : ℝ))
  by_cases hr : r ∈ A
  · rw [ite_eq_left hr, ← Finset.mul_sum, mul_comm ((X.sites B).card : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (charge_nonneg _ _ _)
    rw [← Nat.cast_sum, ← Finset.card_biUnion]
    · exact_mod_cast card_le_card (show L.biUnion (origins X r) ⊆ X.sites B from by
        intro x hx
        obtain ⟨l,hl,hx⟩ := mem_biUnion.mp hx
        exact ExpMarginals.sites_mono X (singleton_subset_iff.mpr (hL l hl))
          (mem_filter.mp hx).1)
    · exact fun l _ l' _ hne => origins_disjoint X r hne
  · rw [ite_eq_right hr,mul_zero]
    apply le_of_eq
    exact sum_eq_zero (fun l hl => by simp [hA l hl r hr])

/-- The unrestricted regional sum of absolute charges. -/
theorem regional_grouped (B : Finset G') (L : Finset (G' × Finset G'))
    (p : ℕ × ℕ) (hcharge : Summable (charge X.poly p)) (hL : ∀ l ∈ L, l.1 ∈ B) :
    ∑ l ∈ L, grouped X p l ≤ ((X.sites B).card : ℝ) * ∑' r, charge X.poly p r := by
  simpa using regional_grouped_restricted X B L p Set.univ hcharge hL
    (fun _ _ r hr => (hr (Set.mem_univ r)).elim)

end SigmaModel.WindowRetained
