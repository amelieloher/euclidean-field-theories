module

public import SigmaModel.Proofs.Bg.Gauss.Charts.Difference
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! # Uniform composition differences on compact smooth domains (L7073–L7078). -/

public section

namespace SigmaModel.WeightLaw

open Bg

/-- The factorial jet of a smooth composition difference has a uniform modulus on a
compact segment-containing domain. -/
theorem compact_comp_difference {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (r : ℕ) (S : Set V) (hS : IsCompact S) (f : V → W)
    (hf : ∀ z ∈ S, ContDiffAt ℝ (r+1 : ℕ) f z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g h : E → V) (x : E),
      ContDiffAt ℝ r g x → ContDiffAt ℝ r h x → segment ℝ (g x) (h x) ⊆ S →
      jetNorm r (fun u => f (g u) - f (h u)) x ≤
        C * (1 + jetNorm r (fun u => g u - g x) x + jetNorm r (fun u => h u - h x) x) ^ r *
          jetNorm r (fun u => g u - h u) x := by
  obtain ⟨B, hB, hJet⟩ := LiftFlatScore.JetAt.compact hS hf
  obtain ⟨C, hC, h⟩ := JetNormCompDifference.proof r
  let M := (r + 2 : ℝ) * B
  have hM : 0 < M := by dsimp [M]; positivity
  have hM' (z : V) (hz : z ∈ S) : jetNorm (r+1) f z ≤ M := by
    unfold jetNorm jetNormOver
    calc
      _ ≤ ∑ _ ∈ Finset.range (r+1+1), B := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
          (by exact_mod_cast Nat.factorial_pos k))).trans
          ((hJet z hz).norm_le k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      _ = M := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, M]
        ring
  refine ⟨C*M, mul_pos hC hM, ?_⟩
  intro E _ _ g k x hg hk hseg
  exact h f g k x M hg hk (fun z hz => ⟨hf z (hseg hz), hM' z (hseg hz)⟩)

end SigmaModel.WeightLaw
