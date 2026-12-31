module

public import SigmaModel.Proofs.Exp.IntegralBase.Directions

/-! Summation of the auxiliary draws in SelectionIntegralBase, L1481–L1486. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

theorem jetAt_sum {𝕜 G ι : Type} [RCLike 𝕜] {n r : ℕ} (u : ℝ)
    (V : Config G n) (I : Finset ι) (f : ι → Config G n → 𝕜) (N : ℝ)
    (h : ∀ i ∈ I, JetAt r u (f i) V N) :
    JetAt r u (fun V' => ∑ i ∈ I, f i V') V (I.card * N) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    refine ⟨fun j A => contDiffAt_const,fun j hj A hA => ?_⟩
    by_cases hz : j = 0
    · subst j
      simp
    · simp [iteratedFDeriv_const_of_ne hz]
  | insert i I hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    have hI := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine ⟨fun j A => (hi'.1 j A).add (hI.1 j A),fun j hj A hA => ?_⟩
    change ‖iteratedFDeriv ℝ j ((fun z => f i (rotateSpins A z V)) +
      fun z => ∑ k ∈ I, f k (rotateSpins A z V)) 0 (fun j => Pi.single j 1)‖ ≤ _
    rw [iteratedFDeriv_add_apply ((hi'.1 j A).of_le (by exact_mod_cast hj))
      ((hI.1 j A).of_le (by exact_mod_cast hj)),add_apply]
    exact (norm_add_le _ _).trans ((add_le_add (hi'.2 j hj A hA)
      (hI.2 j hj A hA)).trans_eq (by ring))

end SigmaModel.IntegralBase

