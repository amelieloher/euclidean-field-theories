module

public import SigmaModel.Proofs.Exp.BondTerms.Fold

/-!
# Local evaluation of a folded kernel on a finite index set (L1407)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient

variable {Γ I J I' J' E : Type} [AddGroup Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem local_fold_action (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J')
    {A : I → J → ℝ} {b : ℝ} (hA : RowLe A b) (hi : P.Invariant Q A)
    (i : I) (S : Finset J') (u : S → E) (v : J → E)
    (hS : ∀ j, A i j ≠ 0 → Q.proj j ∈ S)
    (hv : ∀ j (hj : A i j ≠ 0), u ⟨Q.proj j, hS j hj⟩ = v j) :
    (∑ j : S, P.fold Q A (P.proj i) j.val • u j) = action A v i := by
  classical
  let F (j : J') := if hj : j ∈ S then u ⟨j, hj⟩ else 0
  let D := ∑ j : S, ‖u j‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hF (j : J') : ‖F j‖ ≤ D := by
    by_cases hj : j ∈ S
    · simp only [F, dite_eq_left hj]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (u j))
        (Finset.mem_univ (⟨j, hj⟩ : S))
    · simpa [F, hj] using hD
  calc
    _ = ∑ j : S, P.fold Q A (P.proj i) j.val • F j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp [F, j.property]
    _ = action A (F ∘ Q.proj) i := fold_restricted_action P Q hA hi F hD hF i S hS
    _ = _ := by
      unfold action
      apply tsum_congr
      intro j
      by_cases hj : A i j = 0
      · simp [hj]
      · change A i j • F (Q.proj j) = A i j • v j
        rw [show F (Q.proj j) = u ⟨Q.proj j, hS j hj⟩ by simp [F, hS j hj], hv j hj]

end SigmaModel.BondTerms
