module

public import SigmaModel.Statements.Loc.CoverAssembly

/-!
# LocRegionDifference, mixed differences and telescoping (L2939, L2969–L2974)

A rectangle is bounded in each coordinate by the sum of the two parallel
one-site differences. The two bounds can be multiplied before taking a root.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators Classical

theorem rectangle_abs_sq_le (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ) :
    |f₁₁ - f₁₀ - f₀₁ + f₀₀| ^ 2 ≤
      (|f₁₀ - f₀₀| + |f₁₁ - f₀₁|) * (|f₀₁ - f₀₀| + |f₁₁ - f₁₀|) := by
  have hx : |f₁₁ - f₁₀ - f₀₁ + f₀₀| ≤ |f₁₀ - f₀₀| + |f₁₁ - f₀₁| := by
    rw [show f₁₁ - f₁₀ - f₀₁ + f₀₀ = (f₀₀ - f₁₀) + (f₁₁ - f₀₁) by ring]
    simpa only [abs_sub_comm f₀₀ f₁₀] using abs_add_le (f₀₀ - f₁₀) (f₁₁ - f₀₁)
  simpa only [pow_two] using mul_le_mul hx
    (by simpa only [show f₁₁ - f₁₀ - f₀₁ + f₀₀ =
      (f₀₀ - f₀₁) + (f₁₁ - f₁₀) by ring, abs_sub_comm f₀₀ f₀₁] using
      abs_add_le (f₀₀ - f₀₁) (f₁₁ - f₁₀))
    (abs_nonneg _) (by positivity)

open Classical in
theorem exists_erase_sum_bound {V : Type} (S : Finset V) (F : Finset V → ℝ)
    (valid : V → ℝ → Prop) (hzero : ∀ a, valid a 0)
    (hstep : ∀ R ⊆ S, ∀ a ∈ R, ∃ d, valid a d ∧ |F R - F (R.erase a)| ≤ d) :
    ∃ D : V → ℝ, (∀ a, valid a (D a)) ∧ |F S - F ∅| ≤ ∑ a ∈ S, D a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, hzero, by simp⟩
  | insert a S ha ih =>
      have hsub : S ⊆ insert a S := Finset.subset_insert _ _
      obtain ⟨D, hD, hs⟩ := ih (fun R hR => hstep R (hR.trans hsub))
      obtain ⟨d, hd, hb⟩ := hstep _ (subset_refl _) a (Finset.mem_insert_self _ _)
      rw [Finset.erase_insert ha] at hb
      refine ⟨Function.update D a d, fun b => ?_, ?_⟩
      · by_cases h : b = a
        · simpa [h] using hd
        · simpa [Function.update_of_ne h] using hD b
      · rw [Finset.sum_insert ha, Function.update_self]
        have he : ∑ b ∈ S, Function.update D a d b = ∑ b ∈ S, D b :=
          Finset.sum_congr rfl fun b hb =>
            Function.update_of_ne (show b ≠ a from fun he => ha (he ▸ hb)) _ _
        rw [he, show F (insert a S) - F ∅ = (F (insert a S) - F S) + (F S - F ∅) by ring]
        exact (abs_add_le _ _).trans (add_le_add hb hs)

end SigmaModel.LocRegionDifference
