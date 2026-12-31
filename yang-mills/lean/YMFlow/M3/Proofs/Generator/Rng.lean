module

public import YMFlow.M3.Proofs.Generator.Loc
public import YMFlow.M3.Proofs.Generator.Star

/-!
# l.generator, helper: kernels of finite range which commute with the magnetic translations are local
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N b : ℕ} {S S' : Type}

/-- The labels of bounded weight are finitely many. -/
theorem finite_wt {α : Type} {w : α → ℝ} (hw : IsWt w) (M : ℝ) : {a | w a ≤ M}.Finite := by
  by_cases hM : M ≤ 0
  · convert Set.finite_empty
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_le_of_lt hM (zero_lt_one.trans_le (hw.one_le a))
  · have h0 : 0 < M := not_le.1 hM
    have h1 := hw.summ.tendsto_cofinite_zero.eventually (gt_mem_nhds (show 0 < (M ^ 6)⁻¹ by positivity))
    refine (Filter.eventually_cofinite.1 h1).subset fun a (ha : w a ≤ M) => ?_
    show ¬ (w a ^ 6)⁻¹ < (M ^ 6)⁻¹
    have h2 : 0 < w a := zero_lt_one.trans_le (hw.one_le a)
    rw [not_lt]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h2.le ha 6)

end YMFlow.M3.Proofs.Generator
