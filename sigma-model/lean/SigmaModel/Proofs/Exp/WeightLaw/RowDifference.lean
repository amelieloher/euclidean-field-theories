module

public import SigmaModel.Proofs.Exp.WeightLaw.StepKernels

/-! # Uniform differences of the affine precision rows (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

open Matrix

/-- A modified-gradient row reads at most four root entries at a given column. -/
theorem rowKer_entry_difference {G : Type} [AddCommGroup G] (s : Fin 2 → G)
    (c₀ : ℝ) (A A' : EdgeOf G → EdgeOf G → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ e f, ‖A e f - A' e f‖ ≤ t) (r : RowOf G) (x : G) :
    ‖rowKer s c₀ A r x - rowKer s c₀ A' r x‖ ≤ 4*t := by
  classical
  by_cases hr : r.1 = 0
  · simp [rowKer,hr,ht]
  · let F (i : Fin 2) : Finset (EdgeOf G) := {(x,i),(x-s i,i)}
    let S := F 0 ∪ F 1
    have hS : S.card ≤ 4 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h0 : (F 0).card ≤ 2 := Finset.card_le_two
      have h1 : (F 1).card ≤ 2 := Finset.card_le_two
      omega
    have hzero (e : EdgeOf G) (he : e ∉ S) : gradKer s e x = 0 := by
      have he' : e ∉ F e.2 := by
        intro hh
        apply he
        rcases e with ⟨z,i⟩
        fin_cases i
        · exact Finset.mem_union_left _ hh
        · exact Finset.mem_union_right _ hh
      rcases e with ⟨z,i⟩
      simp only [F,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,and_true,
        not_or] at he'
      have h₀ : x ≠ z := Ne.symm he'.1
      have h₁ : x ≠ z+s i := fun h => he'.2 (eq_sub_of_add_eq h.symm)
      simp [gradKer,h₀,h₁]
    have hgrad (e : EdgeOf G) : ‖gradKer s e x‖ ≤ 1 := by
      unfold gradKer
      split_ifs <;> norm_num
    simp only [rowKer,hr,ite_false,kerMul]
    rw [tsum_eq_sum (s := S) (fun e he => by rw [hzero e he,mul_zero]),
      tsum_eq_sum (s := S) (fun e he => by rw [hzero e he,mul_zero]),
      ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ e ∈ S, ‖A r.2 e * gradKer s e x - A' r.2 e * gradKer s e x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ S, t := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← sub_mul,norm_mul]
        exact (mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)).trans
          (mul_le_of_le_one_right ht (hgrad e))
      _ = (S.card : ℝ)*t := by simp
      _ ≤ 4*t := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) ht

end SigmaModel.WeightLaw
