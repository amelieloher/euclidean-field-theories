module

public import SigmaModel.Statements.Cal.Auxiliary

/-!
# CalFillExtension from CalFillContinuous, P2:L4596–4602
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

/-- `CalFillExtension` is the restriction of `CalFillContinuous` to grid points. -/
theorem CalFillExtension.proof_of (h : CalFillContinuous.Stmt) : CalFillExtension.Stmt := by
  intro n m hn hm hmn D hD
  obtain ⟨C, hC, K₀, hK₀, h⟩ := h n m hn hm hmn D hD
  refine ⟨C, hC, K₀, hK₀, fun K hK a ha v hv => ?_⟩
  obtain ⟨F, -, hF⟩ := h K hK a ha
  obtain ⟨h1, h2⟩ := hF v hv
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hapos : ∀ i, (0:ℝ) < a i := fun i => hKpos.trans_le (by exact_mod_cast (ha i).1)
  have hmem : ∀ x : Cal.Rect m a, (fun i => ((x i).val : ℝ)/a i) ∈ Set.Icc (0 : Fin m → ℝ) 1 := by
    intro x
    refine ⟨fun i => by positivity, fun i => ?_⟩
    change ((x i).val : ℝ)/a i ≤ 1
    rw [div_le_one (hapos i)]
    exact_mod_cast Nat.lt_succ_iff.mp (x i).isLt
  refine ⟨fun x => F (v, fun i => ((x i).val : ℝ)/a i), fun x => h1 x, fun x y => ?_⟩
  refine (h2 _ _ (hmem x) (hmem y)).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (hapos i)]
  have h3 : |((x i).val : ℝ)-(y i).val| ≤ Cal.rectDist x y := by
    have h4 : (((x i).val-(y i).val)+((y i).val-(x i).val) : ℕ) ≤ Cal.rectDist x y :=
      Finset.single_le_sum (f := fun i => ((x i).val-(y i).val)+((y i).val-(x i).val))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine le_trans ?_ (Nat.cast_le.mpr h4)
    rcases le_total (x i).val (y i).val with e | e
    · rw [abs_of_nonpos (by rw [sub_nonpos]; exact_mod_cast e), Nat.sub_eq_zero_of_le e,
        zero_add, Nat.cast_sub e]; linarith
    · rw [abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast e), Nat.sub_eq_zero_of_le e,
        add_zero, Nat.cast_sub e]
  exact div_le_div₀ (by positivity) h3 hKpos (by exact_mod_cast (ha i).1)

end
end SigmaModel
