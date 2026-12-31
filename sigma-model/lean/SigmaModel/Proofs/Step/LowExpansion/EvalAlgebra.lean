module

public import SigmaModel.Proofs.Step.LowExpansion.GramProduct

/-! Evaluation of Taylor coefficients in LowExpansionParts (L1926, L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {X X' : Type} {n : ℕ} {φ : Leg X X' → Amb n}

private theorem summand_add (F H : Gram X X') (m : Sym2 (Leg X X') →₀ ℕ) :
    (F + H).evalSummand φ m = F.evalSummand φ m + H.evalSummand φ m := by
  simp only [Gram.evalSummand, map_add, add_mul]

/-- Evaluation preserves addition on the absolutely evaluable series. -/
theorem hasEval_add {F H : Gram X X'} (hF : F.HasEval φ) (hH : H.HasEval φ) :
    (F + H).HasEval φ ∧ (F + H).eval φ = F.eval φ + H.eval φ := by
  unfold Gram.HasEval at hF hH
  refine ⟨?_, ?_⟩
  · unfold Gram.HasEval
    exact (hF.add hH).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => by
      rw [summand_add]
      exact abs_add_le _ _
  · change (∑' m, (F + H).evalSummand φ m) =
      (∑' m, F.evalSummand φ m) + ∑' m, H.evalSummand φ m
    simp_rw [summand_add]
    exact hF.of_abs.tsum_add hH.of_abs

/-- The evaluation of a constant Gram series. -/
theorem hasEval_C (a : ℝ) :
    Gram.HasEval (MvPowerSeries.C a : Gram X X') φ ∧
      Gram.eval (MvPowerSeries.C a : Gram X X') φ = a := by
  have hz (m : Sym2 (Leg X X') →₀ ℕ) (hm : m ≠ 0) :
      Gram.evalSummand (MvPowerSeries.C a : Gram X X') φ m = 0 := by
    simp [Gram.evalSummand, MvPowerSeries.coeff_C, hm]
  refine ⟨summable_of_ne_finset_zero (s := {0}) (fun m hm => by
    rw [hz m (by simpa using hm), abs_zero]), ?_⟩
  change (∑' m, Gram.evalSummand (MvPowerSeries.C a : Gram X X') φ m) = a
  rw [tsum_eq_single 0 hz]
  simp [Gram.evalSummand]

/-- Real scalar multiplication preserves evaluation. -/
theorem hasEval_smul {F : Gram X X'} (a : ℝ) (hF : F.HasEval φ) :
    (a • F).HasEval φ ∧ (a • F).eval φ = a * F.eval φ := by
  have he (m : Sym2 (Leg X X') →₀ ℕ) :
      (a • F).evalSummand φ m = a * F.evalSummand φ m := by
    simp [Gram.evalSummand, smul_eq_mul, mul_assoc]
  refine ⟨?_, ?_⟩
  · unfold Gram.HasEval at hF ⊢
    simp only [he, abs_mul]
    exact hF.mul_left _
  · change (∑' m, (a • F).evalSummand φ m) = a * ∑' m, F.evalSummand φ m
    simp only [he, tsum_mul_left]

theorem hasEval_sum {ι : Type*} (S : Finset ι) (F : ι → Gram X X')
    (hF : ∀ i ∈ S, (F i).HasEval φ) :
    (∑ i ∈ S, F i).HasEval φ ∧ (∑ i ∈ S, F i).eval φ = ∑ i ∈ S, (F i).eval φ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (hasEval_C (φ := φ) 0)
  | insert i S hi ih =>
    obtain ⟨hs, he⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    obtain ⟨ha, ea⟩ := hasEval_add (hF i (Finset.mem_insert_self _ _)) hs
    simpa only [Finset.sum_insert hi, he] using And.intro ha ea

end SigmaModel.LowExpansionAux

