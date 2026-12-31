module

public import YMFlow.M2.Proofs.Comparison.Final

/-!
# p.comparison: the norm from the bounds at a field and a direction

`psiNorm_le`: a bound `C β^x` of the weighted sums at every field, first link and direction of the basis
gives the bound `(dim + 1)³ C β^x` of the norm (e.norm) (the largest coefficient is at most the sum of the
coefficients). `small_real`: for `β` below a threshold `A₀` the crude bound is a constant times `β^x`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Below the threshold. -/
theorem small_real {TA TP D x A₀ β : ℝ} (n : ℕ) (hTP : 0 ≤ TP) (hD : 0 ≤ D) (hβ : 3 ≤ β)
    (hA : β ≤ A₀) :
    TA * β ^ TP * (Real.log β ^ D + 1) ^ (n + 3) ≤
      (max TA 0 * A₀ ^ TP * (Real.log A₀ ^ D + 1) ^ (n + 3) * A₀ ^ |x|) * β ^ x := by
  have hβ0 : 0 < β := by linarith
  have hA0 : 0 < A₀ := by linarith
  have hL : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
  have hLA : Real.log β ≤ Real.log A₀ := Real.log_le_log hβ0 hA
  have h1 : 1 ≤ A₀ ^ |x| * β ^ x := by
    have e : A₀ ^ |x| * A₀ ^ (-|x|) = 1 := by
      rw [← Real.rpow_add hA0, add_neg_cancel, Real.rpow_zero]
    have h2 : A₀ ^ (-|x|) ≤ β ^ (-|x|) :=
      Real.rpow_le_rpow_of_nonpos hβ0 hA (by linarith [abs_nonneg x])
    have h3 : β ^ (-|x|) ≤ β ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [neg_abs_le x])
    rw [← e]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (Real.rpow_nonneg hA0.le _)
  have hP : (Real.log β ^ D + 1) ^ (n + 3) ≤ (Real.log A₀ ^ D + 1) ^ (n + 3) := by
    have := Real.rpow_le_rpow hL hLA hD
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hB : β ^ TP ≤ A₀ ^ TP := Real.rpow_le_rpow hβ0.le hA hTP
  have hT : TA ≤ max TA 0 := le_max_left _ _
  have hT0 : 0 ≤ max TA 0 := le_max_right _ _
  have hM : 0 ≤ max TA 0 * A₀ ^ TP * (Real.log A₀ ^ D + 1) ^ (n + 3) := by
    have := Real.rpow_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ A₀)) D
    positivity
  calc TA * β ^ TP * (Real.log β ^ D + 1) ^ (n + 3)
      ≤ max TA 0 * A₀ ^ TP * (Real.log A₀ ^ D + 1) ^ (n + 3) := by
        have := Real.rpow_nonneg hL D
        have h0 : 0 ≤ β ^ TP * (Real.log β ^ D + 1) ^ (n + 3) := by positivity
        calc TA * β ^ TP * (Real.log β ^ D + 1) ^ (n + 3)
            = TA * (β ^ TP * (Real.log β ^ D + 1) ^ (n + 3)) := by ring
          _ ≤ max TA 0 * (β ^ TP * (Real.log β ^ D + 1) ^ (n + 3)) :=
            mul_le_mul_of_nonneg_right hT h0
          _ ≤ max TA 0 * (A₀ ^ TP * (Real.log A₀ ^ D + 1) ^ (n + 3)) := by gcongr
          _ = _ := by ring
    _ ≤ max TA 0 * A₀ ^ TP * (Real.log A₀ ^ D + 1) ^ (n + 3) * (A₀ ^ |x| * β ^ x) :=
        le_mul_of_one_le_right hM h1
    _ = _ := by ring

theorem card_dirs_le (j : ℕ) (hj : j < 3) :
    ((Fintype.card (Fin (j + 1) → LieIdx N) : ℕ) : ℝ) ≤ ((Fintype.card (LieIdx N) : ℝ) + 1) ^ 3 := by
  rw [Fintype.card_fun, Fintype.card_fin (j + 1)]
  push_cast
  have h0 : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
  calc (Fintype.card (LieIdx N) : ℝ) ^ (j + 1) ≤ ((Fintype.card (LieIdx N) : ℝ) + 1) ^ (j + 1) :=
        pow_le_pow_left₀ h0 (by linarith) _
    _ ≤ ((Fintype.card (LieIdx N) : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)

/-- **The norm from the bounds at a field and a direction.** -/
theorem psiNorm_le {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {D a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j' : ℕ, j' < 3 → ∀ A : Field ℤ (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      ∀ (e₁ : Link ℤ) (as : Fin (j' + 1) → LieIdx N),
      ∑' es : Fin j' → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) *
          ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ es) (fun i => lieBasis N (as i))‖ₑ ≤
        ENNReal.ofReal a) :
    psiNormD F m hm1 W H n P Z D ≤
      ENNReal.ofReal (((Fintype.card (LieIdx N) : ℝ) + 1) ^ 3 * a) := by
  unfold psiNormD normDOf
  refine iSup₂_le fun j hj => iSup₂_le fun A hA => iSup_le fun e₁ => ?_
  have hj3 : j < 3 := Finset.mem_range.1 hj
  calc _ ≤ ∑' es : Fin j → Link ℤ, ∑ as : Fin (j + 1) → LieIdx N,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ es) (fun i => lieBasis N (as i))‖ₑ := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [← Finset.mul_sum]
        gcongr
        exact cdm_le_sum _
    _ = ∑ as : Fin (j + 1) → LieIdx N, ∑' es : Fin j → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ es) (fun i => lieBasis N (as i))‖ₑ :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _as : Fin (j + 1) → LieIdx N, ENNReal.ofReal a :=
        Finset.sum_le_sum fun as _ => h j hj3 A hA e₁ as
    _ = ENNReal.ofReal ((Fintype.card (Fin (j + 1) → LieIdx N) : ℝ) * a) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_dirs_le j hj3) ha)

end YMFlow.M2.Proofs.Comparison
