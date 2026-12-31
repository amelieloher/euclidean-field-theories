module

public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Gaussian.Gaussian03
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Gaussian.XU2

/-!
# x.normequiv, the comparisons of `PartCoord`, `PartSum`, `PartPoly`

A multilinear form on `𝔰𝔲(N)` is the sum of its values on the basis tuples times the coordinates; this
gives the operator norm against the largest coefficient and against the sum of the coefficients.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.NormEquiv

open YMFlow YMFlow.M2

variable {N : ℕ}

private theorem norm_le_sum {l : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    ‖M‖ ≤ ∑ α : Fin l → LieIdx N, ‖M (fun i => lieBasis N (α i))‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  rw [Lib.Gaussian.form_expand M x, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => Lib.Misc.abs_inner_basis_le _ _

/-- `PartCoord`: the largest coefficient against the operator norm. -/
theorem partCoord : NormEquiv.PartCoord N := by
  intro l M
  have h1 : coordDerivMax (N := N) (fun X => M X) ≤ (‖M‖₊ : ℝ≥0∞) := iSup_le fun α => Lib.Gaussian.coe_basis_le M α
  refine ⟨h1, ?_⟩
  have hK : coordDerivMax (N := N) (fun X => M X) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
  have hc : ∀ α : Fin l → LieIdx N, ‖M (fun i => lieBasis N (α i))‖ ≤
      (coordDerivMax (N := N) (fun X => M X)).toReal := fun α => by
    have h : (‖M (fun i => lieBasis N (α i))‖₊ : ℝ≥0∞) ≤ coordDerivMax (N := N) (fun X => M X) :=
      le_iSup (fun α : Fin l → LieIdx N => (‖M (fun i => lieBasis N (α i))‖₊ : ℝ≥0∞)) α
    simpa using ENNReal.toReal_mono hK h
  have h2 := Lib.Gaussian.norm_le_card_pow M ENNReal.toReal_nonneg hc
  calc (‖M‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖M‖ := (ofReal_norm M).symm
    _ ≤ ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) ^ l *
        (coordDerivMax (N := N) (fun X => M X)).toReal) := ENNReal.ofReal_le_ofReal h2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast]

/-- `PartSum`: the sum of the coefficients against the operator norm. -/
theorem partSum : NormEquiv.PartSum N := by
  intro l M
  refine ⟨?_, ?_⟩
  · calc (‖M‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖M‖ := (ofReal_norm M).symm
      _ ≤ ENNReal.ofReal (∑ α : Fin l → LieIdx N, ‖M (fun i => lieBasis N (α i))‖) :=
        ENNReal.ofReal_le_ofReal (norm_le_sum M)
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        simp only [ofReal_norm]; rfl
  · refine (Finset.sum_le_card_nsmul _ _ _ fun α _ => Lib.Gaussian.coe_basis_le M α).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
    simp only [Fintype.card_fin]

/-! ### `PartPoly` -/

/-- `𝔰𝔲(N)` is not zero for `N ≥ 2`: `E₀₁ - E₁₀` is in it. -/
private theorem one_le_card (hN : 2 ≤ N) : 1 ≤ Fintype.card (LieIdx N) := by
  simp only [Fintype.card_fin]
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
  let X : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -1 else 0
  have hX : X ∈ lieSub N := by
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [X, Matrix.star_apply, Matrix.of_apply, Matrix.neg_apply]
      split_ifs <;> simp_all
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [X, Matrix.diag_apply, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
  refine ⟨(⟨X, hX⟩ : ↥(lieSub N)), fun h => ?_⟩
  have h01 : X ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    rw [show X = 0 from congrArg Subtype.val h]; rfl
  simp [X] at h01

private theorem posRadius_zero {k : ℕ} (es : Fin k → Link ℤ) :
    posRadius (fun e : Link ℤ => e.1) {0} es = tupleRadius es := by
  simp only [posRadius, tupleRadius, posDistTo, Finset.singleton_nonempty, dif_pos, Finset.inf'_singleton]

/-- The locality norm at the origin, split into links and colours. -/
private theorem polyLocNorm_zero (ν : ℝ) (P : ZPoly N) :
    polyLocNorm (fun e : Link ℤ => e.1) {0} ν P = ∑' k : ℕ, ∑' es : Fin k → Link ℤ,
      ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
        ∑ α : Fin k → LieIdx N, (‖P k (fun i => (es i, α i))‖₊ : ℝ≥0∞) := by
  unfold polyLocNorm
  refine tsum_congr fun k => ?_
  rw [← (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Link ℤ) (fun _ => LieIdx N)).symm.tsum_eq,
    ENNReal.tsum_prod']
  refine tsum_congr fun es => ?_
  rw [tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← posRadius_zero]
  rfl

/-- `PartPoly`: `‖P‖°_ν ≤ polyLocNorm ≤ D^d ‖P‖°_ν`. -/
theorem partPoly : NormEquiv.PartPoly N := by
  intro hN ν d P hP
  have hS := @partSum N
  rw [polyLocNorm_zero]
  refine ⟨ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun es => ?_, ?_⟩
  · have h := (hS k (CKern.toForm (P k) es)).1
    simp only [Lib.Misc.toForm_basis] at h
    gcongr
  · rw [ZPoly.wnorm, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun es => ?_
    rw [mul_left_comm]
    gcongr _ * ?_
    rcases le_or_gt k d with hk | hk
    · have h := (hS k (CKern.toForm (P k) es)).2
      simp only [Lib.Misc.toForm_basis] at h
      refine h.trans ?_
      gcongr
      · exact_mod_cast one_le_card hN
    · simp [hP k hk]

end YMFlow.M2.Proofs.NormEquiv
