module

public import YMFlow.M3.Proofs.Kernels.SymD
public import YMFlow.M3.Proofs.Kernels.FTRapid

/-!
# l.kernels, helper: smooth functions in the symbol classes

A function smooth on `ℝ⁴` is in `S⁰`; if moreover it vanishes with its derivative at `0`, it is in `S²` (mean value
inequality twice). Hence `|k|² ∈ S²`, `|k|⁻² ∈ S⁻²`, `1 - e^{-|k|²} ∈ S²`, `χ(4|k|²) ∈ S⁰`.
-/

@[expose] public section

noncomputable section

open Set Metric

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma exists_bound_ball {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (q : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ k, ‖k‖ ≤ 1 → ‖iteratedFDeriv ℝ q f k‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Dir → ℝ) 1).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (le_infty q)).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun k hk => (hB k (mem_closedBall_zero_iff.2 hk)).trans
    (le_max_left _ _)⟩

lemma le_mul_rpow_of_nonpos {k : Dir → ℝ} (hk : k ∈ Om) (hk1 : ‖k‖ ≤ 1) {B e : ℝ} (hB : 0 ≤ B) (he : e ≤ 0) :
    B ≤ B * ‖k‖ ^ e := by
  have := rpow_anti hk hk1 he
  rw [Real.rpow_zero] at this
  nlinarith

/-- A smooth function is in `S⁰`. -/
lemma isSy_zero_of_contDiff {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) : IsSy 0 f := by
  refine ⟨hf.contDiffOn, fun q => ?_⟩
  obtain ⟨B, hB0, hB⟩ := exists_bound_ball hf q
  refine ⟨B, fun k hk hk1 => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen q isOpen_Om hk]
  exact (hB k hk1).trans (le_mul_rpow_of_nonpos hk hk1 hB0 (by simp))

/-- A smooth function vanishing with its derivative at `0` is in `S²`. -/
lemma isSy_two_of_vanish {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0) :
    IsSy 2 f := by
  have hd1 : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf).2
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Dir → ℝ) 1).exists_bound_of_continuousOn
    (hd1.continuous_fderiv (by simp)).continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (mem_closedBall_self zero_le_one))
  have hdiff : ∀ x, DifferentiableAt ℝ (fderiv ℝ f) x := fun x => hd1.differentiable (by simp) x
  have s1 : ∀ k, ‖k‖ ≤ 1 → ‖fderiv ℝ f k‖ ≤ M * ‖k‖ := fun k hk => by
    have := (convex_closedBall (0 : Dir → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hdiff x) hM (mem_closedBall_self zero_le_one) (mem_closedBall_zero_iff.2 hk)
    simpa [h1] using this
  have s2 : ∀ k, ‖k‖ ≤ 1 → ‖f k‖ ≤ M * ‖k‖ ^ 2 := fun k hk => by
    have := (convex_closedBall (0 : Dir → ℝ) ‖k‖).norm_image_sub_le_of_norm_fderiv_le
      (f := f) (C := M * ‖k‖) (fun x _ => hf.differentiable (by simp) x)
      (fun x hx => (s1 x ((mem_closedBall_zero_iff.1 hx).trans hk)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hM0))
      (mem_closedBall_self (norm_nonneg k)) (mem_closedBall_zero_iff.2 le_rfl)
    simpa [h0, sq, mul_assoc] using this
  refine ⟨hf.contDiffOn, fun q => ?_⟩
  rcases q with _ | _ | q
  · refine ⟨M, fun k hk hk1 => ?_⟩
    rw [norm_iteratedFDerivWithin_zero, Nat.cast_zero, sub_zero,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact s2 k hk1
  · refine ⟨M, fun k hk hk1 => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Om hk, norm_iteratedFDeriv_one]
    norm_num
    exact s1 k hk1
  · obtain ⟨B, hB0, hB⟩ := exists_bound_ball hf (q + 2)
    refine ⟨B, fun k hk hk1 => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Om hk]
    exact (hB k hk1).trans (le_mul_rpow_of_nonpos hk hk1 hB0 (by push_cast; linarith))

end Space

lemma contDiff_esq : ContDiff ℝ ∞ fun k : Dir → ℝ => esq k := by
  unfold esq; fun_prop

lemma fderiv_esq_zero : fderiv ℝ (fun k : Dir → ℝ => esq k) 0 = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun k => by simp [esq]; exact Lib.Misc.esq_nonneg k)

lemma isSy_esqR : IsSy 2 fun k : Dir → ℝ => esq k :=
  isSy_two_of_vanish contDiff_esq (by simp [esq]) fderiv_esq_zero

lemma isSy_inv_esqR : IsSy (-2) fun k : Dir → ℝ => (esq k)⁻¹ := by
  have h := isSy_esqR.inv (fun k hk => (Lib.Misc.esq_pos hk.1).ne'.isUnit) ⟨1, fun k hk _ => ?_⟩
  · refine h.congr fun k _ => ?_
    simp [Ring.inverse_eq_inv']
  · have hk0 := norm_pos_of_Om hk
    rw [Ring.inverse_eq_inv', Real.norm_eq_abs, abs_inv, abs_of_pos (Lib.Misc.esq_pos hk.1), one_mul,
      Real.rpow_neg hk0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (Lib.Resolvent.sq_norm_le_esq k)

end YMFlow.M3.Proofs.Kernels
