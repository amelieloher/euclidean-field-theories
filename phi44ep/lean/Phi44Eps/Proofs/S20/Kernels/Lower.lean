module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Pieces

/-!
# Lemma 20.5: the kernels of the lower bound

The target is `lowerKernels` (`l.lower.kernels`, `paper/phi44eps.tex`, line 8826). The bounds for the single kernels are in `Pieces`; here the exponents are collected. The conditions `ε ≤ 1/5` and `Ξ = ε^{-c_Ξ} ≥ 2` hold
for `ε` below a number that depends only on `c_Ξ` (`exists_valid`).
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs

namespace LowerKernel

private theorem exists_valid {c : ℝ} (hc : 0 < c) : ∃ εstar : ℝ, 0 < εstar ∧ ∀ B : LowerBlock, B.cΞ = c → 0 < B.ε → B.ε < εstar → 0 < B.r₀ → Valid B := by
  refine ⟨min (1 / 5) (2 ^ (-c⁻¹) : ℝ), lt_min (by norm_num) (Real.rpow_pos_of_pos two_pos _), fun B hBc hε hεs hr => ⟨hε, (hεs.trans_le (min_le_left _ _)).le, ?_, hr⟩⟩
  have h1 : B.ε ≤ (2 : ℝ) ^ (-c⁻¹) := (hεs.trans_le (min_le_right _ _)).le
  have h2 : ((2 : ℝ) ^ (-c⁻¹)) ^ (-c) = 2 := by
    rw [← Real.rpow_mul zero_le_two, neg_mul_neg, inv_mul_cancel₀ hc.ne', Real.rpow_one]
  rw [LowerBlock.Ξ, hBc]
  exact h2.symm.le.trans (Real.rpow_le_rpow_of_nonpos hε h1 (by linarith))

private theorem gradAt_le (B : LowerBlock) (v : B.Fld) (x : TorusSite B.N) {K : ℝ} (h : ∀ i, |diffs [i] v x| ≤ K) : B.gradAt v x ≤ 3 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 0)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 (i : Fin 3) : torusDiff i v x ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg K]

private theorem weight_eq {N : ℕ} {r : ℝ} (M : ℕ) (x : TorusSite N) (a : ℝ) : a * r ^ (-3 : ℝ) / (1 + torusNorm x / r) ^ M = a * ((r ^ 3)⁻¹ * (wt r x ^ M)⁻¹) := by
  have h : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    rfl
  rw [h, div_eq_mul_inv, mul_assoc, wt]

/-- Two bounds and a gradient bound together. -/
private theorem collect {Ξ C a b g l R W C₁ C₂ C₃ : ℝ} (hΞ : 2 ≤ Ξ) (hl : 0 < l) (hW : 0 ≤ W) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC : C₁ + C₂ + C₃ + 3 ≤ C)
    (ha : a ≤ Ξ ^ C₁ * W) (hb : b ≤ Ξ ^ C₂ * W) (hg : g ≤ 3 * (Ξ ^ C₃ * R)) (hR : l * R = W) : a + b + l * g ≤ Ξ ^ C * W := by
  have hΞ0 : 0 < Ξ := by linarith
  set D := C₁ + C₂ + C₃ with hD
  have h1 := mul_le_mul_of_nonneg_right (rpow_mono_exp hΞ (show C₁ ≤ D by linarith)) hW
  have h2 := mul_le_mul_of_nonneg_right (rpow_mono_exp hΞ (show C₂ ≤ D by linarith)) hW
  have h3 := mul_le_mul_of_nonneg_right (rpow_mono_exp hΞ (show C₃ ≤ D by linarith)) hW
  have h4 : l * g ≤ 3 * (Ξ ^ C₃ * W) := (mul_le_mul_of_nonneg_left hg hl.le).trans_eq (by rw [← hR]; ring)
  have h5 : 5 * Ξ ^ D ≤ Ξ ^ C := by
    have h6 : Ξ ^ (D + 3) = Ξ ^ D * Ξ ^ 3 := by
      rw [Real.rpow_add hΞ0]
      congr 1
      exact_mod_cast Real.rpow_natCast Ξ 3
    have h7 : (5 : ℝ) ≤ Ξ ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hΞ 3)
    refine le_trans ?_ (h6.symm.le.trans (rpow_mono_exp hΞ hC))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg hΞ0.le _)
  have h8 := mul_le_mul_of_nonneg_right h5 hW
  linarith

private theorem mat_mul (B : LowerBlock) (S T : ℝ → ℝ) : B.mat S * B.mat T = B.mat (S * T) := (torusFunctionalCalculus B.N).1 S T

private theorem mat_congr (B : LowerBlock) {S T : ℝ → ℝ} (h : ∀ X, 0 ≤ X → S X = T X) : B.mat S = B.mat T := by
  rw [LowerBlock.mat, LowerBlock.mat, op_congr B h]

private theorem sum_op (B : LowerBlock) {S : ℝ → ℝ} (h : S 0 = 0) : ∑ x, B.op S x = 0 := (sum_torusLaplaceKernel S).trans h

private theorem wsum_zero {N : ℕ} [NeZero N] (r : ℝ) (f : TorusField N) : wsum r 0 f = ∑ x, |f x| := by simp [wsum]

private theorem main (M j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, Valid B → ∀ s t : ℝ, 0 ≤ s → s ≤ t → 1 ≤ B.len t → B.len 0 ≤ B.N →
    (∀ x, |B.fKer t x| + |B.kKer t x| + B.len t * B.gradAt (B.kKer t) x ≤ B.Ξ ^ C * B.len t ^ (-3 : ℝ) / (1 + torusNorm x / B.len t) ^ M) ∧
    ∑ x, |B.op (B.symF t * B.symU s t) x| * (1 + torusNorm x / B.len s) ^ M ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) ∧
    (∀ x, |B.op (B.symKer s t) x| + |B.op (B.symCov s t) x| + B.len s * B.gradAt (B.op (B.symCov s t)) x ≤
      B.Ξ ^ C * Real.exp (-(j * (t - s))) * B.len s ^ (-3 : ℝ) / (1 + torusNorm x / B.len s) ^ M) ∧
    (∃ q : B.Fld, ∑ x, |q x| ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) ∧ B.mat (B.symKer s t) = B.mat (B.symHeat s) * Matrix.circulant q) ∧
    ∃ q : B.Fld, ∑ x, |q x| ≤ B.Ξ ^ C ∧ B.mat (B.symCov s t) = B.mat (B.symHeat s) * Matrix.circulant q := by
  obtain ⟨C₁, hC₁, h₁⟩ := abs_diffs_ann_le tame_one 0 M
  obtain ⟨C₂, hC₂, h₂⟩ := abs_diffs_ann_le tame_profD 0 M
  obtain ⟨C₃, hC₃, h₃⟩ := abs_diffs_ann_le tame_profD 1 M
  obtain ⟨C₄, hC₄, h₄⟩ := wsum_FU_le M
  obtain ⟨C₅, hC₅, h₅⟩ := abs_ker_le M j
  obtain ⟨C₆, hC₆, h₆⟩ := abs_diffs_cov_le 0 M j
  obtain ⟨C₇, hC₇, h₇⟩ := abs_diffs_cov_le 1 M j
  obtain ⟨C₈, hC₈, h₈⟩ := wsum_FU_le 0
  obtain ⟨C₉, hC₉, h₉⟩ := exists_cov_factor
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉ + 3, by positivity, fun B hB s t hs hst ht h0N => ?_⟩
  have hr := hB.r_pos
  have hlt := B.len_pos hr t
  have hls := B.len_pos hr s
  have htN : B.len t ≤ B.N := (len_anti hr (hs.trans hst)).trans h0N
  have hsN : B.len s ≤ B.N := (len_anti hr hs).trans h0N
  have hΞ := hB.two_le
  have hk : B.kKer t = B.op (ann profD B t) := op_congr B fun X hX => symk_eq hB t hX
  refine ⟨fun x => ?_, ?_, fun x => ?_, ⟨B.op (B.symF t * B.symU s t), ?_, ?_⟩, ?_⟩
  · have hw := wt_pos hlt x
    rw [weight_eq]
    refine collect (R := (B.len t ^ (3 + 1))⁻¹ * (wt (B.len t) x ^ M)⁻¹) hΞ hlt (by positivity) hC₁ hC₂ hC₃ (by linarith) ?_ ?_ ?_ ?_
    · rw [LowerBlock.fKer, symF_eq_ann, ← mul_assoc]
      exact h₁ B hB t ht htN [] rfl x
    · rw [hk, ← mul_assoc]
      exact h₂ B hB t ht htN [] rfl x
    · refine gradAt_le B _ x fun i => ?_
      rw [hk, ← mul_assoc]
      exact h₃ B hB t ht htN [i] rfl x
    · field_simp
  · exact (h₄ B hB s t hst ht hsN).trans (mul_le_mul_of_nonneg_right (rpow_mono_exp hΞ (by linarith)) (Real.exp_pos _).le)
  · have hw := wt_pos hls x
    rw [weight_eq, mul_assoc]
    refine collect (R := Real.exp (-(j * (t - s))) * ((B.len s ^ (3 + 1))⁻¹ * (wt (B.len s) x ^ M)⁻¹)) hΞ hls (by positivity) hC₅ hC₆ hC₇ (by linarith) ?_ ?_ ?_ ?_
    · rw [← mul_assoc, ← mul_assoc]
      exact h₅ B hB s t hst ht hsN x
    · rw [← mul_assoc, ← mul_assoc]
      exact h₆ B hB s t hs hst ht h0N [] rfl x
    · refine gradAt_le B _ x fun i => ?_
      rw [← mul_assoc, ← mul_assoc]
      exact h₇ B hB s t hs hst ht h0N [i] rfl x
    · field_simp
  · rw [← wsum_zero (B.len s)]
    exact (h₈ B hB s t hst ht hsN).trans (mul_le_mul_of_nonneg_right (rpow_mono_exp hΞ (by linarith)) (Real.exp_pos _).le)
  · refine Eq.trans ?_ (mat_mul B (B.symHeat s) (B.symF t * B.symU s t)).symm
    exact mat_congr B fun X _ => by rw [LowerBlock.symKer, Pi.mul_apply, Pi.mul_apply, mul_comm]
  · obtain ⟨Q, hQ, he⟩ := h₉ B hB s t hs hst ht h0N
    rw [wsum_zero] at hQ
    exact ⟨B.op Q, hQ.trans (rpow_mono_exp hΞ (by linarith)), (mat_congr B he).trans (mat_mul B (B.symHeat s) Q).symm⟩

end LowerKernel

open LowerKernel in
/-- **Lemma 20.5, Kernels** (`l.lower.kernels`). -/
theorem lowerKernels : Phi44Eps.LowerKernels.Stmt := by
  intro M j
  obtain ⟨C, hC, h⟩ := main M j
  refine ⟨C, hC, fun c hc => ?_⟩
  obtain ⟨εstar, hεs, hV⟩ := exists_valid hc.1
  refine ⟨εstar, hεs, fun B hBc hε hε' hlast h0N s t hs hst ht => ?_⟩
  have hr : 0 < B.r₀ := pos_of_mul_pos_left (one_pos.trans_le hlast) (Real.exp_pos _).le
  have hB := hV B hBc hε hε' hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h B hB s t hs hst (hlast.trans (len_anti hr ht)) (by rwa [LowerBlock.len_zero])
  refine ⟨h1, h2, h3, h4, h5, ⟨sum_op B (symF_zero B t), sum_op B ?_, sum_op B ?_, sum_op B ?_, sum_op B ?_⟩, fun hlog => ?_⟩
  · rw [LowerBlock.symk, symF_zero, mul_zero]
  · rw [Pi.mul_apply, symF_zero, zero_mul]
  · rw [LowerBlock.symKer, symF_zero, zero_mul, zero_mul]
  · rw [LowerBlock.symCov, symF_zero, mul_zero, zero_mul, zero_mul, zero_mul]
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hlog
    have h6 : B.op (B.symF t * B.symF s) = fun _ => 0 := by
      have h7 : B.op (B.symF t * B.symF s) = B.op fun X => 0 * B.symF t X := op_congr B fun X hX => by
        rw [Pi.mul_apply, symF_mul_eq_zero hB hlog hX, zero_mul]
      rw [h7, op_const_mul]
      exact funext fun x => zero_mul _
    rw [mat_mul, LowerBlock.mat, h6]
    rfl

end Phi44Eps.Proofs
