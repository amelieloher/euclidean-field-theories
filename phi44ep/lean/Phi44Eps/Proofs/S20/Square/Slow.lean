module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The truncated coefficient varies slowly

The pointwise estimate before conditioning in line 9014. Since the cutoff is
constant outside `[1,2]`, the derivative is bounded, and the relative variation
of the amplitude yields an absolute bound on the variation of the cutoff.
-/

public section

open MeasureTheory Set Finset

namespace Phi44Eps.Proofs.LowerSquare

private theorem bump_diff : ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, |bump a - bump b| ≤ K * |a - b| := by
  have hC : ContDiff ℝ 1 bump := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hd : Continuous (deriv bump) := hC.continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hd.continuousOn
  have hbd (x : ℝ) : ‖deriv bump x‖ ≤ max K 1 := by
    rcases lt_or_ge x 1 with hx | hx
    · have he : bump =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [gt_mem_nhds hx] with y hy
        exact bump_of_le_one hy.le
      rw [he.deriv_eq, deriv_const, norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
    · rcases le_or_gt x 2 with hx' | hx'
      · exact (hK x ⟨hx, hx'⟩).trans (le_max_left _ _)
      · have he : bump =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [lt_mem_nhds hx'] with y hy
          exact bump_of_two_le hy.le
        rw [he.deriv_eq, deriv_const, norm_zero]
        exact zero_le_one.trans (le_max_right _ _)
  refine ⟨max K 1, one_pos.trans_le (le_max_right _ _), fun a b => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hC.differentiable (by norm_num) x)
    (fun x _ => hbd x) (mem_univ b) (mem_univ a)

private theorem cutoff_diff {K a b d : ℝ} (hK : 0 ≤ K) (hL : ∀ a b : ℝ, |bump a - bump b| ≤ K * |a - b|)
    (hd : 0 ≤ d) (hab : a ≤ b * (1 + d)) (hba : b ≤ a * (1 + d)) :
    |bump a - bump b| ≤ 2 * K * d := by
  by_cases ha : a ≥ 2 ∧ b ≥ 2
  · rw [bump_of_two_le ha.1, bump_of_two_le ha.2, sub_self, abs_zero]
    positivity
  · have hh : |a - b| ≤ 2 * d := by
      rcases le_total a b with hab' | hba'
      · have ha' : a < 2 := by by_contra! h; exact ha ⟨h, le_trans h hab'⟩
        rw [abs_of_nonpos (sub_nonpos.2 hab')]
        nlinarith only [hba, mul_nonneg (sub_nonneg.2 ha'.le) hd]
      · have hb' : b < 2 := by by_contra! h; exact ha ⟨h.trans hba', h⟩
        rw [abs_of_nonneg (sub_nonneg.2 hba')]
        nlinarith only [hab, mul_nonneg (sub_nonneg.2 hb'.le) hd]
    refine (hL a b).trans ?_
    calc
      K * |a - b| ≤ K * (2 * d) := mul_le_mul_of_nonneg_left hh hK
      _ = _ := by ring

variable {B : LowerBlock}

@[expose] noncomputable def trunc (F : B.Fld → ℝ) (k : B.Fld) : B.Fld :=
  fun x => bump (B.ρ (-1) k x / B.Ξ) * B.tilde (-1) F k x

private theorem edge_cutoff {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ a b : ℝ, |bump a - bump b| ≤ K * |a - b|)
    (hr : 0 < B.r₀) (hΞ : 0 < B.Ξ) (k : B.Fld) (i : Fin 3) (x : TorusSite B.N) :
    |bump (B.ρ (-1) k (x + Pi.single i 1) / B.Ξ) - bump (B.ρ (-1) k x / B.Ξ)| ≤ 2 * K / B.r₀ := by
  let r := B.len (-1)
  have hr' : 0 < r := B.len_pos hr _
  have hrle : B.r₀ ≤ r := by
    change B.r₀ ≤ B.r₀ * Real.exp (- -1)
    exact le_mul_of_one_le_right hr.le (Real.one_le_exp (by norm_num))
  let y := x + Pi.single i 1
  have hd : torusNorm (y - x) ≤ 1 := by
    dsimp only [y]
    rw [add_sub_cancel_left]
    exact LowerKernel.torusNorm_single_le i
  have hd' : torusNorm (x - y) ≤ 1 := by
    rw [← ObsSize.torusNorm_neg (y - x), neg_sub] at hd
    exact hd
  have h1 : B.ρ (-1) k y / B.Ξ ≤ B.ρ (-1) k x / B.Ξ * (1 + 1 / B.r₀) := by
    have h := weightMove B.N B.ε r hr' k y x
    change B.ρ (-1) k y ≤ B.ρ (-1) k x * (1 + torusNorm (y - x) / r) at h
    have hρ := MovingWeights.one_le_rho hr (-1) k x
    calc _ ≤ (B.ρ (-1) k x * (1 + torusNorm (y - x) / r)) / B.Ξ := div_le_div_of_nonneg_right h hΞ.le
      _ = B.ρ (-1) k x / B.Ξ * (1 + torusNorm (y - x) / r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div₀ zero_le_one hd hr hrle) _) (by positivity)
  have h2 : B.ρ (-1) k x / B.Ξ ≤ B.ρ (-1) k y / B.Ξ * (1 + 1 / B.r₀) := by
    have h := weightMove B.N B.ε r hr' k x y
    change B.ρ (-1) k x ≤ B.ρ (-1) k y * (1 + torusNorm (x - y) / r) at h
    have hρ := MovingWeights.one_le_rho hr (-1) k y
    calc _ ≤ (B.ρ (-1) k y * (1 + torusNorm (x - y) / r)) / B.Ξ := div_le_div_of_nonneg_right h hΞ.le
      _ = B.ρ (-1) k y / B.Ξ * (1 + torusNorm (x - y) / r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div₀ zero_le_one hd' hr hrle) _) (by positivity)
  exact (cutoff_diff hK hL (by positivity : 0 ≤ 1 / B.r₀) h1 h2).trans_eq (by ring)

/-- The spatial gradient estimate of the truncated field, before taking its
conditional mean. -/
theorem truncated_gradient : ∃ K : ℝ, 0 < K ∧ ∀ (B : LowerBlock), 0 < B.r₀ → 0 < B.Ξ →
    ∀ (F : B.Fld → ℝ) (k : B.Fld),
      B.r₀ ^ 2 * B.sqGrad (trunc F k) ≤
        2 * B.r₀ ^ 2 * B.sqGrad (B.tilde (-1) F k) + K * sqNorm (B.tilde (-1) F k) := by
  obtain ⟨K, hK, hL⟩ := bump_diff
  refine ⟨24 * K ^ 2, by positivity, fun B hr hΞ F k => ?_⟩
  have hpt (i : Fin 3) (x : TorusSite B.N) :
      B.r₀ ^ 2 * torusDiff i (trunc F k) x ^ 2 ≤
      2 * B.r₀ ^ 2 * torusDiff i (B.tilde (-1) F k) x ^ 2 + 8 * K ^ 2 * B.tilde (-1) F k x ^ 2 := by
    let y := x + Pi.single i 1
    let a := bump (B.ρ (-1) k y / B.Ξ)
    let b := bump (B.ρ (-1) k x / B.Ξ)
    let u := B.tilde (-1) F k y
    let v := B.tilde (-1) F k x
    have ha : 0 ≤ a ∧ a ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hb : |a - b| ≤ 2 * K / B.r₀ := edge_cutoff hK.le hL hr hΞ k i x
    have ha2 : a ^ 2 ≤ 1 := by nlinarith only [ha.1, ha.2, sq_nonneg (a - 1)]
    have hb2 : (B.r₀ * (a - b)) ^ 2 ≤ (2 * K) ^ 2 := by
      have h := (mul_le_mul_of_nonneg_left hb hr.le)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne'] at h
      rw [← abs_of_nonneg hr.le, ← abs_mul] at h
      exact (sq_le_sq.mpr (h.trans_eq (abs_of_pos (by positivity : 0 < 2*K)).symm))
    change B.r₀ ^ 2 * (a * u - b * v) ^ 2 ≤ 2 * B.r₀ ^ 2 * (u - v) ^ 2 + 8 * K ^ 2 * v ^ 2
    have hsplit : (B.r₀ * (a * u - b * v)) ^ 2 ≤
        2 * (a * (B.r₀ * (u - v))) ^ 2 + 2 * ((B.r₀ * (a - b)) * v) ^ 2 := by
      nlinarith only [sq_nonneg (a * (B.r₀ * (u - v)) - (B.r₀ * (a - b)) * v)]
    have h1 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (B.r₀ * (u - v)))
    have h2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg v)
    nlinarith only [hsplit, h1, h2]
  simp only [LowerBlock.sqGrad, sqNorm, mul_sum]
  calc _ ≤ ∑ i : Fin 3, ∑ x, (2 * B.r₀ ^ 2 * torusDiff i (B.tilde (-1) F k) x ^ 2 + 8 * K ^ 2 * B.tilde (-1) F k x ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun x _ => hpt i x
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Phi44Eps.Proofs.LowerSquare
