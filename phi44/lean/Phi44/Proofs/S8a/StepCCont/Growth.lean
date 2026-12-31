module

public import Phi44.Defs.S8a.Growth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Growth of a perturbation from its derivative entries

The bound needed to apply the differentiation formula of Lemma 8.6 (iii).
-/

open Finset Real
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {F : TorusField N → ℝ}

private theorem stepCCont_norm_of_entries {k : ℕ} (H : TorusField N → ℝ)
    (z : TorusField N) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ xs, |derivEntry k H z xs| ≤ D) :
    ‖iteratedFDeriv ℝ k H z‖ ≤ Fintype.card (Fin k → TorusSite N) * D := by
  classical
  let L := iteratedFDeriv ℝ k H z
  apply L.opNorm_le_bound (by positivity)
  intro v
  have he : v = fun i => ∑ x, v i x • Pi.single x (1 : ℝ) :=
    funext fun i => pi_eq_sum_univ' (v i)
  have heval : L v = ∑ xs : Fin k → TorusSite N, (∏ i, v i (xs i)) * derivEntry k H z xs := by
    conv_lhs => rw [he]
    rw [show L (fun i => ∑ x, v i x • Pi.single x (1 : ℝ)) =
        ∑ xs : Fin k → TorusSite N, L (fun i => v i (xs i) • Pi.single (xs i) (1 : ℝ)) from
      L.toMultilinearMap.map_sum (fun i x => v i x • Pi.single x (1 : ℝ))]
    apply sum_congr rfl
    intro xs _
    exact L.map_smul_univ (fun i => v i (xs i)) (fun i => Pi.single (xs i) 1)
  rw [heval, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _xs : Fin k → TorusSite N, D * ∏ i, ‖v i‖ := by
      apply sum_le_sum
      intro xs _
      rw [abs_mul, abs_prod, mul_comm D]
      exact mul_le_mul (Finset.prod_le_prod₀ (ι := Fin k) (s := Finset.univ) (fun _ _ => abs_nonneg _) (fun i _ =>
        (Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (v i) (xs i)))) (h xs) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

private theorem stepCCont_envGrowth_norm {r : ℝ} (hr : 0 ≤ r) {k : ℕ}
    (xs : Fin k → TorusSite N) (z : TorusField N) :
    envGrowth r 1 xs z ≤ (Fintype.card (TorusSite N) : ℝ) ^ 2 * exp ‖z‖ := by
  unfold envGrowth
  calc
    _ ≤ ∑ _x : TorusSite N, ∑ _y : TorusSite N, exp ‖z‖ := by
      apply sum_le_sum
      intro x _
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      simp only [Pi.one_apply, one_mul, ← exp_add]
      apply exp_le_exp.mpr
      have hy : |z y| ≤ ‖z‖ := (Real.norm_eq_abs _).ge.trans (norm_le_pi_norm z y)
      have hd (x y : TorusSite N) : 0 ≤ torusDist x y := Real.sqrt_nonneg _
      have hs : 0 ≤ ∑ i, torusDist x (xs i) := sum_nonneg fun i _ => hd _ _
      linarith only [hy, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hs,
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (hd x y)]
    _ = _ := by simp [pow_two, mul_assoc]

/-- Entrywise exponential envelopes imply the finite-order operator norm
growth required by the conditional differentiation formula. -/
public theorem stepCCont_growth {k : ℕ} {r : ℝ} (hr : 0 ≤ r) (hk : 1 ≤ k)
    (hF : ContDiff ℝ k F)
    (h : ∀ j, 1 ≤ j → j ≤ k → ∃ D ≥ 0, DerivBound r j F D) :
    HasExpGrowthDerivsThrough k F := by
  have hnorm (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      ∃ D ≥ 0, ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ D * exp ‖z‖ := by
    obtain ⟨C, hC, hentry⟩ := h j hj hjk
    refine ⟨Fintype.card (Fin j → TorusSite N) * (C * (Fintype.card (TorusSite N) : ℝ)^2),
      by positivity, fun z => ?_⟩
    have H := stepCCont_norm_of_entries F z
      (D := C * ((Fintype.card (TorusSite N) : ℝ)^2 * exp ‖z‖))
      (by positivity) fun xs =>
        (hentry z xs).trans (mul_le_mul_of_nonneg_left (stepCCont_envGrowth_norm hr xs z) hC)
    exact H.trans_eq (by ring)
  refine ⟨hF, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · obtain ⟨D, hD, h1⟩ := hnorm 1 le_rfl hk
    have hdiff : Differentiable ℝ F := hF.differentiable (by exact_mod_cast (Nat.ne_of_gt hk))
    have hbound (z : TorusField N) : ‖fderiv ℝ F z‖ ≤ D * exp ‖z‖ := by
      simpa only [norm_iteratedFDeriv_one] using h1 z
    refine ⟨‖F 0‖ + D, 2, fun z => ?_⟩
    have hz : z ∈ Metric.closedBall (0 : TorusField N) ‖z‖ := by simp
    have h0 : (0 : TorusField N) ∈ Metric.closedBall 0 ‖z‖ := by simp
    have hL := (convex_closedBall (0 : TorusField N) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hdiff w) (fun w hw => (hbound w).trans <|
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simpa using hw)) hD) h0 hz
    rw [sub_zero] at hL
    rw [norm_iteratedFDeriv_zero]
    have hze : ‖z‖ ≤ exp ‖z‖ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    have he : 1 ≤ exp (2 * ‖z‖) := one_le_exp (by positivity)
    calc
      ‖F z‖ ≤ ‖F z - F 0‖ + ‖F 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (F z - F 0) (F 0)
      _ ≤ D * exp ‖z‖ * ‖z‖ + ‖F 0‖ := add_le_add_left hL _
      _ ≤ D * exp (2 * ‖z‖) + ‖F 0‖ * exp (2 * ‖z‖) := by
        apply add_le_add
        · rw [two_mul, exp_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hze (by positivity)
        · exact le_mul_of_one_le_right (norm_nonneg _) he
      _ = _ := by ring
  · obtain ⟨D, _, hD⟩ := hnorm j hj' hj
    exact ⟨D, 1, fun z => by simpa only [one_mul] using hD z⟩

end Phi44.Proofs
