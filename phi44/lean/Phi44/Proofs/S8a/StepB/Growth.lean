module

public import Phi44.Defs.S8a.Growth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential growth from the eighth derivative in the step window -/

open Matrix

namespace Phi44.Proofs.StepB

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {k : ℕ}

private theorem stepB_multilinear_norm {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => TorusField N) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ xs : Fin n → TorusSite N, ‖T (fun i => Pi.single (xs i) 1)‖ ≤ B) :
    ‖T‖ ≤ (Fintype.card (Fin n → TorusSite N) : ℝ) * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv (i : Fin n) : v i = ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ) := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [show v = fun i => ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ) from funext hv]
  change ‖T.toMultilinearMap (fun i => ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ))‖ ≤ _
  rw [T.toMultilinearMap.map_sum]
  calc
    _ ≤ ∑ xs : Fin n → TorusSite N, ‖T (fun i => v i (xs i) • Pi.single (xs i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → TorusSite N, B * ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun xs _ => ?_
      rw [T.map_smul_univ, norm_smul]
      have hp : ‖∏ i, v i (xs i)‖ ≤ ∏ i, ‖v i‖ := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (v i) (xs i))
      exact (mul_le_mul hp (hT xs) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- An exponential bound on each derivative entry gives an exponential
bound on the multilinear operator norm. -/
private theorem stepB_derivBound_norm {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A)
    (h : DerivBound r k H A) (φ : TorusField N) :
    ‖iteratedFDeriv ℝ k H φ‖ ≤
      ((Fintype.card (Fin k → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2) *
        Real.exp ‖φ‖ := by
  let c : ℝ := Fintype.card (TorusSite N)
  have he (xs : Fin k → TorusSite N) : envGrowth r 1 xs φ ≤ c^2 * Real.exp ‖φ‖ := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    have hn (z u : TorusSite N) :
        Real.exp (-r * torusDist z u + |φ u|) ≤ Real.exp ‖φ‖ := by
      apply Real.exp_le_exp.mpr
      refine (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (Real.sqrt_nonneg _))).trans ?_
      exact (Real.norm_eq_abs (φ u)) ▸ norm_le_pi_norm φ u
    calc
      _ ≤ ∑ _ : TorusSite N, 1 * ∑ _ : TorusSite N, Real.exp ‖φ‖ := by
        refine Finset.sum_le_sum fun z _ => ?_
        exact mul_le_mul
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)))
          (Finset.sum_le_sum fun u _ => hn z u)
          (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) zero_le_one
      _ = _ := by simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, pow_two, mul_assoc]
  refine (stepB_multilinear_norm (iteratedFDeriv ℝ k H φ) (B := A * (c^2 * Real.exp ‖φ‖)) (by positivity) fun xs => ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs, derivEntry] using
      (h φ xs).trans (mul_le_mul_of_nonneg_left (he xs) hA)
  · dsimp [c]
    ring


private theorem descend_growth {n : ℕ} (hH : ContDiff ℝ (n + 1 : ℕ) H)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (h : ∀ φ, ‖iteratedFDeriv ℝ (n + 1) H φ‖ ≤ C * Real.exp (a * ‖φ‖)) :
    ∃ B ≥ 0, ∀ φ, ‖iteratedFDeriv ℝ n H φ‖ ≤ B * Real.exp ((a + 1) * ‖φ‖) := by
  let G := iteratedFDeriv ℝ n H
  refine ⟨‖G 0‖ + C, by positivity, fun φ => ?_⟩
  have hd : Differentiable ℝ G := hH.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have hL := (convex_closedBall (0 : TorusField N) ‖φ‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (C := C * Real.exp (a * ‖φ‖))
    (fun z hz => by
      have hz' : ‖z‖ ≤ ‖φ‖ := by simpa using hz
      change ‖fderiv ℝ (iteratedFDeriv ℝ n H) z‖ ≤ _
      rw [norm_fderiv_iteratedFDeriv]
      exact (h z).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz' ha)) hC))
    (by simp : (0 : TorusField N) ∈ Metric.closedBall 0 ‖φ‖)
    (by simp : φ ∈ Metric.closedBall 0 ‖φ‖)
  rw [sub_zero] at hL
  have he : ‖φ‖ ≤ Real.exp ‖φ‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hE : 1 ≤ Real.exp ((a + 1) * ‖φ‖) := Real.one_le_exp (by positivity)
  change ‖G φ‖ ≤ _
  calc
    ‖G φ‖ ≤ ‖G φ - G 0‖ + ‖G 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (G φ - G 0) (G 0)
    _ ≤ C * Real.exp (a * ‖φ‖) * ‖φ‖ + ‖G 0‖ := add_le_add_left hL _
    _ ≤ (‖G 0‖ + C) * Real.exp ((a + 1) * ‖φ‖) := by
      rw [add_mul, add_comm (‖G 0‖ * _)]
      refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) hE)
      rw [add_mul, Real.exp_add, one_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem growth_from_top (n : ℕ) (hH : ContDiff ℝ n H)
    (h : ∃ C ≥ 0, ∃ a ≥ 0, ∀ φ, ‖iteratedFDeriv ℝ n H φ‖ ≤ C * Real.exp (a * ‖φ‖)) :
    HasExpGrowthDerivsThrough n H := by
  induction n with
  | zero =>
    obtain ⟨C, _, a, _, hh⟩ := h
    exact ⟨hH, fun j hj => by
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact ⟨C, a, hh⟩⟩
  | succ n ih =>
    obtain ⟨C, hC, a, ha, hh⟩ := h
    obtain ⟨B, hB, htop⟩ := descend_growth hH hC ha hh
    have hg := ih (hH.of_le (by exact_mod_cast Nat.le_succ n))
      ⟨B, hB, a + 1, by positivity, htop⟩
    refine ⟨hH, fun j hj => ?_⟩
    rcases hj.lt_or_eq with hj' | rfl
    · exact hg.2 j (Nat.le_of_lt_succ hj')
    · exact ⟨C, a, hh⟩

public theorem growth_through_of_top {n : ℕ} {ρ D : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hH : ContDiff ℝ n H) (hHn : DerivBound ρ n H D) : HasExpGrowthDerivsThrough n H :=
  growth_from_top n hH ⟨(Fintype.card (Fin n → TorusSite N) : ℝ) * D * (Fintype.card (TorusSite N) : ℝ)^2,
    by positivity, 1, by norm_num, fun φ => by
    simpa only [one_mul] using stepB_derivBound_norm hρ hD hHn φ⟩

end Phi44.Proofs.StepB
