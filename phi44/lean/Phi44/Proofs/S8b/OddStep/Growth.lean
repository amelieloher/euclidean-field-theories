module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S8a.Growth
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Exponential growth and real components of smooth odd observables. -/

namespace Phi44.Proofs.OddStep

open scoped ContDiff

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {k : ℕ}

private theorem multilinear_norm {n : ℕ}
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
private theorem derivBound_norm {r A a : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (h : ∀ φ (xs : Fin k → TorusSite N),
      |derivEntry k H φ xs| ≤ A * envGrowth r 1 xs (a • φ)) (φ : TorusField N) :
    ‖iteratedFDeriv ℝ k H φ‖ ≤
      ((Fintype.card (Fin k → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2) *
        Real.exp (a * ‖φ‖) := by
  let c : ℝ := Fintype.card (TorusSite N)
  have he (xs : Fin k → TorusSite N) : envGrowth r 1 xs (a • φ) ≤ c^2 * Real.exp (a * ‖φ‖) := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    have hn (z u : TorusSite N) :
        Real.exp (-r * torusDist z u + |(a • φ) u|) ≤ Real.exp (a * ‖φ‖) := by
      apply Real.exp_le_exp.mpr
      refine (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (Real.sqrt_nonneg _))).trans ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (φ u)) ▸ norm_le_pi_norm φ u) ha
    calc
      _ ≤ ∑ _ : TorusSite N, 1 * ∑ _ : TorusSite N, Real.exp (a * ‖φ‖) := by
        refine Finset.sum_le_sum fun z _ => ?_
        exact mul_le_mul
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)))
          (Finset.sum_le_sum fun u _ => hn z u)
          (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) zero_le_one
      _ = _ := by simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, pow_two, mul_assoc]
  refine (multilinear_norm (iteratedFDeriv ℝ k H φ) (B := A * (c^2 * Real.exp (a * ‖φ‖))) (by positivity) fun xs => ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs, derivEntry] using
      (h φ xs).trans (mul_le_mul_of_nonneg_left (he xs) hA)
  · dsimp [c]
    ring

public theorem exp_growth_from_entry {r A a : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hH : Differentiable ℝ H)
    (h : ∀ φ (xs : Fin 1 → TorusSite N), |derivEntry 1 H φ xs| ≤ A * envGrowth r 1 xs (a • φ)) :
    HasExpGrowth H := by
  let B : ℝ := (Fintype.card (Fin 1 → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨hH.continuous, ‖H 0‖ + B, a + 1, fun φ => ?_⟩
  have hnorm (x : TorusField N) : ‖fderiv ℝ H x‖ ≤ B * Real.exp (a * ‖x‖) := by
    rw [← norm_iteratedFDeriv_one H]
    exact derivBound_norm hr hA ha h x
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => H (s • φ)) (fderiv ℝ H (t • φ) φ) t := by
    have hu : HasDerivAt (fun s : ℝ => s • φ) φ t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const φ
    exact (hH (t • φ)).hasFDerivAt.comp_hasDerivAt t hu
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖fderiv ℝ H (t • φ) φ‖ ≤ B * Real.exp (a * ‖φ‖) * ‖φ‖ := by
    refine ((fderiv ℝ H (t • φ)).le_opNorm φ).trans (mul_le_mul_of_nonneg_right
      ((hnorm _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)) (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) ha
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (hd t).hasDerivWithinAt) hb
  simp only [one_smul, zero_smul] at hdiff
  have hex : ‖φ‖ ≤ Real.exp ‖φ‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [← Real.norm_eq_abs]
  calc
    ‖H φ‖ ≤ ‖H φ - H 0‖ + ‖H 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (H φ - H 0) (H 0)
    _ ≤ B * Real.exp (a * ‖φ‖) * Real.exp ‖φ‖ + ‖H 0‖ :=
      add_le_add_left (hdiff.trans (mul_le_mul_of_nonneg_left hex (by positivity))) _
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add, add_mul, add_mul, one_mul, add_comm (‖H 0‖ * _)]
      exact add_le_add_right (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (by positivity))) _


public theorem exp_growth_through_three {r a A : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hA : 0 ≤ A) (hH : ContDiff ℝ ∞ H)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ φ (xs : Fin k → TorusSite N),
      |derivEntry k H φ xs| ≤ A * envGrowth r 1 xs (a • φ)) :
    HasExpGrowthDerivsThrough 3 H := by
  refine ⟨hH.of_le (by simp), fun k hk => ?_⟩
  by_cases hz : k = 0
  · subst k
    obtain ⟨_, C, a', hb⟩ := exp_growth_from_entry hr hA ha (hH.differentiable (by simp))
      (h 1 le_rfl (by decide))
    refine ⟨C, a', fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    simpa only [Real.norm_eq_abs] using hb x
  · exact ⟨_, a, derivBound_norm hr hA ha (h k (Nat.pos_of_ne_zero hz) hk)⟩

public theorem component_entry {F : TorusField N → ℂ} (hF : ContDiff ℝ ∞ F)
    (L : ℂ →L[ℝ] ℝ) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (L ∘ F) φ xs = L (derivEntryC k F φ xs) := by
  unfold derivEntry derivEntryC
  rw [L.iteratedFDeriv_comp_left (hF.of_le (show (k : ℕ∞ω) ≤ ∞ by simp)).contDiffAt le_rfl]
  rfl

end Phi44.Proofs.OddStep
