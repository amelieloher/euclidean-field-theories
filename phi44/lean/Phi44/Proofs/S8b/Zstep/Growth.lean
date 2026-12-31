module

public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8b.Zstep.FieldDerivative

/-! # The finite exponential-growth domain for interpolation (paper lines 1880 and 2221) -/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {r : ℝ}

private theorem zstep_envelope_le_global (hr : 0 ≤ r) {k : ℕ}
    (xs : Fin k → TorusSite N) (φ : TorusField N) :
    envGrowth r 1 xs φ ≤ (Fintype.card (TorusSite N) : ℝ) ^ 2 * Real.exp ‖φ‖ := by
  let n : ℝ := Fintype.card (TorusSite N)
  have he (z u : TorusSite N) : Real.exp (-r * torusDist z u + |φ u|) ≤ Real.exp ‖φ‖ := by
    apply Real.exp_le_exp.mpr
    have hh := norm_le_pi_norm φ u
    rw [Real.norm_eq_abs] at hh
    linarith only [hh, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (show 0 ≤ torusDist z u from Real.sqrt_nonneg _)]
  unfold envGrowth
  calc
    _ ≤ ∑ _ : TorusSite N, n * Real.exp ‖φ‖ := by
      apply Finset.sum_le_sum
      intro z _
      simp only [Pi.one_apply, one_mul]
      have hsum : ∑ u, Real.exp (-r * torusDist z u + |φ u|) ≤ n * Real.exp ‖φ‖ := by
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.univ) (fun u _ => he z u)
      have hz : Real.exp (-r * ∑ i, torusDist z (xs i)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
          (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
      simpa only [one_mul] using mul_le_mul hz hsum
        (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) zero_le_one
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]; ring

private theorem zstep_norm_deriv_le {k : ℕ} {φ : TorusField N} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ xs, |derivEntry k H φ xs| ≤ M) :
    ‖iteratedFDeriv ℝ k H φ‖ ≤ (Fintype.card (Fin k → TorusSite N) : ℝ) * M := by
  classical
  let A := iteratedFDeriv ℝ k H φ
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hb (i : Fin k) : (∑ y : TorusSite N, v i y • Pi.single y (1 : ℝ)) = v i := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hA : A v = ∑ σ : Fin k → TorusSite N, (∏ i, v i (σ i)) * derivEntry k H φ σ := by
    have hh := A.toMultilinearMap.map_sum
      (g := fun (i : Fin k) (y : TorusSite N) => v i y • Pi.single y (1 : ℝ))
    simp_rw [hb] at hh
    exact hh.trans (Finset.sum_congr rfl fun σ _ => A.map_smul_univ _ _)
  rw [hA, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin k → TorusSite N, M * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod, mul_comm M]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun i _ => (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (v i) (σ i))) (h σ)
        (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Entrywise exponential envelopes give the interpolation domain, including
order zero. The constants for this qualitative domain may depend on the torus. -/
public theorem zstep_hasExpGrowthDerivs_of_bounds {k : ℕ} (hk : 1 ≤ k) (hr : 0 < r)
    (hH : ContDiff ℝ k H) (C : ℕ → ℝ) (hC : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ C j)
    (h : ∀ j, 1 ≤ j → j ≤ k → DerivBound r j H (C j)) :
    HasExpGrowthDerivsThrough k H := by
  let n : ℝ := Fintype.card (TorusSite N)
  refine ⟨hH, ?_⟩
  intro j hj
  cases j with
  | zero =>
    let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
    refine ⟨2 * W * C 1 * n ^ 2 + |H 0|, 1, fun φ => ?_⟩
    have hd := zstep_field_entry_from_zero_le (k := 0)
      (hH.of_le (by exact_mod_cast hk)) hr (hC 1 le_rfl hk) (h 1 le_rfl hk) φ Fin.elim0
    simp only [derivEntry, iteratedFDeriv_zero_apply] at hd
    have he := zstep_envelope_le_global hr.le (Fin.elim0 : Fin 0 → TorusSite N) φ
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul]
    have h₁ := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2 * W * C 1 from mul_nonneg (by dsimp [W]; positivity) (hC 1 le_rfl hk))
    have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_exp (norm_nonneg φ)) (abs_nonneg (H 0))
    have h₃ : |H φ| ≤ |H φ - H 0| + |H 0| := by
      simpa only [sub_add_cancel] using abs_add_le (H φ - H 0) (H 0)
    change |H φ - H 0| ≤ 2 * W * C 1 * envGrowth r 1 Fin.elim0 φ at hd
    change 2 * W * C 1 * envGrowth r 1 Fin.elim0 φ ≤ 2 * W * C 1 * (n ^ 2 * Real.exp ‖φ‖) at h₁
    linarith only [h₃, hd, h₁, h₂]
  | succ j =>
    have hp : 1 ≤ j + 1 := by omega
    refine ⟨(Fintype.card (Fin (j + 1) → TorusSite N) : ℝ) * (C (j + 1) * n ^ 2), 1, fun φ => ?_⟩
    have hM : 0 ≤ C (j + 1) * n ^ 2 * Real.exp ‖φ‖ :=
      mul_nonneg (mul_nonneg (hC _ hp hj) (sq_nonneg _)) (Real.exp_nonneg _)
    have hN := zstep_norm_deriv_le hM (fun xs => (h _ hp hj φ xs).trans
      ((mul_le_mul_of_nonneg_left (zstep_envelope_le_global hr.le xs φ) (hC _ hp hj)).trans_eq (by ring)))
    simpa only [one_mul, mul_assoc] using hN

end Phi44.Proofs
