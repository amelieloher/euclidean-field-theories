module

public import Phi44.Defs.S8a.Growth

/-! # Algebra of the field-derivative envelopes -/

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {k : ℕ} {r a c : ℝ} {F G : TorusField N → ℝ}

/-- The field envelope with unit coefficient is nonnegative. -/
public theorem zstep_envGrowth_nonneg (xs : Fin k → TorusSite N) (φ : TorusField N) :
    0 ≤ envGrowth r 1 xs φ := by
  unfold envGrowth
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _))
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- Increasing the coefficient preserves a field-derivative bound. -/
public theorem zstep_jet_mono (hF : DerivBound r k F a) (hac : a ≤ c) :
    DerivBound r k F c :=
  fun φ xs => (hF φ xs).trans (mul_le_mul_of_nonneg_right hac (zstep_envGrowth_nonneg xs φ))

/-- The order-`k` bound for a scalar multiple. -/
public theorem zstep_jet_mul (hF : ContDiff ℝ k F) (h : DerivBound r k F a) (z : ℝ) :
    DerivBound r k (fun φ => z * F φ) (|z| * a) := by
  intro φ xs
  change |iteratedFDeriv ℝ k (z • F) φ _| ≤ _
  rw [iteratedFDeriv_const_smul_apply hF.contDiffAt,
    smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h φ xs) (abs_nonneg _)

/-- The order-`k` bound for a sum. -/
public theorem zstep_jet_add (hF : ContDiff ℝ k F) (hG : ContDiff ℝ k G)
    (h₁ : DerivBound r k F a) (h₂ : DerivBound r k G c) :
    DerivBound r k (fun φ => F φ + G φ) (a + c) := by
  intro φ xs
  unfold derivEntry
  rw [fun_iteratedFDeriv_add_apply hF.contDiffAt hG.contDiffAt, add_apply,
    add_mul]
  exact (abs_add_le ..).trans (add_le_add (h₁ φ xs) (h₂ φ xs))

/-- The order-`k` bound for a difference. -/
public theorem zstep_jet_sub (hF : ContDiff ℝ k F) (hG : ContDiff ℝ k G)
    (h₁ : DerivBound r k F a) (h₂ : DerivBound r k G c) :
    DerivBound r k (fun φ => F φ - G φ) (a + c) := by
  intro φ xs
  unfold derivEntry
  rw [fun_iteratedFDeriv_sub_apply hF.contDiffAt hG.contDiffAt, sub_apply,
    add_mul]
  exact (abs_sub ..).trans (add_le_add (h₁ φ xs) (h₂ φ xs))

/-- The same coefficient serves at every smaller spatial rate. -/
public theorem zstep_jet_rate {s : ℝ} (h : DerivBound r k F a) (hs : s ≤ r) (ha : 0 ≤ a) :
    DerivBound s k F a := by
  intro φ xs
  refine (h φ xs).trans (mul_le_mul_of_nonneg_left ?_ ha)
  unfold envGrowth
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Pi.one_apply, one_mul]
  refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (Real.exp_nonneg _)
  · apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  · refine Finset.sum_le_sum fun u _ => ?_
    apply Real.exp_le_exp.mpr
    rw [add_le_add_iff_right, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)

end Phi44.Proofs
