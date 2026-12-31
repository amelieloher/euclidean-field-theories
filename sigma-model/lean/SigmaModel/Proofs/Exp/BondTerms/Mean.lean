module

public import SigmaModel.Defs.Exp.Step

/-!
# Normalized means in the unassigned energy (L1412–L1416)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open scoped RealInnerProductSpace

private theorem unit_inner {n : ℕ} (e q : Sph n) :
    inner ℝ (e : Amb n) (q : Amb n) = 1 - ‖(q : Amb n) - e‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real (q : Amb n) (e : Amb n)
  rw [show ‖(q : Amb n)‖ = 1 by simp, show ‖(e : Amb n)‖ = 1 by simp,
    real_inner_comm (e : Amb n) (q : Amb n)] at h
  linarith

/-- The difference of a weighted mean and its normalization is quadratic in the
chord radius. The normalized mean itself is within twice that radius of the parent. -/
theorem mean_defect {n : ℕ} {I : Type} (S : Finset I) (w : I → ℝ) (q : Config I n)
    (e : Sph n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hmass : ∑ i ∈ S, w i = 1)
    (hq : ∀ i ∈ S, ‖(q i : Amb n) - e‖ ≤ a) :
    let m := ∑ i ∈ S, w i • (q i : Amb n)
    let h := ‖m‖⁻¹ • m
    ‖m‖ ≤ 1 ∧ 1 - a ^ 2 / 2 ≤ ‖m‖ ∧
      ‖h‖ = 1 ∧ ‖h - (e : Amb n)‖ ≤ 2 * a ∧
      m - h = (‖m‖ - 1) • h := by
  intro m h
  have hn : ‖m‖ ≤ 1 := calc
    _ ≤ ∑ i ∈ S, ‖w i • (q i : Amb n)‖ := norm_sum_le _ _
    _ = ∑ i ∈ S, w i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [norm_smul, abs_of_nonneg (hw i hi)]
    _ = 1 := hmass
  have hdisp : ‖m - (e : Amb n)‖ ≤ a := by
    have he : m - (e : Amb n) = ∑ i ∈ S, w i • ((q i : Amb n) - e) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hmass, one_smul, m]
    rw [he]
    calc
      _ ≤ ∑ i ∈ S, ‖w i • ((q i : Amb n) - e)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, w i * a := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hq i hi) (hw i hi)
      _ = a := by rw [← Finset.sum_mul, hmass, one_mul]
  have hlo : 1 - a ^ 2 / 2 ≤ ‖m‖ := by
    calc
      _ = ∑ i ∈ S, w i * (1 - a ^ 2 / 2) := by rw [← Finset.sum_mul, hmass, one_mul]
      _ ≤ ∑ i ∈ S, w i * inner ℝ (e : Amb n) (q i : Amb n) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
        rw [unit_inner]
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hq i hi) 2]
      _ = inner ℝ (e : Amb n) m := by simp [m, inner_sum, real_inner_smul_right]
      _ ≤ ‖m‖ := by simpa using real_inner_le_norm (e : Amb n) m
  have hp : 0 < ‖m‖ := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hh : ‖h‖ = 1 := by
    simp [h, norm_smul, hp.ne']
  have heq : m = ‖m‖ • h := by simp [h, smul_smul, hp.ne']
  have hdef : m - h = (‖m‖ - 1) • h := by
    rw [sub_smul, one_smul, ← heq]
  have hmh : ‖m - h‖ ≤ a := by
    rw [hdef, norm_smul, hh, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : ‖m‖ - 1 ≤ 0)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  exact ⟨hn, hlo, hh, (norm_sub_le_norm_sub_add_norm_sub h m e).trans
    (by rw [norm_sub_rev h m]; linarith), hdef⟩

end SigmaModel.BondTerms
