module

public import Phi44.Proofs.S7b.Shift.CoarseMoment
public import Phi44.Proofs.S7b.Shift.Moments
import Phi44.Proofs.S7b.Shift.Mean

/-! Conditional moment bounds for the old difference, from Proposition 7.9(ii–iii). -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n] {μ : Measure (TorusField (b * n))}

/-- The norms needed for the fluctuation and the growing envelope have a
common coefficient, fixed before the choice of block width. -/
theorem shift_link_moments {a C β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hsmall : β * (Real.exp (4 * a) * coerciveExpMass (a / 2)) ≤ 1 / 4)
    (zbar : TorusField (b * n)) (z' : TorusField n)
    (hmean : ∀ x, |zbar x| ≤ C + β * ∑ y, shiftKernel (a / b) x (scaleSite b y) * |z' y|)
    (hmgf : ∀ (x : TorusSite (b * n)) (s : ℝ),
      Integrable (fun z => Real.exp (s * (z x - zbar x))) μ ∧
        (∫ z, Real.exp (s * (z x - zbar x)) ∂μ) ≤ Real.exp (C * s ^ 2)) :
    let M := max ((2 * Real.exp (C * 2 ^ 2)) ^ ((2 : ℝ)⁻¹))
      ((2 * Real.exp (C * 4 ^ 2)) ^ ((4 : ℝ)⁻¹)) * Real.exp (C + 4 * a)
    let U := fun x => M * ∑ y, shiftKernel (a / b) x (scaleSite b y) * Real.exp (|z' y| / 4)
    (∀ x, 0 ≤ U x) ∧
    (∀ x, Integrable (fun z => Real.exp |z x|) μ ∧
      (∫ z, Real.exp |z x| ∂μ) ≤ (2 * Real.exp C) * Real.exp |zbar x|) ∧
    (∀ x, MemLp (fun z => Real.exp |z x|) 2 μ ∧
      lpNorm (fun z => Real.exp |z x|) 2 μ ≤ U x) ∧
    (∀ x, MemLp (fun z => z x) 4 μ ∧ lpNorm (fun z => z x) 4 μ ≤ U x) ∧
    ∀ x u, U x * U u ≤ (M ^ 2 * (Real.exp (4 * a) * coerciveExpMass (a / 2))) *
      ((∑ h, shiftKernel (a / b) x (scaleSite b h) * Real.exp |z' h|) +
       (∑ h, shiftKernel (a / b) u (scaleSite b h) * Real.exp |z' h|)) := by
  let d (p : ℝ) := (2 * Real.exp (C * p ^ 2)) ^ p⁻¹
  let M := max (d 2) (d 4) * Real.exp (C + 4 * a)
  let V := fun x => ∑ y, shiftKernel (a / b) x (scaleSite b y) * Real.exp (|z' y| / 4)
  have hnon (p) : 0 ≤ d p := by unfold d; positivity
  have hM : 0 ≤ M := mul_nonneg ((hnon 2).trans (le_max_left _ _)) (Real.exp_nonneg _)
  have hV (x) : 0 ≤ V x := by unfold V shiftKernel; positivity
  have hj (x) : Real.exp |zbar x| ≤ Real.exp (C + 4 * a) * V x := by
    simpa only [V, one_div_mul_eq_div] using shift_coarse_exp_mean ha hβ hsmall x z' (zbar x) (hmean x)
  have hsigned (x : TorusSite (b * n)) (p : ℝ) (hp : 0 < p) :=
    shift_exp_lp (continuous_apply x).aestronglyMeasurable hp
      (hmgf x p).1 (by simpa only [neg_mul] using (hmgf x (-p)).1) (hmgf x p).2
      (by simpa only [neg_mul, neg_sq] using (hmgf x (-p)).2)
  have hbound {p : ℝ} (hp : d p ≤ max (d 2) (d 4)) (x) : d p * Real.exp |zbar x| ≤ M * V x := by
    apply (mul_le_mul_of_nonneg_left (hj x) (hnon p)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) (hV x)
  refine ⟨fun x => mul_nonneg hM (hV x), ?_, ?_, ?_, ?_⟩
  · intro x
    exact shift_absolute_exp_mean zbar x
      (by simpa only [one_mul] using (hmgf x 1).1)
      (by simpa only [neg_mul, one_mul] using (hmgf x (-1)).1)
      (by simpa only [one_mul, one_pow, mul_one] using (hmgf x 1).2)
      (by simpa only [neg_mul, one_mul, neg_sq, one_pow, mul_one] using (hmgf x (-1)).2)
  · intro x
    have hh := hsigned x 2 (by norm_num)
    simpa only [ENNReal.ofReal_ofNat] using
      And.intro hh.1 (hh.2.2.1.trans (hbound (le_max_left (d 2) (d 4)) x))
  · intro x
    have hh := hsigned x 4 (by norm_num)
    simpa only [ENNReal.ofReal_ofNat] using
      And.intro hh.2.1 (hh.2.2.2.trans (hbound (le_max_right (d 2) (d 4)) x))
  · intro x u
    change (M * V x) * (M * V u) ≤ _
    rw [show (M * V x) * (M * V u) = M ^ 2 * (V x * V u) by ring]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (shift_coarse_exp_product ha x u z') (sq_nonneg M)

end Phi44.Proofs
