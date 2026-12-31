module

public import Phi44.Proofs.S12.OneLink.Tile
public import Phi44.Proofs.S12.OneLink.LpTools
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith

/-!
# The growth factor in `L⁸` (paper line 3906, `e.growthint`)

For a measure `μ` on the fine fields with all exponential moments, whose coordinates have sub-Gaussian fluctuations around the
means `m(w) = E[φ(w)]` (`ConditionalLawBounds` (ii)) and whose means are bounded by `1 + C_z ∑_y e^{-c₀|w - by|/b}|φ'(y)|`
(`ConditionalLawBounds` (iii)), `‖e^{|φ(w)|}‖_{L⁸(μ)} ≤ C₀ ∑_z e^{-c₀|w - bz|/b} e^{|φ'(z)|/4}`, when `4C_z ≤ 1` and
`C_z` times the mass of the kernel is at most `1/4` (that is, for `b` large).
The constant `1` is absorbed by the net property of the coarse sites (`oneLink_sum_coarse_le`, `oneLink_exists_near`).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44.Proofs

public theorem oneLink_growth {b N' : ℕ} [NeZero b] [NeZero N'] {μ : Measure (TorusField (b * N'))}
    (φ' : TorusField N') {C c₀ Cz : ℝ} (hc₀ : 0 < c₀) (hCz : 0 ≤ Cz) (h4 : 4 * Cz ≤ 1)
    (hsmall : Cz * (Real.exp (2 * c₀) * coerciveExpMass c₀) ≤ 1 / 4)
    (hexp : ∀ a : ℝ, Integrable (fun φ : TorusField (b * N') => Real.exp (a * ‖φ‖)) μ)
    (hii : ∀ (x : TorusSite (b * N')) (s : ℝ),
      Integrable (fun φ : TorusField (b * N') => Real.exp (s * (φ x - ∫ ψ, ψ x ∂μ))) μ ∧
        ∫ φ, Real.exp (s * (φ x - ∫ ψ, ψ x ∂μ)) ∂μ ≤ Real.exp (C * s ^ 2))
    (hiii : ∀ x : TorusSite (b * N'), |∫ φ, φ x ∂μ| ≤
      1 + Cz * ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |φ' y|)
    (w : TorusSite (b * N')) :
    eLpNorm (fun φ : TorusField (b * N') => Real.exp |φ w|) 8 μ ≤
      ENNReal.ofReal (2 * Real.exp (8 * C) * Real.exp 1 * (Real.exp (2 * c₀) + 1) *
        ∑ z, Real.exp (-(c₀ / b) * torusDist w (scaleSite b z)) * Real.exp (|φ' z| / 4)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  set m := ∫ ψ, ψ w ∂μ with hm
  set q : TorusSite N' → ℝ := fun z => Real.exp (-(c₀ / b) * torusDist w (scaleSite b z)) with hq
  have hq0 : ∀ z, 0 ≤ q z := fun z => Real.exp_nonneg _
  -- the integral of `exp (s φ(w))`
  have hI (s : ℝ) : Integrable (fun φ : TorusField (b * N') => Real.exp (s * φ w)) μ ∧
      ∫ φ, Real.exp (s * φ w) ∂μ ≤ Real.exp (s * m + C * s ^ 2) := by
    have e : (fun φ : TorusField (b * N') => Real.exp (s * φ w)) =
        fun φ => Real.exp (s * m) * Real.exp (s * (φ w - m)) := by
      funext φ; rw [← Real.exp_add]; congr 1; ring
    rw [e]
    refine ⟨(hii w s).1.const_mul _, ?_⟩
    rw [integral_const_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hii w s).2 (Real.exp_nonneg _)
  -- the integrability of the eighth power
  have hmeas : Continuous (fun φ : TorusField (b * N') => Real.exp |φ w|) :=
    Real.continuous_exp.comp ((continuous_apply w).abs)
  have hint : Integrable (fun φ : TorusField (b * N') => Real.exp |φ w| ^ 8) μ := by
    refine (hexp 8).mono' (hmeas.pow 8).aestronglyMeasurable (Filter.Eventually.of_forall fun φ => ?_)
    rw [← Real.exp_nat_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have := norm_le_pi_norm φ w
    rw [Real.norm_eq_abs] at this
    push_cast; nlinarith
  have hbound : ∫ φ, Real.exp |φ w| ^ 8 ∂μ ≤ 2 * Real.exp (8 * |m| + 64 * C) := by
    have h1 : ∀ φ : TorusField (b * N'), Real.exp |φ w| ^ 8 ≤ Real.exp (8 * φ w) + Real.exp ((-8) * φ w) := by
      intro φ
      rw [← Real.exp_nat_mul]
      push_cast
      rcases le_total 0 (φ w) with h | h
      · rw [abs_of_nonneg h]
        have := Real.exp_nonneg ((-8) * φ w)
        have e : (8 : ℝ) * φ w = 8 * φ w := rfl
        linarith
      · rw [abs_of_nonpos h]
        have := Real.exp_nonneg (8 * φ w)
        have e : (8 : ℝ) * -φ w = (-8) * φ w := by ring
        rw [e]; linarith
    calc ∫ φ, Real.exp |φ w| ^ 8 ∂μ ≤ ∫ φ, (Real.exp (8 * φ w) + Real.exp ((-8) * φ w)) ∂μ :=
          integral_mono hint ((hI 8).1.add (hI (-8)).1) h1
      _ = ∫ φ, Real.exp (8 * φ w) ∂μ + ∫ φ, Real.exp ((-8) * φ w) ∂μ := integral_add (hI 8).1 (hI (-8)).1
      _ ≤ Real.exp (8 * m + C * 8 ^ 2) + Real.exp ((-8) * m + C * (-8) ^ 2) := add_le_add (hI 8).2 (hI (-8)).2
      _ ≤ 2 * Real.exp (8 * |m| + 64 * C) := by
          have a1 : Real.exp (8 * m + C * 8 ^ 2) ≤ Real.exp (8 * |m| + 64 * C) :=
            Real.exp_le_exp.mpr (by nlinarith [le_abs_self m])
          have a2 : Real.exp ((-8) * m + C * (-8) ^ 2) ≤ Real.exp (8 * |m| + 64 * C) :=
            Real.exp_le_exp.mpr (by nlinarith [neg_abs_le m, neg_le_abs m])
          linarith
  -- the norm
  set B : ℝ := 2 * Real.exp (8 * C) * Real.exp |m| with hB
  have hB0 : 0 ≤ B := by positivity
  have hnorm : eLpNorm (fun φ : TorusField (b * N') => Real.exp |φ w|) 8 μ ≤ ENNReal.ofReal B := by
    refine oneLink_eLpNorm_eight_le _ hmeas.aestronglyMeasurable (fun _ => Real.exp_nonneg _) hint hB0 ?_
    refine hbound.trans ?_
    have : B ^ 8 = 256 * Real.exp (8 * |m| + 64 * C) := by
      have e1 : Real.exp (8 * C) ^ 8 = Real.exp (64 * C) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : Real.exp |m| ^ 8 = Real.exp (8 * |m|) := by
        rw [← Real.exp_nat_mul]; congr 1
      rw [hB, mul_pow, mul_pow, e1, e2, Real.exp_add]
      ring
    rw [this]
    have := Real.exp_nonneg (8 * |m| + 64 * C)
    linarith
  refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the bound of `exp |m|`
  have hmean : |m| ≤ 1 + ∑ z, Cz * q z * |φ' z| := by
    refine (hiii w).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hq]
    rw [show -c₀ * torusDist w (scaleSite b z) / b = -(c₀ / b) * torusDist w (scaleSite b z) by ring]
    ring
  have hω : ∀ z, 0 ≤ 4 * Cz * q z := fun z => by have := hq0 z; positivity
  have hsum_q : ∑ z, q z ≤ Real.exp (2 * c₀) * coerciveExpMass c₀ := oneLink_sum_coarse_le hc₀ w
  have hω1 : ∑ z, 4 * Cz * q z ≤ 1 := by
    rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hsum_q hCz]
  have hjen := oneLink_exp_jensen (fun z => 4 * Cz * q z) hω hω1 (fun z => |φ' z| / 4)
  have hexpm : Real.exp |m| ≤ Real.exp 1 * (1 + ∑ z, 4 * Cz * q z * Real.exp (|φ' z| / 4)) := by
    calc Real.exp |m| ≤ Real.exp (1 + ∑ z, Cz * q z * |φ' z|) := Real.exp_le_exp.mpr hmean
      _ = Real.exp 1 * Real.exp (∑ z, 4 * Cz * q z * (|φ' z| / 4)) := by
          rw [← Real.exp_add]; congr 1
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hjen (Real.exp_nonneg _)
  -- the net property absorbs `1`
  obtain ⟨z₀, hz₀⟩ := oneLink_exists_near w
  have hone : 1 ≤ Real.exp (2 * c₀) * ∑ z, q z * Real.exp (|φ' z| / 4) := by
    have h1 : Real.exp (-(2 * c₀)) ≤ q z₀ := by
      simp only [hq]
      apply Real.exp_le_exp.mpr
      have : (c₀ / b) * torusDist w (scaleSite b z₀) ≤ (c₀ / b) * (2 * b) :=
        mul_le_mul_of_nonneg_left hz₀ (by positivity)
      have e : (c₀ / b) * (2 * b) = 2 * c₀ := by field_simp
      nlinarith
    have h2 : 1 ≤ Real.exp (|φ' z₀| / 4) := Real.one_le_exp (by positivity)
    have h3 : q z₀ * Real.exp (|φ' z₀| / 4) ≤ ∑ z, q z * Real.exp (|φ' z| / 4) :=
      Finset.single_le_sum (f := fun z => q z * Real.exp (|φ' z| / 4))
        (fun z _ => mul_nonneg (hq0 z) (Real.exp_nonneg _)) (Finset.mem_univ z₀)
    have h4' : Real.exp (-(2 * c₀)) * 1 ≤ q z₀ * Real.exp (|φ' z₀| / 4) :=
      mul_le_mul h1 h2 zero_le_one (hq0 z₀)
    have h5 : Real.exp (2 * c₀) * Real.exp (-(2 * c₀)) = 1 := by rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (2 * c₀) * Real.exp (-(2 * c₀)) * 1 := by rw [h5]; ring
      _ ≤ Real.exp (2 * c₀) * ∑ z, q z * Real.exp (|φ' z| / 4) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (h4'.trans h3) (Real.exp_nonneg _)
  have hrest : ∑ z, 4 * Cz * q z * Real.exp (|φ' z| / 4) ≤ ∑ z, q z * Real.exp (|φ' z| / 4) := by
    refine Finset.sum_le_sum fun z _ => ?_
    have := mul_nonneg (hq0 z) (Real.exp_nonneg (|φ' z| / 4))
    nlinarith
  have hfin : Real.exp |m| ≤ Real.exp 1 * ((Real.exp (2 * c₀) + 1) * ∑ z, q z * Real.exp (|φ' z| / 4)) := by
    refine hexpm.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    have hs0 : 0 ≤ ∑ z, q z * Real.exp (|φ' z| / 4) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hq0 z) (Real.exp_nonneg _)
    nlinarith
  calc B = 2 * Real.exp (8 * C) * Real.exp |m| := rfl
    _ ≤ 2 * Real.exp (8 * C) * (Real.exp 1 * ((Real.exp (2 * c₀) + 1) * ∑ z, q z * Real.exp (|φ' z| / 4))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end Phi44.Proofs
