module

public import Phi44.Proofs.S7.Ref.ComplexDispersion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offset phases in the extension symbol

Paper line 1064. A phase difference costs one power of the alias
radius and a second difference can be estimated with a half power.
-/

open Complex Finset
open scoped BigOperators

namespace Phi44.Proofs

/-- The exponent contributed by an offset in the fine lattice. -/
@[expose] public noncomputable def capacityPhase (b : ℕ) (q : Fin 4 → ℂ) (k v : Site) : ℂ :=
  I * ∑ j, complexAliasMomentum b q k j * (v j : ℤ)

/-- The offset size in the lifted lattice. -/
@[expose] public noncomputable def capacityOffsetSize (v : Site) : ℝ :=
  ∑ j, |(v j : ℝ)|

/-- The phase difference can be bounded linearly or with exponent one half. -/
private theorem capacity_exp_sub_one {w : ℂ} (hw : w.re ≤ 1 / 2) :
    ‖exp w - 1‖ ≤ 3 * ‖w‖ ∧ ‖exp w - 1‖ ≤ 3 * Real.sqrt ‖w‖ := by
  rcases le_total ‖w‖ 1 with h | h
  · have h₁ := Complex.norm_exp_sub_one_le h
    have h₂ : ‖w‖ ≤ Real.sqrt ‖w‖ :=
      Real.le_sqrt_of_sq_le (by nlinarith only [h, norm_nonneg w])
    constructor <;> linarith only [h₁, h₂, norm_nonneg w]
  · have h₁ : ‖exp w - 1‖ ≤ 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp, norm_one]
      have h₂ : Real.exp (1 / 2) ≤ 2 := by
        rw [Real.exp_half]
        exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [Real.exp_one_lt_d9])
      linarith only [(Real.exp_le_exp.mpr hw).trans h₂]
    have h₂ : 1 ≤ Real.sqrt ‖w‖ := Real.one_le_sqrt.mpr h
    constructor <;> linarith only [h₁, h₂, h]

private theorem capacity_phase_re_le {b : ℕ} [NeZero b] {q : Fin 4 → ℂ} {a : ℝ}
    (hq : ∀ j, |(q j).im| ≤ a) (k v : Site) :
    (capacityPhase b q k v).re ≤ a * (capacityOffsetSize v / b) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have he (j : Fin 4) : (complexAliasMomentum b q k j).im = (q j).im / b := by
    unfold complexAliasMomentum
    rw [← ofReal_natCast, div_ofReal_im]
    simp
  rw [capacityPhase, I_mul_re, im_sum, ← sum_neg_distrib]
  calc
    _ ≤ ∑ j, (a / b) * |(v j : ℝ)| := sum_le_sum fun j _ => by
      simp only [mul_im, intCast_re, intCast_im, mul_zero, zero_add]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, he, abs_div, abs_of_pos hb]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hq j) hb.le) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]; change _ = _ * ((∑ j : Fin 4, |(v j : ℝ)|) / b); ring

private theorem capacity_phase_norm_le {b : ℕ} [NeZero b] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hx : ∀ j, |x j| ≤ Real.pi) (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1) (k v : Site) :
    ‖capacityPhase b q k v‖ ≤ 9 * (1 + capacityOffsetSize k) * (capacityOffsetSize v / b) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hp (j : Fin 4) : ‖complexAliasMomentum b q k j‖ ≤ 9 * (1 + capacityOffsetSize k) / b := by
    rw [complexAliasMomentum, norm_div, norm_natCast]
    apply div_le_div_of_nonneg_right _ hb.le
    refine (norm_add_le ..).trans ?_
    have hqj : ‖q j‖ ≤ 5 := (norm_le_norm_sub_add _ (x j : ℂ)).trans (by
      rw [norm_real, Real.norm_eq_abs]
      linarith only [hq j, hx j, Real.pi_le_four])
    have hh : |(k j : ℝ)| ≤ capacityOffsetSize k :=
      single_le_sum (f := fun i => |(k i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)
    rw [norm_mul, norm_intCast, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_le_four]
    nlinarith only [hqj, hh, mul_le_mul_of_nonneg_left hpi (abs_nonneg (k j : ℝ)), abs_nonneg (k j : ℝ)]
  rw [capacityPhase, norm_mul, norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, 9 * (1 + capacityOffsetSize k) / b * |(v j : ℝ)| := sum_le_sum fun j _ => by
      rw [norm_mul, norm_intCast]
      exact mul_le_mul_of_nonneg_right (hp j) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]; change _ = _ * ((∑ j : Fin 4, |(v j : ℝ)|) / b); ring

/-- Offset phases in a bounded window have uniform norm, and their
increments admit both the first-difference and the half-power bound. -/
public theorem capacity_phase_bounds {b : ℕ} [NeZero b] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hx : ∀ j, |x j| ≤ Real.pi) (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) (k : Site) :
    (∀ v, capacityOffsetSize v ≤ 8 * b → ‖exp (capacityPhase b q k v)‖ ≤ 2) ∧
    ∀ v, capacityOffsetSize v ≤ b →
      ‖exp (capacityPhase b q k v) - 1‖ ≤
        27 * (1 + capacityOffsetSize k) * (capacityOffsetSize v / b) ∧
      ‖exp (capacityPhase b q k v) - 1‖ ≤
        9 * Real.sqrt (1 + capacityOffsetSize k) * Real.sqrt (capacityOffsetSize v / b) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have him (j : Fin 4) : |(q j).im| ≤ 1 / 256 := by
    have hh := (abs_im_le_norm (q j - (x j : ℂ))).trans (hq j)
    simpa only [sub_im, ofReal_im, sub_zero] using hh
  have hs (v : Site) (hv : capacityOffsetSize v ≤ 8 * b) : (capacityPhase b q k v).re ≤ 1 / 2 := by
    have hdiv : capacityOffsetSize v / b ≤ 8 :=
      (div_le_iff₀ hb).mpr hv
    exact (capacity_phase_re_le (b := b) him k v).trans (by linarith only [hdiv])
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [norm_exp]
    refine (Real.exp_le_exp.mpr (hs v hv)).trans ?_
    rw [Real.exp_half]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [Real.exp_one_lt_d9])
  · have hv' : capacityOffsetSize v ≤ 8 * b := hv.trans (by linarith only [hb])
    have he := capacity_exp_sub_one (hs v hv')
    have hn := capacity_phase_norm_le (b := b) hx (fun j => (hq j).trans (by norm_num)) k v
    refine ⟨he.1.trans (by linarith only [hn]), he.2.trans ?_⟩
    have h₀ : 0 ≤ 1 + capacityOffsetSize k :=
      add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)
    have h := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) h₀), Real.sqrt_mul (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    linarith only [h]

end Phi44.Proofs
