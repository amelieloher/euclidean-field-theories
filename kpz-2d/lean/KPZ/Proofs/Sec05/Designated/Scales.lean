module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Kernel.Coupling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic factors on geometric scales

The ratio from Step 3 of the proof of Proposition 5.10 is bounded by the logarithm of
the ratio of radii. The geometric scales implement the summation in that step.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Designated

/-- Kernel factor with the inner cutoff inherited from `gammaFactor`. -/
@[expose] public noncomputable def factor (η : Mollifier) (d v r s : ℝ) : ℝ :=
  gammaFactor η d v (min s r) / gammaFactor η d v r

public theorem measurable_factor (η : Mollifier) (d v r : ℝ) :
    Measurable (factor η d v r) := by
  unfold factor gammaFactor
  fun_prop

public theorem factor_nonneg {η : Mollifier} {u₀ d v r : ℝ}
    (hw : WeakCoupling η u₀ d v) (hr : r ≤ 1) (s : ℝ) :
    0 ≤ factor η d v r s :=
  div_nonneg (zero_le_one.trans (KPZ.one_le_gammaFactor hw ((min_le_right _ _).trans hr)))
    (zero_le_one.trans (KPZ.one_le_gammaFactor hw hr))

/-- The clamped ratio weighs distances below the running radius. -/
public theorem factor_le_log {η : Mollifier} {d v r s : ℝ}
    (hw : WeakCoupling η (2 * Real.pi) d v) (hdr : d ≤ r) (hr : r ≤ 1) :
    factor η d v r s ≤ 1 + Real.log (r / max (min s r) d) := by
  let c := referenceCoupling η d v / (2 * Real.pi)
  let a := max (min s r) d
  let g := gammaFactor η d v r
  have ha : 0 < a := hw.d_pos.trans_le (le_max_right _ _)
  have har : a ≤ r := max_le (min_le_right _ _) hdr
  have hr₀ := ha.trans_le har
  have hg : 1 ≤ g := KPZ.one_le_gammaFactor hw hr
  have hg₀ := zero_lt_one.trans_le hg
  have hc : c ≤ 1 := (div_le_one₀ (by positivity)).2 hw.coupling_le
  have he : gammaFactor η d v (min s r) = g + c * Real.log (r / a) := by
    dsimp only [g, c, a, gammaFactor]
    rw [max_eq_left hdr, Real.log_div hr₀.ne' ha.ne', one_div, one_div, Real.log_inv, Real.log_inv]
    ring
  have hl : 0 ≤ Real.log (r / a) := Real.log_nonneg ((one_le_div₀ ha).2 har)
  unfold factor
  rw [he, div_le_iff₀ hg₀]
  nlinarith only [mul_le_mul_of_nonneg_right (hc.trans hg) hl]

/-- At scales above the cutoff the volume factor absorbs the increase
in the coupling ratio with one power to spare. -/
public theorem area_gamma_le {η : Mollifier} {d v r h : ℝ}
    (hw : WeakCoupling η (2 * Real.pi) d v) (hdh : d ≤ h) (hhr : h ≤ r) (hr : r ≤ 1) :
    h ^ 2 * gammaFactor η d v h ≤ (h / r) * (r ^ 2 * gammaFactor η d v r) := by
  have hh := hw.d_pos.trans_le hdh
  have hr₀ := hh.trans_le hhr
  have hlog := factor_le_log (s := h) hw (hdh.trans hhr) hr
  simp only [factor, min_eq_left hhr, max_eq_left hdh] at hlog
  have hγ := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr)
  have hquot : gammaFactor η d v h / gammaFactor η d v r ≤ r / h :=
    hlog.trans (by
      have hb := Real.log_le_sub_one_of_pos (div_pos hr₀ hh)
      linarith only [hb])
  have hle := (div_le_iff₀ hγ).1 hquot
  calc
    _ ≤ h ^ 2 * (r / h * gammaFactor η d v r) :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = _ := by field_simp [hh.ne', hr₀.ne']

/-- The scale of the (j)-th dyadic contact event. -/
@[expose] public noncomputable def dyadic (r : ℝ) (j : ℕ) : ℝ :=
  r * (1 / 2 : ℝ) ^ j

public theorem dyadic_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < dyadic r j := by
  unfold dyadic
  positivity

public theorem dyadic_le {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : dyadic r j ≤ r :=
  mul_le_of_le_one_right hr (pow_le_one₀ (by norm_num) (by norm_num))

/-- Upper bound for an endpoint factor on a dyadic shell. -/
public theorem factor_le_shell {η : Mollifier} {d v r s : ℝ} {j : ℕ}
    (hw : WeakCoupling η (2 * Real.pi) d v) (hdr : d ≤ r) (hr : r ≤ 1)
    (hj : dyadic r (j + 1) ≤ max (min s r) d) :
    factor η d v r s ≤ 2 + j := by
  have hr₀ := hw.d_pos.trans_le hdr
  have hpos := dyadic_pos hr₀ (j + 1)
  have hlog := factor_le_log (s := s) hw hdr hr
  have hre : r / dyadic r (j + 1) = (2 : ℝ) ^ (j + 1) := by
    unfold dyadic
    rw [← div_div, div_self hr₀.ne', one_div, ← inv_pow]
    norm_num
  have hh : Real.log (r / max (min s r) d) ≤ Real.log ((2 : ℝ) ^ (j + 1)) := by
    rw [← hre]
    apply Real.log_le_log (div_pos hr₀ (hpos.trans_le hj))
    exact div_le_div_of_nonneg_left hr₀.le hpos hj
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hh
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith only [hlog, hh, mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith)
    (show 0 ≤ (j : ℝ) + 1 by positivity)]

/-- A positive clamped distance belongs to one of the shells. -/
public theorem exists_dyadic_shell {r a : ℝ} (ha : 0 < a) (har : a ≤ r) :
    ∃ j : ℕ, dyadic r (j + 1) < a ∧ a ≤ dyadic r j := by
  have hr := ha.trans_le har
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos ha hr) (by norm_num : (1 / 2 : ℝ) < 1)
  have he : ∃ k : ℕ, dyadic r k < a :=
    ⟨k, by simpa only [dyadic, mul_comm r] using (lt_div_iff₀ hr).mp hk⟩
  generalize heq : Nat.find he = m
  have hm : dyadic r m < a := heq ▸ Nat.find_spec he
  cases m with
  | zero => exact (hm.not_ge (by simpa [dyadic] using har)).elim
  | succ j =>
    exact ⟨j, hm, le_of_not_gt (Nat.find_min he (heq ▸ Nat.lt_succ_self j))⟩

end KPZ.Designated
