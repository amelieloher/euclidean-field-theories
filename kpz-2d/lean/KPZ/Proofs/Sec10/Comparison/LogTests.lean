module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The logarithm and the smooth positive-part test

The shifted logarithm is written as `log (exp (p + u) + z) - u`, equal
to the expression in the proof of Lemma 10.1 on positive arguments.
-/

open Set

namespace KPZ.PeriodicComparison

public theorem log_test :
    ContDiffOn ℝ 2 Real.log (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) Real.log ∧
      ∀ z > 0, |Real.log z| + z * |deriv Real.log z| +
        z ^ 2 * |deriv (deriv Real.log) z| ≤ 2 * (1 + z + |Real.log z|) := by
  refine ⟨Real.contDiffOn_log.mono (fun x hx => hx.ne'), strictConcaveOn_log_Ioi.concaveOn, ?_⟩
  intro z hz
  have h₁ : deriv Real.log = fun x => x⁻¹ := funext Real.deriv_log
  have h₂ : deriv (deriv Real.log) z = -(z ^ 2)⁻¹ := by
    rw [h₁]
    simpa only [one_div] using (hasDerivAt_inv hz.ne').deriv
  rw [h₂, h₁, abs_neg, abs_of_nonneg (show 0 ≤ (z ^ 2)⁻¹ from inv_nonneg.mpr (sq_nonneg _)),
    abs_of_nonneg (inv_nonneg.mpr hz.le), mul_inv_cancel₀ hz.ne',
    mul_inv_cancel₀ (pow_ne_zero _ hz.ne')]
  linarith only [hz.le, abs_nonneg (Real.log z)]

/-- Shifted logarithm giving a smooth concave test after taking the power `p`. -/
@[expose] public noncomputable def softLog (p u z : ℝ) : ℝ :=
  Real.log (Real.exp (p + u) + z) - u

public theorem softLog_bounds {p : ℝ} (hp : 1 ≤ p) (u : ℝ) {z : ℝ} (hz : 0 < z) :
    max (Real.log z - u) 0 ≤ softLog p u z ∧
    softLog p u z ≤ max (Real.log z - u) 0 + (p + 1) := by
  let a := Real.exp (p + u)
  have ha : 0 < a := Real.exp_pos _
  have hlog_a : Real.log a = p + u := Real.log_exp _
  have hpz : p ≤ softLog p u z := by
    have hh := Real.log_le_log ha (le_add_of_nonneg_right hz.le)
    rw [hlog_a] at hh
    change p ≤ Real.log (a + z) - u
    linarith
  constructor
  · have hh := Real.log_le_log hz (le_add_of_nonneg_left ha.le)
    exact max_le (sub_le_sub_right hh _) (zero_le_one.trans (hp.trans hpz))
  · have hmax : 0 < max a z := ha.trans_le (le_max_left _ _)
    have hsum : a + z ≤ 2 * max a z := by
      linarith only [le_max_left a z, le_max_right a z]
    have h := Real.log_le_log (add_pos ha hz) hsum
    rw [Real.log_mul (by norm_num) hmax.ne'] at h
    have h2 : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
    have hm : Real.log (max a z) ≤ p + u + max (Real.log z - u) 0 := by
      by_cases h' : a ≤ z
      · rw [max_eq_right h']
        linarith only [le_max_left (Real.log z - u) 0, hp]
      · rw [max_eq_left (le_of_not_ge h'), hlog_a]
        linarith only [le_max_right (Real.log z - u) 0]
    change Real.log (a + z) - u ≤ _
    linarith

public theorem softLog_power_test {p : ℝ} (hp : 1 ≤ p) (u : ℝ) :
    let φ := fun z => softLog p u z ^ p
    ∃ C : ℝ, ContDiffOn ℝ 2 φ (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) φ ∧
      ∀ z > 0, |φ z| + z * |deriv φ z| + z ^ 2 * |deriv (deriv φ) z| ≤
        C * (1 + z + |Real.log z|) := by
  let a := Real.exp (p + u)
  let L := softLog p u
  let φ (z : ℝ) := L z ^ p
  let D (z : ℝ) := p * L z ^ (p - 1) * (a + z)⁻¹
  let H (z : ℝ) := p * L z ^ (p - 2) * (a + z)⁻¹ ^ 2 * (p - 1 - L z)
  have hP : 0 < p := zero_lt_one.trans_le hp
  have ha : 0 < a := Real.exp_pos _
  have hbase (z : ℝ) (hz : 0 < z) : 0 < a + z := add_pos ha hz
  have hL (z : ℝ) (hz : 0 < z) : p ≤ L z := by
    have hh := Real.log_le_log ha (le_add_of_nonneg_right hz.le)
    rw [show Real.log a = p + u from Real.log_exp _] at hh
    change p ≤ Real.log (a + z) - u
    linarith
  have hLp (z : ℝ) (hz : 0 < z) : 0 < L z := hP.trans_le (hL z hz)
  have hLd (z : ℝ) (hz : 0 < z) : HasDerivAt L (a + z)⁻¹ z := by
    change HasDerivAt (fun y => Real.log (a + y) - u) _ z
    simpa only [mul_one, id_eq, Function.comp_apply] using
      (((Real.hasDerivAt_log (hbase z hz).ne').comp z
        ((hasDerivAt_id z).const_add a)).sub_const u)
  have hD (z : ℝ) (hz : 0 < z) : HasDerivAt φ (D z) z := by
    convert (hLd z hz).rpow_const (Or.inl (hLp z hz).ne') (p := p) using 1
    dsimp only [D]
    ring
  have hpow (z : ℝ) (hz : 0 < z) :
      L z ^ (p - 1) = L z ^ (p - 2) * L z := by
    rw [← Real.rpow_add_one (hLp z hz).ne', show p - 2 + 1 = p - 1 by ring]
  have hH (z : ℝ) (hz : 0 < z) : HasDerivAt D (H z) z := by
    have hh := (((hLd z hz).rpow_const (Or.inl (hLp z hz).ne') (p := p - 1)).const_mul p).mul
      (((hasDerivAt_id z).const_add a).inv (hbase z hz).ne')
    convert hh using 1
    · ext x
      rfl
    · simp only [H, id_eq, Pi.inv_apply, div_eq_mul_inv, show p - 1 - 1 = p - 2 by ring, hpow z hz,
        ← inv_pow]
      ring
  have hder₂ (z : ℝ) (hz : 0 < z) : deriv (deriv φ) z = H z := by
    rw [← (hH z hz).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact (hD y hy).deriv
  have hHneg (z : ℝ) (hz : 0 < z) : H z ≤ 0 := by
    unfold H
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hP.le (Real.rpow_nonneg (hLp z hz).le _)) (sq_nonneg _))
      (by linarith only [hL z hz])
  have hs : ContDiffOn ℝ 2 L (Ioi 0) := by
    exact (Real.contDiffOn_log.comp (contDiff_const.add contDiff_id).contDiffOn
      (fun z hz => (hbase z hz).ne')).sub contDiffOn_const
  have hφ : ContDiffOn ℝ 2 φ (Ioi 0) :=
    hs.rpow_const_of_ne (fun z hz => (hLp z hz).ne')
  have hconc : ConcaveOn ℝ (Ioi 0) φ := by
    refine concaveOn_of_deriv2_nonpos (convex_Ioi _) hφ.continuousOn ?_ ?_ ?_
    · exact fun z hz => (hD z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hh := (hH z (interior_subset hz)).congr_of_eventuallyEq
        (show deriv φ =ᶠ[nhds z] D by
          filter_upwards [Ioi_mem_nhds (interior_subset hz : 0 < z)] with y hy
          exact (hD y hy).deriv)
      exact hh.differentiableAt.differentiableWithinAt
    · intro z hz
      simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        hder₂ z (interior_subset hz)] using hHneg z (interior_subset hz)
  refine ⟨3 * ((2 * p) ^ p * (1 + a⁻¹)), hφ, hconc, ?_⟩
  intro z hz
  have ha' : 0 ≤ (a + z)⁻¹ := inv_nonneg.mpr (hbase z hz).le
  have hr : z * (a + z)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (hbase z hz)]
    linarith only [ha]
  have hpow' : L z ^ p = L z ^ (p - 1) * L z := by
    rw [← Real.rpow_add_one (hLp z hz).ne', sub_add_cancel]
  have hfirst : z * |D z| ≤ φ z := by
    rw [abs_of_nonneg (show 0 ≤ D z from mul_nonneg
      (mul_nonneg hP.le (Real.rpow_nonneg (hLp z hz).le _)) ha')]
    calc
      _ = (z * (a + z)⁻¹) * (p * L z ^ (p - 1)) := by dsimp only [D]; ring
      _ ≤ p * L z ^ (p - 1) := mul_le_of_le_one_left
        (mul_nonneg hP.le (Real.rpow_nonneg (hLp z hz).le _)) hr
      _ ≤ φ z := by
        change _ ≤ L z ^ p
        rw [hpow', mul_comm p]
        exact mul_le_mul_of_nonneg_left (hL z hz) (Real.rpow_nonneg (hLp z hz).le _)
  have hsecond : z ^ 2 * |H z| ≤ φ z := by
    rw [abs_of_nonpos (hHneg z hz)]
    calc
      _ = (z * (a + z)⁻¹) ^ 2 * (p * L z ^ (p - 2) * (L z - (p - 1))) := by
        dsimp only [H]
        ring
      _ ≤ p * L z ^ (p - 2) * (L z - (p - 1)) :=
        mul_le_of_le_one_left
          (mul_nonneg (mul_nonneg hP.le (Real.rpow_nonneg (hLp z hz).le _))
            (by linarith only [hL z hz]))
          (pow_le_one₀ (mul_nonneg hz.le ha') hr)
      _ ≤ φ z := by
        change _ ≤ L z ^ p
        rw [hpow', hpow z hz]
        calc
          _ ≤ p * L z ^ (p - 2) * L z :=
            mul_le_mul_of_nonneg_left (by linarith only [hp])
              (mul_nonneg hP.le (Real.rpow_nonneg (hLp z hz).le _))
          _ = L z ^ (p - 2) * L z * p := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL z hz)
            (mul_nonneg (Real.rpow_nonneg (hLp z hz).le _) (hLp z hz).le)
  let w := 1 + z / a
  have hw : 1 ≤ w := by dsimp only [w]; linarith only [div_nonneg hz.le ha.le]
  have hwp : 0 < w := zero_lt_one.trans_le hw
  have hlog : L z = p + Real.log w := by
    have he : a + z = a * w := by dsimp only [w]; field_simp
    change Real.log (a + z) - u = _
    rw [he, Real.log_mul ha.ne' hwp.ne', show Real.log a = p + u from Real.log_exp _]
    ring
  have hsmall : L z ≤ (2 * p) * w ^ p⁻¹ := by
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hwp p⁻¹)
    rw [Real.log_rpow hwp] at hh
    have hh' : Real.log w ≤ p * (w ^ p⁻¹ - 1) := by
      rwa [← div_eq_inv_mul, div_le_iff₀ hP, mul_comm] at hh
    rw [hlog]
    have hn := mul_nonneg hP.le (Real.rpow_nonneg hwp.le p⁻¹)
    nlinarith only [hh', hn]
  have hφbound : φ z ≤ (2 * p) ^ p * (1 + a⁻¹) * (1 + z + |Real.log z|) := by
    calc
      φ z ≤ ((2 * p) * w ^ p⁻¹) ^ p := Real.rpow_le_rpow (hLp z hz).le hsmall hP.le
      _ = (2 * p) ^ p * w := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hwp.le _),
          ← Real.rpow_mul hwp.le, inv_mul_cancel₀ hP.ne', Real.rpow_one]
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        dsimp only [w]
        rw [div_eq_mul_inv]
        calc
          _ ≤ (1 + a⁻¹) * (1 + z) := by nlinarith only [hz.le, inv_nonneg.mpr ha.le]
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  rw [(hD z hz).deriv, hder₂ z hz, abs_of_nonneg (Real.rpow_nonneg (hLp z hz).le _)]
  nlinarith only [hfirst, hsecond, hφbound]

end KPZ.PeriodicComparison
