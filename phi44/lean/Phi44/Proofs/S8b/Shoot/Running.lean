module

public import Phi44.Proofs.S8b.Shoot.PathBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Uniform comparison after summing the recurrences, with the comparison
constants selected before the allowance and window constants. -/

namespace Phi44.Proofs

open Filter Finset Set
open scoped Topology

/-- A fixed real multiple of the bare coupling is eventually small. -/
public theorem shooting_eventually_mul_le {D e : ℝ} (hD : 0 ≤ D) (he : 0 < e) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), D * g ≤ e := by
  have hp : 0 < D + 1 := by linarith only [hD]
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (div_pos he hp))] with g hg hsmall
  have hh := (lt_div_iff₀ hp).mp hsmall
  have hg₀ : 0 ≤ g := (show 0 < g from hg).le
  nlinarith only [hh, hg₀]

private theorem shooting_scale_eq {g : ℝ} (hg : 0 < g) (j : ℕ) :
    couplingScale g j = g / (1 + g * j) := by
  unfold couplingScale
  have h : 0 < g⁻¹ + (j : ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Nat.cast_nonneg _)
  have he : 0 < 1 + g * j := by positivity
  field_simp [hg.ne', h.ne', he.ne']

/-- The running comparison at fixed constants and bare coupling. -/
@[expose] public def ShootingRunningAt (b : ℕ) (A c C D B Bsum βstar g cstar Cstar : ℝ) : Prop :=
  ∀ (i j : ℕ), j ≤ i + 1 →
  ∀ gm z ν β : ℕ → ℝ, ν 0 = 1 → 0 < gm 0 → |gm 0 / g - 1| ≤ 1 / 10 →
  1 / 2 ≤ z 0 → z 0 ≤ 2 →
  (∀ k < j, c * couplingScale g k ≤ gm k ∧ gm k ≤ C * couplingScale g k ∧
    gm k ≤ 2 * g ∧ gm k ≤ 1 ∧ 0 < z k ∧ |β k| ≤ B) →
  (∑ k ∈ range j, |β k - βstar|) ≤ Bsum →
  (∀ k < j,
    let a := shootAllowance b g A i k
    |gm (k + 1) - (gm k - β k * gm k ^ 2)| ≤ D * (gm k ^ 3 + a * gm k) ∧
    |z (k + 1) / z k - (1 - β k * gm k / 3)| ≤ D * (gm k ^ 2 + a) ∧
    |ν (k + 1) - ν k| ≤ D * gm k ^ 2) →
  cstar * couplingScale g j ≤ gm j ∧ gm j ≤ Cstar * couplingScale g j ∧ gm j < 2 * g ∧
  cstar * (1 + g * j) ^ (-(1 / 3 : ℝ)) ≤ z j ∧ z j ≤ Cstar ∧ |ν j - 1| ≤ 1 / 8

/-- The comparison constants depend only on the limiting coefficient.
Once they are fixed, sufficiently small bare couplings close all three
running bounds along any retained trajectory. -/
public theorem shooting_running_bounds {βstar : ℝ} (hβ : 0 < βstar) :
    ∃ cstar > (0 : ℝ), ∃ Cstar > (0 : ℝ), cstar ≤ 1 / 2 ∧ 2 ≤ Cstar ∧
    ∀ (b : ℕ), 1 < b → ∀ (A c C D B Bsum : ℝ), 0 ≤ A → 0 < c → 0 ≤ C →
      0 ≤ D → 0 ≤ B → 0 ≤ Bsum →
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ShootingRunningAt b A c C D B Bsum βstar g cstar Cstar := by
  let cG := 1 / (2 * max 1 βstar)
  let CG := 2 / min 1 βstar
  let cZ := (1 / 2 : ℝ) * (cG / 2) ^ (1 / 3 : ℝ) * Real.exp (-1)
  let CZ := 2 * (CG / (9 / 10)) ^ (1 / 3 : ℝ) * Real.exp 1
  let cstar := min (1 / 2) (min cG cZ)
  let Cstar := max 2 (max CG CZ)
  have hcG : 0 < cG := div_pos one_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)))
  have hCG : 0 < CG := div_pos (by norm_num) (lt_min one_pos hβ)
  have hcZ : 0 < cZ := by dsimp [cZ]; positivity
  have hCZ : 0 < CZ := by dsimp [CZ]; positivity
  have hcstar : 0 < cstar := lt_min (by norm_num) (lt_min hcG hcZ)
  have hCstar : 0 < Cstar := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨cstar, hcstar, Cstar, hCstar, min_le_left _ _, le_max_left _ _, ?_⟩
  intro b hb A c C D B Bsum hA hc hC hD hB hBsum
  let r := ((b : ℝ) ^ 2)⁻¹
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb' (by decide : (2 : ℕ) ≠ 0))
  have hr : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr₁.le)
  let P := B + D * (1 + A / c)
  let U := D + 2 * P ^ 2
  let V := D + D / 3 + 2 * P ^ 2 + 2 * P ^ 2 / 3
  let L := U * C + D * (A / c * (1 - r)⁻¹) + Bsum
  let L' := V * (2 * C ^ 2 + A * (1 - r)⁻¹)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hL' : 0 ≤ L' := by dsimp [L']; positivity
  filter_upwards [self_mem_nhdsWithin,
    shooting_eventually_mul_le (D := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1),
    shooting_eventually_mul_le (D := 2 * P) (by positivity) (by norm_num : (0 : ℝ) < 1 / 8),
    shooting_eventually_mul_le hL (by norm_num : (0 : ℝ) < 1 / 8),
    shooting_eventually_mul_le hL (by positivity : 0 < βstar / 4),
    shooting_eventually_mul_le hL' one_pos,
    shooting_eventually_mul_le (D := 2 * D * C ^ 2) (by positivity) (by norm_num : (0 : ℝ) < 1 / 8)]
    with g hg hg₁ hsmall hLg hLβ hlog hνsmall
  intro i j hj gm z ν β hν₀ hG₀ hGerr hz₀ hzhi hprev hcoeff hstep
  have hg₀ : 0 < g := hg
  rw [one_mul] at hg₁
  obtain ⟨hGj, hzj, hInv, hLog⟩ := shooting_path_errors hb hj hg₀ hg₁ hA hc hC hD hB gm z β
    hG₀ (lt_of_lt_of_le (by norm_num) hz₀) hprev (by nlinarith only [hsmall])
    hcoeff (fun k hk => ⟨(hstep k hk).1, (hstep k hk).2.1⟩)
  have hInv' : |(gm j)⁻¹ - (gm 0)⁻¹ - βstar * j| ≤ L * (1 + g * j) := by
    refine hInv.trans ?_
    have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have ha := mul_nonneg hD (mul_nonneg (div_nonneg hA hc.le) hr)
    change U * (C * g * j) + D * (A / c * (1 - r)⁻¹) + Bsum ≤ L * (1 + g * j)
    dsimp [L]
    nlinarith only [mul_nonneg hU hC, mul_nonneg ha (mul_nonneg hg₀.le hj₀),
      mul_nonneg hBsum (mul_nonneg hg₀.le hj₀)]
  obtain ⟨hlo, hhi⟩ := shooting_inverse_comparison hg₀ hG₀ hGj hβ hL hGerr hLg hLβ hInv'
  obtain ⟨hGlo, hGhi, hGcap⟩ := shooting_coupling_comparison hg₀ hGj hβ hlo hhi
  have hLog' : |Real.log (z j / z 0) - Real.log (gm j / gm 0) / 3| ≤ 1 := by
    rw [show (1 : ℝ) / 3 * Real.log (gm j / gm 0) = Real.log (gm j / gm 0) / 3 by ring] at hLog
    refine hLog.trans ?_
    change V * (2 * C ^ 2 * g + A * g * (1 - r)⁻¹) ≤ 1
    simpa only [L', add_mul, mul_assoc, mul_comm g ((1 - r)⁻¹), ← mul_add] using hlog
  obtain ⟨hzl, hzu⟩ := shooting_log_comparison hGj hG₀ hzj
    (lt_of_lt_of_le (by norm_num) hz₀) hLog'
  have hg₀lo : (9 / 10 : ℝ) * g ≤ gm 0 := (le_div_iff₀ hg₀).mp (by linarith only [(abs_le.mp hGerr).1])
  have hg₀hi : gm 0 ≤ 2 * g := (div_le_iff₀ hg₀).mp (by linarith only [(abs_le.mp hGerr).2])
  have hpow : 0 < 1 + g * (j : ℝ) := by positivity
  have hratio₁ : cG / 2 * (1 + g * j)⁻¹ ≤ gm j / gm 0 := by
    change cG * couplingScale g j ≤ gm j at hGlo
    rw [shooting_scale_eq hg₀] at hGlo
    apply (le_div_iff₀ hG₀).mpr
    refine (mul_le_mul_of_nonneg_left hg₀hi (by positivity)).trans_eq ?_ |>.trans hGlo
    ring
  have hratio₂ : gm j / gm 0 ≤ CG / (9 / 10) := by
    change gm j ≤ CG * couplingScale g j at hGhi
    have hu : couplingScale g j ≤ g :=
      (shooting_couplingScale_antitone hg₀ (Nat.zero_le _)).trans_eq (shooting_couplingScale_zero _)
    apply (div_le_iff₀ hG₀).mpr
    have hh := mul_le_mul_of_nonneg_left hg₀lo (show 0 ≤ CG / (9 / 10) by positivity)
    exact (hGhi.trans (mul_le_mul_of_nonneg_left hu hCG.le)).trans
      ((show CG / (9 / 10) * ((9 / 10) * g) = CG * g by ring) ▸ hh)
  have hzlo : cZ * (1 + g * j) ^ (-(1 / 3 : ℝ)) ≤ z j := by
    have hh := Real.rpow_le_rpow (by positivity) hratio₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_eq_inv_rpow] at hh
    dsimp [cZ]
    calc
      _ = 1 / 2 * ((cG / 2) ^ (1 / 3 : ℝ) * (1 + g * j) ^ (-(1 / 3 : ℝ))) * Real.exp (-1) := by ring
      _ ≤ z 0 * (gm j / gm 0) ^ (1 / 3 : ℝ) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hz₀ hh (by positivity) (by linarith only [hz₀])) (by positivity)
      _ ≤ _ := hzl
  have hzhi' : z j ≤ CZ := by
    have hh := Real.rpow_le_rpow (by positivity) hratio₂ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact hzu.trans (mul_le_mul_of_nonneg_right (mul_le_mul hzhi hh (by positivity) (by norm_num)) (by positivity))
  have hν : |ν j - 1| ≤ 1 / 8 := by
    rw [show ν j - 1 = ν j - ν 0 by rw [hν₀], ← sum_range_sub ν j]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => (hstep k (mem_range.mp hk)).2.2).trans ?_)
    rw [← mul_sum]
    have hsq : (∑ k ∈ range j, gm k ^ 2) ≤ C ^ 2 * (2 * g) := by
      calc
        _ ≤ ∑ k ∈ range j, C ^ 2 * couplingScale g k ^ 2 := sum_le_sum fun k hk => by
          have hh := hprev k (mem_range.mp hk)
          rw [← mul_pow]
          exact pow_le_pow_left₀ ((mul_pos hc (shooting_couplingScale_pos hg₀ k)).le.trans hh.1) hh.2.1 _
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (shooting_couplingScale_sq_sum hg₀ hg₁ j) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsq hD).trans ?_
    linarith only [hνsmall, show D * (C ^ 2 * (2 * g)) = 2 * D * C ^ 2 * g by ring]
  exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (shooting_couplingScale_pos hg₀ j).le).trans hGlo,
    hGhi.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (shooting_couplingScale_pos hg₀ j).le), hGcap,
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans hzlo,
    hzhi'.trans ((le_max_right _ _).trans (le_max_right _ _)), hν⟩

end Phi44.Proofs
