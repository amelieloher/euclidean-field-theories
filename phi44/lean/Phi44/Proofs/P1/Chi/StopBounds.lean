module

public import Phi44.Proofs.P1.Chi.StopRecursion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on normalized stop derivatives

Lines 2925–2930 give two-sided bounds and the relative variation between
levels by comparing both to the terminal normalized derivative.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- All the couplings on a stop are positive. -/
public theorem ChiStopCoordinates.coupling_pos {D : TunedSetup} {g c C : ℝ} {M : ℕ}
    {s : Stop D.b D.θ M} (T : ChiStopCoordinates D g c C s)
    (hg : 0 < g) (hc : 0 < c) {i : ℕ} (hi : i ≤ s.n) : 0 < T.coupling i T.mass :=
  (div_pos hc (by positivity)).trans_le (T.bounds i hi).1

/-- In the range where the initial derivative is close to one, all the
normalized derivatives are bounded above and below uniformly in the level. -/
public theorem chi_stop_z_bounds {D : TunedSetup} {g c C E : ℝ} {M : ℕ}
    {s : Stop D.b D.θ M} (T : ChiStopCoordinates D g c C s)
    (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (hE : 0 ≤ E)
    (hsmall : E * C * g ≤ 1 / 2)
    (hinitial : C * (g + s.θ' / (D.ell s.n) ^ 2) ≤ 1 / 2)
    (hr : ∀ i ≤ s.n,
      |T.normalizedDerivative s.n / T.normalizedDerivative i - 1| ≤ E * T.coupling i T.mass) :
    ∀ i ≤ s.n,
      (1 / 6 : ℝ) / (C * g) ^ (1 / 3 : ℝ) ≤ T.normalizedDerivative i ∧
      T.normalizedDerivative i ≤ (9 / 2 : ℝ) / (c * g) ^ (1 / 3 : ℝ) := by
  let z := T.normalizedDerivative
  let w : ℝ := 1 / 3
  let v := zCoord D.b 0 (T.stiffness 0) (T.remainder 0) T.mass
  have hErr (i : ℕ) (hi : i ≤ s.n) : E * T.coupling i T.mass ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (T.bounds i hi).2.1 hE).trans ?_
    have hden : g⁻¹ ≤ g⁻¹ + (i : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hle := div_le_div_of_nonneg_left hC.le (inv_pos.mpr hg) hden
    rw [div_inv_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle hE).trans (by rwa [← mul_assoc])
  have hvi := abs_le.mp (T.initial_derivative.trans hinitial)
  have hlo : (1 / 2 : ℝ) ≤ v := by
    have hh : -(1 / 2 : ℝ) ≤ v - 1 := hvi.1
    linarith only [hh]
  have hhi : v ≤ 3 / 2 := by
    have hh : v - 1 ≤ 1 / 2 := hvi.2
    linarith
  have h0 := Nat.zero_le s.n
  have hgp := T.coupling_pos hg hc h0
  have hG := Real.rpow_pos_of_pos hgp w
  have hGlo : (c * g) ^ w ≤ T.coupling 0 T.mass ^ w := by
    apply Real.rpow_le_rpow (mul_nonneg hc.le hg.le) _ (by norm_num [w])
    simpa only [Nat.cast_zero, add_zero, div_inv_eq_mul] using (T.bounds 0 h0).1
  have hGhi : T.coupling 0 T.mass ^ w ≤ (C * g) ^ w := by
    apply Real.rpow_le_rpow hgp.le _ (by norm_num [w])
    simpa only [Nat.cast_zero, add_zero, div_inv_eq_mul] using (T.bounds 0 h0).2.1
  have hzlo : (1 / 2 : ℝ) / (C * g) ^ w ≤ z 0 :=
    (div_le_div_of_nonneg_left (by norm_num) hG hGhi).trans
      (div_le_div_of_nonneg_right hlo hG.le)
  have hzhi : z 0 ≤ (3 / 2 : ℝ) / (c * g) ^ w :=
    (div_le_div_of_nonneg_right hhi hG.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (mul_pos hc hg) _) hGlo)
  have hz0 : 0 < z 0 :=
    (div_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos hC hg) w)).trans_le hzlo
  have hRatio (i : ℕ) (hi : i ≤ s.n) : (1 / 2 : ℝ) ≤ z s.n / z i ∧ z s.n / z i ≤ 3 / 2 := by
    have hh := abs_le.mp ((hr i hi).trans (hErr i hi))
    constructor <;> linarith only [hh.1, hh.2]
  have hLastLo := (le_div_iff₀ hz0).mp (hRatio 0 h0).1
  have hLastHi := (div_le_iff₀ hz0).mp (hRatio 0 h0).2
  have hzp : 0 < z s.n := (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hz0).trans_le hLastLo
  intro i hi
  have hzi : 0 < z i := (div_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hRatio i hi).1)).resolve_right
      (fun h => hzp.not_gt h.1) |>.2
  have hl := (div_le_iff₀ hzi).mp (hRatio i hi).2
  have hh := (le_div_iff₀ hzi).mp (hRatio i hi).1
  have hL := mul_le_mul_of_nonneg_left hzlo (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hH := mul_le_mul_of_nonneg_left hzhi (by norm_num : (0 : ℝ) ≤ 3 / 2)
  change _ ≤ z i ∧ z i ≤ _
  constructor
  · linarith only [hL, hLastLo, hl, show (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (C * g) ^ w) =
        (3 / 2 : ℝ) * ((1 / 6 : ℝ) / (C * g) ^ w) by ring]
  · linarith only [hH, hLastHi, hh, show (3 / 2 : ℝ) * ((3 / 2 : ℝ) / (c * g) ^ w) =
        (1 / 2 : ℝ) * ((9 / 2 : ℝ) / (c * g) ^ w) by ring]

end Phi44.Proofs
