module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.Scale
import Phi44.Proofs.S8b.Exports.Dispersion

/-! Running-coupling and momentum comparisons used in the two prediction
inductions, paper lines 2678–2689. -/

namespace Phi44.Proofs

open scoped ENNReal

private theorem exports_stop_schedule_le {b M i : ℕ} {θ : ℝ} (s : Stop b θ M)
    (hi : i ≤ s.n) : s.sched i ≤ θ := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from (by omega : 1 ≤ 3).trans s.three_le_b)
  have he : ((b : ℝ) ^ i) ^ 2 ≤ ((b : ℝ) ^ s.n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb hi) 2
  calc
    _ = ((b : ℝ) ^ i) ^ 2 * s.sched 0 := exports_sched_eq_scale s i
    _ ≤ ((b : ℝ) ^ s.n) ^ 2 * s.sched 0 := mul_le_mul_of_nonneg_right he (s.sched_pos 0).le
    _ = s.θ' := (exports_sched_eq_scale s s.n).symm.trans s.sched_n
    _ ≤ θ := s.upper

/-- The bare mass band provides the lower bound used in the first
posterior estimates. -/
public theorem exports_mass_ge {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g Cbar K' mass : ℝ} (s : Stop b θ M) (hθ : θ ≤ 1) (hg : Cbar * g ≤ 1)
    (h : IsStopMass b Q M θ g s.n s.θ' Cbar K' mass) : -60 ≤ mass := by
  have ht : 0 ≤ s.sched 0 := (s.sched_pos 0).le
  have ht' : s.sched 0 ≤ 1 := (exports_stop_schedule_le s (Nat.zero_le _)).trans hθ
  have hC : 0 ≤ bandCentre (s.sched 0) := by
    unfold bandCentre
    exact div_nonneg ht (by linarith)
  have hm : |mass - bandCentre (s.sched 0)| ≤ Cbar * g := h.1.1
  linarith only [hC, (abs_le.mp hm).1, hg]

/-- Comparison of the running coupling at two retained levels. -/
public theorem exports_coupling_ratio {g c C : ℝ} (hg : 0 < g) (hc : 0 < c) (hC : 0 ≤ C)
    {i j : ℕ} (hij : i ≤ j) {gi gj : ℝ}
    (hi : c / (g⁻¹ + i) ≤ gi) (hj : gj ≤ C / (g⁻¹ + j)) :
    gj ≤ C / c * gi := by
  have hden : 0 < g⁻¹ + (i : ℝ) := by positivity
  calc
    _ ≤ C / (g⁻¹ + i) := hj.trans
      (div_le_div_of_nonneg_left hC hden (add_le_add_right (Nat.cast_le.mpr hij) _))
    _ = (C / c) * (c / (g⁻¹ + i)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

/-- Adjacent couplings in the tuned window differ by at most a factor
two once the bare coupling is sufficiently small. -/
public theorem exports_coupling_adjacent {C gi gj : ℝ} (hi : 0 < gi) (hC : C * gi ≤ 1 / 2)
    (h : |gj / gi - 1| ≤ C * gi) : gi / 2 ≤ gj := by
  have hh : 1 / 2 ≤ gj / gi := by linarith only [(abs_le.mp h).1, hC]
  have h' := (le_div_iff₀ hi).mp hh
  linarith only [h']

/-- The inverse bare variance controls the wavelength at the first
crossing, including the case that the crossing occurs at level zero. -/
public theorem exports_wavelength_spin_norm {b M N : ℕ} [NeZero N]
    {θ B X : ℝ} (s : Stop b θ M) (hθ : θ ≤ 1) (hB : 0 ≤ B) (hX : 0 < X)
    (p : TorusSite N) (hp : p ≠ 0) (hi : momentumLevel b (momNorm p) ≤ s.n)
    (hInv : X⁻¹ ≤ B * (omegaSymbol (torusMomentum p) + s.sched 0)) :
    (b : ℝ) ^ momentumLevel b (momNorm p) ≤ Real.sqrt (17 * B) * Real.sqrt X := by
  let i := momentumLevel b (momNorm p)
  let a := (b : ℝ) ^ i
  have hb : 2 ≤ b := by have := s.three_le_b; omega
  have ha : 0 < a := by dsimp only [a]; positivity
  have hω := exports_omega_bounds p
  have hfreq : a ^ 2 * omegaSymbol (torusMomentum p) ≤ 16 := by
    by_cases hz : i = 0
    · simpa only [a, hz, pow_zero, one_pow, one_mul] using hω.2.2
    · have hsmall : a * momNorm p < 1 := momentumLevel_mul_lt_one hb (momNorm_pos hp)
        (lt_of_not_ge (fun h => hz (momentumLevel_eq_zero b h)))
      have hnon : 0 ≤ a * momNorm p := mul_nonneg ha.le (momNorm_pos hp).le
      have hh := pow_le_pow_left₀ hnon hsmall.le 2
      rw [mul_pow, one_pow] at hh
      exact ((mul_le_mul_of_nonneg_left hω.2.1 (sq_nonneg _)).trans hh).trans (by norm_num)
  have ht : a ^ 2 * s.sched 0 ≤ 1 := by
    rw [show a ^ 2 * s.sched 0 = s.sched i from (exports_sched_eq_scale s i).symm]
    exact (exports_stop_schedule_le s hi).trans hθ
  have hh : X⁻¹ * a ^ 2 ≤ 17 * B := calc
    _ ≤ (B * (omegaSymbol (torusMomentum p) + s.sched 0)) * a ^ 2 :=
      mul_le_mul_of_nonneg_right hInv (sq_nonneg _)
    _ = B * (a ^ 2 * omegaSymbol (torusMomentum p) + a ^ 2 * s.sched 0) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hfreq ht) hB).trans_eq (by ring)
  have hs : a ^ 2 ≤ (17 * B) * X := by
    have hh' := mul_le_mul_of_nonneg_right hh hX.le
    rwa [mul_comm X⁻¹, mul_assoc, inv_mul_cancel₀ hX.ne', mul_one] at hh'
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.sqrt_le_sqrt hs).trans_eq' (Real.sqrt_sq ha.le)

end Phi44.Proofs
