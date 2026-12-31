module

public import Phi44.Proofs.P1.Couple.TestWeight
import Phi44.Proofs.P1.Couple.TorusCutoff
import Phi44.Proofs.P1.Couple.TorusScale

/-! Comparing the finite-volume cutoff weight with the tested infinite-volume
weight at every nonzero grid momentum, paper lines 3343 and 3352. -/

namespace Phi44.Proofs

private theorem centered_symbol {N : ℕ} [NeZero N] (j : TorusSite N) :
    latticeSymbol (torusMomentumBZ j) = omegaSymbol (torusMomentum j) := by
  unfold latticeSymbol omegaSymbol
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he := ZMod.val_eq_ite_valMinAbs (j i)
  split_ifs at he
  · have hh : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) := by
      exact_mod_cast (show ((j i).val : ℤ) = (j i).valMinAbs by simpa only [Nat.cast_zero, add_zero] using he)
    simp only [torusMomentum, torusMomentumBZ, hh]
  · have hh : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) + N := by exact_mod_cast he
    have hc : torusMomentum j i = torusMomentumBZ j i + 2 * Real.pi := by
      unfold torusMomentum torusMomentumBZ
      rw [hh]
      field_simp
    rw [hc, Real.cos_add_two_pi]

private theorem cutoff_weight_compare {t K r ρ ω : ℝ} (ht : 1 ≤ t) (hK : 1 ≤ K)
    (hr : 0 < r) (hρ : 0 < ρ) (hω : 0 < ω)
    (hlo : (K * r)⁻¹ ≤ ρ) (hhi : ρ ≤ (Real.sqrt ω)⁻¹) :
    (ρ / (t + Real.log (2 + ρ))) ^ 2 ≤
      (1 + Real.log K) ^ 2 * (ω⁻¹ * ((t + Real.log (2 + r⁻¹)) ^ 2)⁻¹) := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlogρ : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith only [hρ])
  have hlogr : 0 ≤ Real.log (2 + r⁻¹) :=
    Real.log_nonneg (by linarith only [inv_nonneg.mpr hr.le])
  have hA : 0 < t + Real.log (2 + ρ) := by linarith only [ht, hlogρ]
  have hB : 0 < t + Real.log (2 + r⁻¹) := by linarith only [ht, hlogr]
  have hrρ : r⁻¹ ≤ K * ρ := by
    have hh := mul_le_mul_of_nonneg_left hlo hKp.le
    rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ hKp.ne', one_mul] at hh
  have hlog : Real.log (2 + r⁻¹) ≤ Real.log K + Real.log (2 + ρ) := by
    rw [← Real.log_mul hKp.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    have hh := mul_le_mul_of_nonneg_right hK (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith only [hh, hrρ]
  have hden : t + Real.log (2 + r⁻¹) ≤ (1 + Real.log K) * (t + Real.log (2 + ρ)) := by
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ t + Real.log (2 + ρ) by linarith only [ht, hlogρ]) hlogK
    nlinarith only [hlog, hh]
  have hdiv :
      ρ / (t + Real.log (2 + ρ)) ≤
        (1 + Real.log K) * (Real.sqrt ω)⁻¹ / (t + Real.log (2 + r⁻¹)) := by
    apply (div_le_div_iff₀ hA hB).2
    calc
      _ ≤ ρ * ((1 + Real.log K) * (t + Real.log (2 + ρ))) :=
        mul_le_mul_of_nonneg_left hden hρ.le
      _ ≤ (Real.sqrt ω)⁻¹ * ((1 + Real.log K) * (t + Real.log (2 + ρ))) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (div_nonneg hρ.le hA.le) hdiv 2
  conv at hs =>
    rhs
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt hω.le, div_eq_mul_inv, mul_assoc]
  exact hs

/-- After squaring the wave budget, the nonzero term is bounded by the
weight of line 177 with a constant depending only on the ratio (Q=L/s). -/
public theorem coupling_cutoff_testWeight {s Q : ℕ} [NeZero s] [NeZero Q]
    {j : TorusSite (Q * s)} (hj : j ≠ 0) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (v : Site →₀ ℝ) :
    let ω := omegaSymbol (torusMomentum j)
    let ρ := (Real.sqrt (ω + ((s : ℝ)⁻¹) ^ 2))⁻¹
    ‖latticeFourier v (torusMomentumBZ j)‖ ^ 2 *
      (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2 ≤
        (1 + Real.log (1 + (Q : ℝ))) ^ 2 * coupling_testWeight g v (torusMomentumBZ j) := by
  intro ω ρ
  have hr := momNorm_pos hj
  have hω : 0 < ω := (show 0 < momNorm j ^ 2 / 4 by positivity).trans_le
    (coupling_torus_dispersion j).1
  obtain ⟨hl, hh⟩ := coupling_cutoff_at_nonzero hj hω (coupling_torus_dispersion j).2.1
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have ht : 1 ≤ g⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hg).2 (by simpa only [one_mul] using hg₁)
  have h := cutoff_weight_compare ht
    (le_add_of_nonneg_right (Nat.cast_nonneg Q)) hr hρ hω hl hh
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg ‖latticeFourier v (torusMomentumBZ j)‖)).trans_eq
  unfold coupling_testWeight
  rw [centered_symbol, div_eq_mul_inv]
  rw [show euclidNorm (torusMomentumBZ j) = momNorm j from rfl]
  ring

end Phi44.Proofs
