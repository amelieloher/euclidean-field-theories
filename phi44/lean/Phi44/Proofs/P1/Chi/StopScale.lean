module

public import Phi44.Proofs.P1.Chi.StopDepth
import Phi44.Proofs.P1.Chi.RunningAverage
import Phi44.Proofs.P1.Chi.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale estimates for the stopped flow

Convert the coefficient errors into geometric sequences, and divide
the mass and jump errors by the corresponding stop scales. These are
the estimates used at paper lines 3004, 3006 and 3016.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

variable {D : TunedSetup} {g c C E : ℝ} (R : ChiRegularStops D g c C E)

private theorem chi_ell_error {b : ℝ} (hb : 0 < b) (c : ℝ) {j n : ℕ} (hj : j ≤ n) :
    (b ^ j) ^ (-c) + (b ^ j / b ^ n) ^ c = (b ^ (-c)) ^ j + (b ^ (-c)) ^ (n - j) := by
  rw [← Real.rpow_natCast_mul hb.le, ← Real.rpow_mul_natCast hb.le, mul_comm (j : ℝ)]
  have hp : b ^ n = b ^ j * b ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hp, div_mul_cancel_left₀ (pow_pos hb j).ne', Real.inv_rpow (pow_nonneg hb.le _),
    ← Real.rpow_natCast_mul hb.le, ← Real.rpow_mul_natCast hb.le,
    ← Real.rpow_neg hb.le]
  congr 2
  ring

/-- At sufficiently deep stops the inverse-coupling slope is uniformly
close to the coefficient `β_*` of line 3004. -/
public theorem chi_stop_running_uniform (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ M (s : Stop D.b D.θ M), s.n = n →
      |((R.coords M s).coupling s.n (R.coords M s).mass)⁻¹ / (s.n : ℝ) -
        9 * Real.log (D.b : ℝ) / (8 * Real.pi ^ 2)| < ε := by
  have hb₁ : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b from lt_of_lt_of_le (by decide) R.three_le_b)
  have hb : (0 : ℝ) < D.b := zero_lt_one.trans hb₁
  let r := (D.b : ℝ) ^ (-c)
  have hr : 0 < r := Real.rpow_pos_of_pos hb _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb₁ (neg_neg_of_pos hc)
  let β := 9 * Real.log (D.b : ℝ) / (8 * Real.pi ^ 2)
  intro ε hε
  filter_upwards [chi_running_coupling_limit (D := C) (β := β) hg hc hC hC.le hr.le hr₁ ε hε]
    with n hn M s hs
  let T := R.coords M s
  rw [← hs] at hn
  apply hn (fun m => T.coupling m T.mass)
  · exact fun m hm => ⟨(T.bounds m hm).1, (T.bounds m hm).2.1⟩
  · intro j hj
    have hh := T.step j hj
    dsimp only [TunedSetup.ell] at hh
    rw [chi_ell_error hb c hj.le] at hh
    convert hh using 1
    ring

private theorem chi_rate_ratio_limit (g : ℝ) (hg : 0 < g) :
    Tendsto (fun n : ℕ => (g + (n : ℝ)⁻¹) ^ (1 / 3 : ℝ)) atTop (𝓝 (g ^ (1 / 3 : ℝ))) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add g
  rw [add_zero] at h
  exact (Real.continuousAt_rpow_const g _ (Or.inl hg.ne')).tendsto.comp h

/-- The factor containing the running coupling and the linear level is of
the same order as the cube root of the level. -/
public theorem chi_mass_rate_eq (q g : ℝ) (hg : 0 < g) (n : ℕ) (hn : 0 < n) :
    q ^ n * (1 + g * n) ^ (1 / 3 : ℝ) =
      chi_stop_scale q n * (g + (n : ℝ)⁻¹) ^ (1 / 3 : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [chi_stop_scale, mul_assoc, ← Real.mul_rpow hn'.le (by positivity)]
  have he : (n : ℝ) * (g + (n : ℝ)⁻¹) = 1 + g * n := by field_simp [hn'.ne']; ring
  rw [he]

/-- The bound on the distance to the tuned mass in line 3006 vanishes
as the stop level tends to infinity. -/
public theorem chi_mass_error_tendsto {q g : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hg : 0 < g) :
    Tendsto (fun n : ℕ => q ^ n * (1 + g * n) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  have h := (chi_scale_tendsto_zero hq hq₁).mul (chi_rate_ratio_limit g hg)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (chi_mass_rate_eq q g hg n hn).symm

/-- Matched endpoint jumps are negligible after division by the
derivative scale. -/
public theorem chi_stop_jump_uniform (hg : 0 < g) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ M (s : Stop D.b D.θ M), s.n = n → n < M →
      |R.mass M n (D.θ / (D.b : ℝ) ^ 2) - R.mass M (n + 1) D.θ| ≤
        ε * chi_stop_scale (chi_scale_ratio D) n := by
  have hdiv : Tendsto (fun n : ℕ => ((g⁻¹ + (n : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have h := ((hdiv.mul (chi_rate_ratio_limit g hg)).const_mul E)
  rw [zero_mul, mul_zero] at h
  intro ε hε
  filter_upwards [h.eventually_lt_const hε, eventually_gt_atTop (0 : ℕ)] with n hn hpos M s hm hlt
  have hh := R.jump M s (hm.symm ▸ hlt)
  rw [hm, ← chi_scale_ratio_pow] at hh
  have heq : E * chi_scale_ratio D ^ n * ((g⁻¹ + n) ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) =
      E * (((g⁻¹ + n) ^ 2)⁻¹ * (g + (n : ℝ)⁻¹) ^ (1 / 3 : ℝ)) *
        chi_stop_scale (chi_scale_ratio D) n := by
    have he := chi_mass_rate_eq (chi_scale_ratio D) g hg n hpos
    calc
      _ = E * ((g⁻¹ + n) ^ 2)⁻¹ * (chi_scale_ratio D ^ n * (1 + g * n) ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [he]; ring
  exact hh.trans (heq.trans_le (mul_le_mul_of_nonneg_right hn.le (mul_nonneg (pow_nonneg (chi_scale_ratio_pos D).le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))))

end Phi44.Proofs
