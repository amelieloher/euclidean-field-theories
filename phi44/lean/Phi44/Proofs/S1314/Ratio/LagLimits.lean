module

public import Phi44.Statements.S9.CriticalFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Late levels and lag errors

For a fixed lag, the two critical couplings have ratio tending to one.
The fixed-lag comparison errors then vanish as the lag grows.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.Ratio

/-- A fixed displacement of a positive critical coupling is
asymptotically immaterial. -/
public theorem critical_lag_ratio {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hlim : Tendsto a atTop (𝓝 0)) {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    {e : ℕ → ℝ} (he : ∀ n, e n ≤ 1)
    (hrec : ∀ n, |a (n + 1) - (a n - β * a n ^ 2)| ≤ C * (a n ^ 3 + e n * a n ^ 2))
    (k : ℕ) : Tendsto (fun m => a (m - k) / a m) atTop (𝓝 1) := by
  have hstep : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) := by
    have hbound : ∀ᶠ n in atTop, |a (n + 1) / a n - 1| ≤ (2 * C + β) * a n := by
      filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn
      have ha₀ := ha n
      have hr := hrec n
      have htri := abs_add_le (a (n + 1) - (a n - β * a n ^ 2)) (-(β * a n ^ 2))
      rw [show a (n + 1) - (a n - β * a n ^ 2) + -(β * a n ^ 2) =
        a (n + 1) - a n by ring, abs_neg, abs_of_nonneg (by positivity : 0 ≤ β * a n ^ 2)] at htri
      have ha₃ : a n ^ 3 ≤ a n ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hn
      have he' : e n * a n ^ 2 ≤ a n ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (he n)
      have hr' := hr.trans (mul_le_mul_of_nonneg_left (add_le_add ha₃ he') hC)
      rw [div_sub_one ha₀.ne', abs_div, abs_of_pos ha₀, div_le_iff₀ ha₀]
      linarith only [htri, hr']
    have hsmall : Tendsto (fun n => (2 * C + β) * a n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim.const_mul (2 * C + β)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hbound) hsmall)
  have hlag (d : ℕ) : Tendsto (fun n => a (n + d) / a n) atTop (𝓝 1) := by
    induction d with
    | zero =>
      simpa only [Nat.add_zero, div_self (ha _).ne'] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    | succ d ih =>
      have hs := hstep.comp (tendsto_add_atTop_nat d)
      have hh := hs.mul ih
      rw [one_mul] at hh
      refine hh.congr' (Eventually.of_forall fun n => ?_)
      change a (n + d + 1) / a (n + d) * (a (n + d) / a n) = a (n + (d + 1)) / a n
      rw [Nat.add_assoc]
      field_simp [(ha (n + d)).ne', (ha n).ne']
  have hh := ((hlag k).comp (tendsto_sub_atTop_nat k)).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  rw [inv_one] at hh
  refine hh.congr' ((eventually_ge_atTop k).mono fun m hm => ?_)
  rw [Function.comp_apply, Nat.sub_add_cancel hm, inv_div]

private theorem sqrt_mul_geom {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun k : ℕ => Real.sqrt (1 + k) * u ^ k) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 : ℝ) *
      Real.exp (-(-Real.log u) * k)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log u)
      (neg_pos.mpr (Real.log_neg hu hu'))).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => (k : ℝ) * u ^ k) atTop (𝓝 0) := by
    refine hs.congr' (Eventually.of_forall fun k => ?_)
    rw [Real.rpow_one, neg_neg, mul_comm (Real.log u), Real.exp_nat_mul, Real.exp_log hu]
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one hu.le hu'
  have hupp : Tendsto (fun k : ℕ => (1 + k) * u ^ k) atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, zero_add] using hgeom.add hl
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) hupp
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu.le _)
  have hk : (1 : ℝ) ≤ 1 + k := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hk (by decide : 2 ≠ 0)⟩

private theorem neg_rpow_geom {b c : ℝ} (hb : 0 < b) (k : ℕ) :
    b ^ (-(c * (k : ℝ))) = (b ^ (-c)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, neg_mul]

/-- The two gradient errors and the upper spectral rate vanish with the lag. -/
public theorem mobility_lag_limits {b κ : ℝ} (hb : 1 < b) (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => Real.sqrt (1 + k) * b ^ (-(k : ℝ) / 2)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => Real.sqrt (1 + k) * (b ^ k)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => b ^ (-(4 * κ * (k : ℝ)))) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => ((b ^ k) ^ 2)⁻¹) atTop (𝓝 0) := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have h₁ := sqrt_mul_geom (Real.rpow_pos_of_pos hb₀ (- (1 / 2 : ℝ)))
    (Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num : -(1 / 2 : ℝ) < 0))
  have h₂ := sqrt_mul_geom (inv_pos.mpr hb₀) (inv_lt_one_of_one_lt₀ hb)
  have h₃ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg hb₀.le (-(4 * κ)))
    (Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith only [hκ]))
  have h₄ := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb₀.le) (inv_lt_one_of_one_lt₀ hb)).pow 2
  refine ⟨h₁.congr' (Eventually.of_forall fun k => ?_), h₂.congr' (Eventually.of_forall fun k => ?_),
    h₃.congr' (Eventually.of_forall fun k => ?_), ?_⟩
  · dsimp only
    rw [show -(k : ℝ) / 2 = -((1 / 2 : ℝ) * k) by ring, neg_rpow_geom hb₀ k]
  · rw [inv_pow]
  · exact (neg_rpow_geom hb₀ k).symm
  · simpa only [zero_pow (by decide : 2 ≠ 0), ← inv_pow] using h₄

/-- The square-root modulus of continuity on the nonnegative axis. -/
public theorem sqrt_gap {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 ≤ δ)
    (h : |x - y| ≤ δ) : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt δ := by
  have hs (u : ℝ) (hu : 0 ≤ u) : Real.sqrt (u + δ) ≤ Real.sqrt u + Real.sqrt δ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hδ, mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg δ)]
  have h₁ : x ≤ y + δ := by linarith only [(abs_le.mp h).2]
  have h₂ : y ≤ x + δ := by linarith only [(abs_le.mp h).1]
  have hh₁ := (Real.sqrt_le_sqrt h₁).trans (hs y hy)
  have hh₂ := (Real.sqrt_le_sqrt h₂).trans (hs x hx)
  exact abs_le.mpr ⟨by linarith only [hh₂], by linarith only [hh₁]⟩

end Phi44.Proofs.Ratio
