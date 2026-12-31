module

public import SigmaModel.Defs.Tilt.Profile
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import SigmaModel.Proofs.Cal.RelativeTail.Arithmetic
public import SigmaModel.Proofs.Tilt.Intermediate.Exponential

/-!
# Scalar bounds for TiltIntermediate (P2:L5615–5620, P2:L5663–5666)
The ceiling in the initial observation count costs a power of a logarithm.
-/

public section

open Filter Topology SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

/-- The initial error after multiplication by the growth power tends to zero. -/
theorem eventually_initial_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop,
      (1 + (Cal.bumpLag b : ℝ))^3 * b ^ (-(1/4 : ℝ)) ≤ ε := by
  let K : ℝ := 2 + 2 * 96^2
  have hlimit : Tendsto (fun b : ℝ => K^3 * b ^ (-(1/8 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).const_mul (K^3)
  filter_upwards [hlimit.eventually_le_const hε, eventually_ge_atTop (3:ℝ)] with b hb hb3
  have hb0 : 0 < b := by linarith
  have hp : 1 ≤ b ^ (1/48 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hl0 : 0 ≤ Cal.logScale b := Real.log_nonneg (by linarith)
  have hl : Cal.logScale b ≤ 96 * b ^ (1/48 : ℝ) := by
    calc
      _ ≤ Real.log (b^2) :=
        Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (b-3)])
      _ = 2 * Real.log b := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by
        have := Real.log_le_rpow_div hb0.le (by norm_num : (0:ℝ) < 1/48)
        linarith
  have hpow : (b ^ (1/48 : ℝ))^2 = b ^ (1/24 : ℝ) := by
    rw [← Real.rpow_mul_natCast hb0.le]
    norm_num
  have hlag : 1 + (Cal.bumpLag b : ℝ) ≤ K * b ^ (1/24 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (sq_nonneg (Cal.logScale b) |>.trans
      (le_mul_of_one_le_left (sq_nonneg (Cal.logScale b)) (by norm_num : (1:ℝ) ≤ 2)))
    change (Cal.bumpLag b : ℝ) < 2 * Cal.logScale b ^ 2 + 1 at hceil
    rw [← hpow]
    have hsq := pow_le_pow_left₀ hl0 hl 2
    dsimp [K]
    nlinarith
  refine le_trans ?_ hb
  calc
    _ ≤ (K * b ^ (1/24 : ℝ))^3 * b ^ (-(1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlag 3)
        (Real.rpow_nonneg hb0.le _)
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hb0.le, ← Real.rpow_add hb0]
      norm_num

/-- A threshold on the fine depth absorbs the lag and the initial chord error;
the bound is uniform over the strength interval at that depth. -/
theorem fine_threshold (H L K C δ : ℝ) (hH : 1 ≤ H) (hL : 0 < L) (hK : 0 < K)
    (hC : 0 < C) (hδ : 0 < δ) (i : ℕ) :
    ∃ k₀ > i, ∀ k ≥ k₀, ∀ b ≥ (H+k)/L, b ≤ L*(H+k) →
      i < k-Cal.bumpLag b ∧
      K * (H+k)^(5/4 : ℝ) * (C*(1+(Cal.bumpLag b : ℝ))^3*spinNoise b^3) ≤ δ := by
  let S := K*C*L^(5/4 : ℝ)
  have hS : 0 < S := mul_pos (mul_pos hK hC) (Real.rpow_pos_of_pos hL _)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    (eventually_initial_le (lt_min one_pos (div_pos hδ hS)))
  let Z := max (max (3:ℝ) b₀) ((4*L)^2 + 1)
  let k₀ : ℕ := max (2*i+2) (max ⌈L*Z⌉₊ ⌈H⌉₊)
  refine ⟨k₀, by dsimp [k₀]; omega, fun k hk b hb hbu => ?_⟩
  have hk' : (L*Z) ≤ k := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have hZ : Z ≤ b := by
    refine (le_div_iff₀ hL).mpr ?_ |>.trans hb
    linarith
  have hb3 : 3 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hZ
  have hb0 : 0 < b := by linarith
  have hlag := (hb₀ b (((le_max_right _ _).trans (le_max_left _ _)).trans hZ)).trans
    (min_le_left _ _)
  have hlag' : (1+(Cal.bumpLag b : ℝ))^3 ≤ b^(1/4 : ℝ) := by
    rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hb0 _),
      one_mul] at hlag
    exact hlag
  have hsmall : 4 * (1+(Cal.bumpLag b : ℝ)) * L ≤ b := by
    have hn : (1:ℝ) ≤ 1 + (Cal.bumpLag b : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have ha : 1+(Cal.bumpLag b : ℝ) ≤ (1+(Cal.bumpLag b : ℝ))^3 := by
      simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 3)
    have hs : b^(1/4 : ℝ) ≤ Real.sqrt b := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsL : 4*L ≤ Real.sqrt b :=
      Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right zero_le_one).trans
        ((le_max_right _ _).trans hZ))
    have hs0 := mul_le_mul (ha.trans (hlag'.trans hs)) hsL (by positivity)
      (Real.sqrt_nonneg b)
    rw [Real.mul_self_sqrt hb0.le] at hs0
    nlinarith
  have hlgk : 4 * (Cal.bumpLag b : ℝ) ≤ H+k := by
    have hh := (le_div_iff₀ hL).mpr (hsmall.trans hbu)
    rw [mul_div_cancel_left₀ _ hL.ne'] at hh
    linarith
  have hHk : H ≤ (k:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hk)
  constructor
  · have hki : 2*i+2 ≤ k := (le_max_left _ _).trans hk
    have hlg : 2 * Cal.bumpLag b ≤ k := by
      exact_mod_cast (show 2*(Cal.bumpLag b : ℝ) ≤ k by linarith)
    omega
  · have hn : (H+k)^(5/4 : ℝ) ≤ (L*b)^(5/4 : ℝ) := by
      refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
      simpa only [mul_comm L b] using (div_le_iff₀ hL).mp hb
    have hnoise : spinNoise b^3 = b^(-(3/2 : ℝ)) := by
      rw [spinNoise, Real.sqrt_eq_rpow, ← Real.rpow_neg hb0.le, ← Real.rpow_mul_natCast hb0.le]
      norm_num
    calc
      _ ≤ K * (L*b)^(5/4 : ℝ) * (C*(1+(Cal.bumpLag b : ℝ))^3*spinNoise b^3) := by
        rw [hnoise]
        gcongr
      _ = S * ((1+(Cal.bumpLag b : ℝ))^3 * b^(-(1/4 : ℝ))) := by
        rw [Real.mul_rpow hL.le hb0.le, hnoise]
        dsimp [S]
        calc
          _ = K*C*L^(5/4 : ℝ) * ((1+(Cal.bumpLag b : ℝ))^3 *
                (b^(5/4 : ℝ) * b^(-(3/2 : ℝ)))) := by ring
          _ = _ := by rw [← Real.rpow_add hb0]; norm_num
      _ ≤ S * (δ/S) := mul_le_mul_of_nonneg_left
        ((hb₀ b (((le_max_right _ _).trans (le_max_left _ _)).trans hZ)).trans
          (min_le_right _ _)) hS.le
      _ = δ := mul_div_cancel₀ _ hS.ne'

/-- The source terms are dominated by a summable exponential over the depths. -/
theorem exists_failure_tail (H K α : ℝ) (hH : 1 ≤ H) (hK : 0 < K) (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (i : ℕ) (S : Finset ℕ), (∀ d ∈ S, i ≤ d) →
      ∑ d ∈ S, 4*K*(H+d)^(5/4 : ℝ)*Real.exp (-α*(H+d)) ≤
        C*Real.exp (-c*(H+i)) := by
  obtain ⟨M, hM, hpow⟩ := CalScalarRelativeTail.exists_rpow_mul_exp_le (5/4) (α/2)
    (by norm_num) (half_pos hα)
  let a := α/2
  have ha : 0 < a := half_pos hα
  let m := (1-Real.exp (-a))⁻¹
  have hm : 0 < m := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)))
  refine ⟨4*K*M*m, a, by positivity, ha, fun i S hS => ?_⟩
  calc
    _ ≤ ∑ d ∈ S, (4*K*M)*Real.exp (-a*(H+d)) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have h₁ : 1 ≤ H + (d:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      set x : ℝ := H+(d:ℝ)
      have he : -α*x = -a*x + -a*x := by dsimp [a]; ring
      rw [he, Real.exp_add, ← mul_assoc, mul_assoc (4*K)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (hpow _ (zero_le_one.trans h₁)) (by positivity)
    _ = (4*K*M) * ∑ d ∈ S, Real.exp (-a*(H+d)) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_assoc (4*K*M) m]
      exact mul_le_mul_of_nonneg_left (sum_exp_depth_le ha S hS) (by positivity)

/-- The square root of a failure probability after the exponential envelope is imposed. -/
theorem failure_root_le {c L b x : ℝ} (hc : 0 < c) (hb : x/L ≤ b) :
    (ENNReal.ofReal (2*Real.exp (-(c/2)*b)))^(1/2 : ℝ) ≤
      ENNReal.ofReal (2*Real.exp (-(c/(4*L))*x)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ) ≤ 1/2)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
  have h₂ : (2 : ℝ)^(1/2 : ℝ) ≤ 2 :=
    Real.rpow_le_self_of_one_le one_le_two (by norm_num)
  refine mul_le_mul h₂ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
  have hh : -(c/4)*b ≤ -(c/4)*(x/L) :=
    mul_le_mul_of_nonpos_left hb (by linarith)
  convert hh using 1 <;> ring

end SigmaModel.TiltIntermediate
