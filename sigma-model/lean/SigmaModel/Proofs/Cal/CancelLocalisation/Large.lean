module

public import SigmaModel.Defs.Cal.Averages
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The scales at strong coupling, P2:L4889–4928 (for `CalCancelLocalisation`)

The patch radius is `⌈D log(2+b)⌉` and the chord size `b^(-1/4)`. This file collects what
holds for all large `b`.
-/

public section

open Filter Topology

namespace SigmaModel.CalCancelLocalisation

open Cal

/-- A square root is eventually below half of its argument. -/
theorem eventually_sqrt_le (K : ℝ) :
    ∀ᶠ b : ℝ in atTop, K * Real.sqrt (2+b) ≤ b/2 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (16*K^2)] with b h2 hK
  have h0 : 0 ≤ 2+b := by linarith
  have hs := Real.mul_self_sqrt h0
  have hs0 := Real.sqrt_nonneg (2+b)
  have h4 : 4*K ≤ Real.sqrt (2+b) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 hs0]

/-- The logarithmic scale is below a quarter power. -/
theorem logScale_le {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ logScale b ∧ logScale b ≤ 4 * Real.sqrt (Real.sqrt (2+b)) ∧
      1 ≤ Real.sqrt (Real.sqrt (2+b)) := by
  have h0 : 0 ≤ 2+b := by linarith
  refine ⟨Real.log_nonneg (by linarith), ?_, ?_⟩
  · have h := Real.log_le_rpow_div h0 (show (0:ℝ) < 1/4 by norm_num)
    have he : Real.sqrt (Real.sqrt (2+b)) = (2+b)^(1/4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
      norm_num
    rw [he]
    unfold logScale
    linarith
  · rw [Real.one_le_sqrt, Real.one_le_sqrt]
    linarith

/-- The lag of the recursion is below any fraction of the stiffness. -/
theorem eventually_lag (K Dlag : ℝ) (hK : 0 ≤ K) (hD : 0 < Dlag) :
    ∀ᶠ b : ℝ in atTop,
      K * ((⌈Dlag*logScale b + logScale b^2⌉₊ : ℝ) + 1) ≤ b/2 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_sqrt_le (K*(4*Dlag+18))] with b hb h
  obtain ⟨hL0, hL, h1⟩ := logScale_le hb
  set q := Real.sqrt (Real.sqrt (2+b)) with hq
  have hq2 : q^2 = Real.sqrt (2+b) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Dlag*logScale b + logScale b^2 by positivity)
  have h2 : Dlag*logScale b ≤ 4*Dlag*q^2 := by
    have h3 : q ≤ q^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (hL.trans (show 4*q ≤ 4*q^2 by linarith)) hD.le]
  have h4 : logScale b^2 ≤ 16*q^2 := by
    have := pow_le_pow_left₀ hL0 hL 2
    nlinarith
  have h5 : (⌈Dlag*logScale b + logScale b^2⌉₊ : ℝ) + 1 ≤ (4*Dlag+18)*Real.sqrt (2+b) := by
    have : 1 ≤ q^2 := one_le_pow₀ h1
    rw [← hq2]
    nlinarith
  refine (mul_le_mul_of_nonneg_left h5 hK).trans ?_
  rw [← mul_assoc]
  exact h

/-- The area of the patch is below the stiffness. -/
theorem eventually_area (Dpatch : ℝ) (hD : 0 < Dpatch) :
    ∀ᶠ b : ℝ in atTop, (2*(⌈Dpatch*logScale b⌉₊ : ℝ) + 1)^2 ≤ b := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_sqrt_le ((8*Dpatch+3)^2)] with b hb h
  obtain ⟨hL0, hL, h1⟩ := logScale_le hb
  set q := Real.sqrt (Real.sqrt (2+b)) with hq
  have hq2 : q^2 = Real.sqrt (2+b) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Dpatch*logScale b by positivity)
  have h2 : 2*(⌈Dpatch*logScale b⌉₊ : ℝ) + 1 ≤ (8*Dpatch+3)*q := by
    nlinarith [mul_le_mul_of_nonneg_left hL hD.le]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, hq2] at h3
  linarith

/-- A power against an exponential of the argument. -/
theorem eventually_pow_exp (M c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, b^(M+1) * Real.exp (-c*(b/2)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M+1) (c/2) (by positivity))
  filter_upwards [h.eventually_le_const (show (0:ℝ) < 1 by norm_num)] with b hb
  rwa [show -c*(b/2) = -(c/2)*b by ring]

/-- A power against an exponential of the square root. -/
theorem eventually_pow_exp_sqrt (M c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, b^(M+1) * Real.exp (-c*(Real.sqrt b/2)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(M+1)) (c/2)
    (by positivity)).comp Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    h.eventually_le_const (show (0:ℝ) < 1 by norm_num)] with b h0 hb
  simp only [Function.comp_apply] at hb
  have he : Real.sqrt b^(2*(M+1)) = b^(M+1) := by
    rw [Real.rpow_mul (Real.sqrt_nonneg b), Real.rpow_two, Real.sq_sqrt h0]
  rwa [he, show -(c/2)*Real.sqrt b = -c*(Real.sqrt b/2) by ring] at hb

/-- The exponential of a multiple of the patch radius is a negative power. -/
theorem exp_radius_le {b c D : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) (hD : 0 ≤ D) :
    Real.exp (-c*(⌈D*logScale b⌉₊ : ℝ)) ≤ b^(-(c*D)) := by
  have h0 : 0 < b := by linarith
  have h1 : Real.log b ≤ logScale b := Real.log_le_log h0 (by linarith)
  have h2 : D*Real.log b ≤ (⌈D*logScale b⌉₊ : ℝ) :=
    (mul_le_mul_of_nonneg_left h1 hD).trans (Nat.le_ceil _)
  rw [Real.rpow_def_of_pos h0, Real.exp_le_exp]
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- The smallness of the chords and the size of the patch at strong coupling. -/
theorem eventually_small (κ δ₀ CT bh Dpatch : ℝ) (hκ : 0 < κ) (hδ : 0 < δ₀)
    (hD : 0 < Dpatch) :
    ∀ᶠ b : ℝ in atTop,
      40 ≤ ⌈Dpatch*logScale b⌉₊ ∧ 3*b^(-(1/4 : ℝ)) ≤ κ ∧ b^(-(1/4 : ℝ)) ≤ δ₀ ∧
      CT*(b^(-(1/4 : ℝ)))^2 ≤ 1/16 ∧ bh ≤ b/2 ∧ 1 ≤ b := by
  have hε : Tendsto (fun b : ℝ => b^(-(1/4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hL : Tendsto (fun b : ℝ => Dpatch*logScale b) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)).const_mul_atTop
      hD
  have h1 : Tendsto (fun b : ℝ => 3*b^(-(1/4 : ℝ))) atTop (𝓝 0) := by
    simpa using hε.const_mul 3
  have h2 : Tendsto (fun b : ℝ => CT*(b^(-(1/4 : ℝ)))^2) atTop (𝓝 0) := by
    simpa using (hε.pow 2).const_mul CT
  filter_upwards [hL.eventually_ge_atTop 40, h1.eventually_le_const hκ,
    hε.eventually_le_const hδ, h2.eventually_le_const (show (0:ℝ) < 1/16 by norm_num),
    eventually_ge_atTop (2*bh), eventually_ge_atTop (1 : ℝ)] with b a1 a2 a3 a4 a5 a6
  refine ⟨?_, a2, a3, a4, by linarith, a6⟩
  exact_mod_cast a1.trans (Nat.le_ceil _)

/-- All the smallness of the error terms. -/
theorem large_bounds (κ δ₀ CT cT bh c ch ce K M Dpatch Dlag : ℝ) (P : ℕ) (hκ : 0 < κ)
    (hδ : 0 < δ₀) (hcT : 0 < cT) (hc : 0 < c) (hch : 0 < ch) (hce : 0 < ce) (hK : 0 ≤ K)
    (hD : 0 < Dpatch) (hDl : 0 < Dlag) (hD1 : M + P ≤ c*Dpatch) (hD2 : M + 2 ≤ ce*Dpatch/5) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b, b₀ ≤ b →
      let m := ⌈Dpatch*logScale b⌉₊
      let ε := b^(-(1/4 : ℝ))
      40 ≤ m ∧ 3*ε ≤ κ ∧ ε ≤ δ₀ ∧ CT*ε^2 ≤ 1/16 ∧ bh ≤ b/2 ∧ 1 ≤ b ∧
      K * ((⌈Dlag*logScale b + logScale b^2⌉₊ : ℝ) + 1) ≤ b/2 ∧
      b^P * Real.exp (-c*m) ≤ b^(-M) ∧
      (2*(m : ℝ)+1)^2 * Real.exp (-ch*(b/2)) ≤ b^(-M) ∧
      (2*(m : ℝ)+1)^2 * Real.exp (-cT*(Real.sqrt b/2)) ≤ b^(-M) ∧
      b * (2*(m : ℝ)+1)^2 * Real.exp (-ce*((m/5 : ℕ) : ℝ)) ≤ Real.exp ce * b^(-M) := by
  obtain ⟨b₀, h⟩ := eventually_atTop.1
    ((eventually_small κ δ₀ CT bh Dpatch hκ hδ hD).and <| (eventually_lag K Dlag hK hDl).and <|
      (eventually_area Dpatch hD).and <| (eventually_pow_exp M ch hch).and
      (eventually_pow_exp_sqrt M cT hcT))
  refine ⟨max 1 b₀, le_max_left _ _, fun b hb => ?_⟩
  intro m ε
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, hlag, harea, hexp, hsqrt⟩ := h b ((le_max_right _ _).trans hb)
  have h0 : 0 < b := by linarith
  have hM : 0 ≤ b^(-M) := Real.rpow_nonneg h0.le _
  have small : ∀ x : ℝ, 0 ≤ x → b^(M+1)*x ≤ 1 → (2*(m : ℝ)+1)^2*x ≤ b^(-M) := by
    intro x hx h1
    refine (mul_le_mul_of_nonneg_right harea hx).trans ?_
    have he : b = b^(-M) * b^(M+1) := by
      rw [← Real.rpow_add h0]
      norm_num
    calc b*x = b^(-M) * (b^(M+1)*x) := by rw [← mul_assoc, ← he]
      _ ≤ b^(-M) * 1 := mul_le_mul_of_nonneg_left h1 hM
      _ = b^(-M) := mul_one _
  refine ⟨a1, a2, a3, a4, a5, a6, hlag, ?_, small _ (Real.exp_nonneg _) hexp,
    small _ (Real.exp_nonneg _) hsqrt, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (exp_radius_le a6 hc.le hD.le)
      (pow_nonneg h0.le P)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le a6 (by linarith)
  · have h5 : (m : ℝ)/5 - 1 ≤ ((m/5 : ℕ) : ℝ) := by
      have h6 : m ≤ 5*(m/5) + 5 := by omega
      have h7 : (m : ℝ) ≤ 5*((m/5 : ℕ) : ℝ) + 5 := by exact_mod_cast h6
      linarith
    have h8 : Real.exp (-ce*((m/5 : ℕ) : ℝ)) ≤ Real.exp ce * b^(-(ce*Dpatch/5)) := by
      have h9 := exp_radius_le (c := ce/5) a6 (by positivity) hD.le
      rw [show ce/5*Dpatch = ce*Dpatch/5 by ring] at h9
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 (Real.exp_nonneg ce))
      rw [← Real.exp_add, Real.exp_le_exp]
      change -ce*((m/5 : ℕ) : ℝ) ≤ ce + -(ce/5)*(m : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left h5 hce.le]
    have h10 : b * (2*(m : ℝ)+1)^2 ≤ b^(2 : ℝ) := by
      rw [Real.rpow_two, sq b]
      exact mul_le_mul_of_nonneg_left harea h0.le
    refine (mul_le_mul h10 h8 (Real.exp_nonneg _) (Real.rpow_nonneg h0.le _)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add h0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le a6 (by linarith))
      (Real.exp_nonneg _)

end SigmaModel.CalCancelLocalisation
