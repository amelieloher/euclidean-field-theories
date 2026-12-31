module

public import YMFlow.M2.Proofs.Comparison.PsiLip
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Laplace.Laplace01
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# p.comparison: the thresholds in `β`

The conditions "for `β_m` large enough" of the proof (`GoodBeta`): powers of `log β` against each other and
against powers of `β`, the decay `exp(-κ (log β)⁴/(1 + (log β)²))` against powers of `β`, and the side of the
torus (Statement 2.13) against `(log β)^6`. `good_beta`: all hold for `β` beyond some `A₀`.
-/

public section

noncomputable section

open Filter

namespace YMFlow.M2.Proofs.Comparison

/-- A power of the logarithm is eventually at most any power. -/
theorem ev_polylog (K b ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, K * Real.log β ^ b ≤ β ^ ε := by
  have hc : 0 < 1 / (|K| + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop b hε).def hc, eventually_ge_atTop 1] with β hβ h1
  have hL : 0 ≤ Real.log β ^ b := Real.rpow_nonneg (Real.log_nonneg h1) _
  have hp : 0 ≤ β ^ ε := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg hp] at hβ
  calc K * Real.log β ^ b ≤ |K| * Real.log β ^ b := mul_le_mul_of_nonneg_right (le_abs_self K) hL
    _ ≤ |K| * (1 / (|K| + 1) * β ^ ε) := mul_le_mul_of_nonneg_left hβ (abs_nonneg K)
    _ = |K| / (|K| + 1) * β ^ ε := by ring
    _ ≤ 1 * β ^ ε := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = β ^ ε := one_mul _

/-- The decay factor at `ρ = (log β)⁴` is eventually at most any power of `β`. -/
theorem ev_decay (κ b : ℝ) (hκ : 0 < κ) :
    ∀ᶠ β : ℝ in atTop, decay κ (Real.log β ^ 4) β ≤ β ^ (-b) := by
  filter_upwards [YMFlow.Lib.Laplace.ev_log_ge (max 1 (2 * b / κ)), eventually_gt_atTop 0]
    with β hL hβ
  have hL1 : 1 ≤ Real.log β := le_trans (le_max_left _ _) hL
  have hL2 : 2 * b / κ ≤ Real.log β := le_trans (le_max_right _ _) hL
  rw [decay_eq, Real.rpow_def_of_pos hβ]
  refine Real.exp_le_exp.2 ?_
  set L := Real.log β
  have h1 : L ^ 2 / 2 ≤ L ^ 4 / (1 + L ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg L, sq_nonneg (L ^ 2 - 1), pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) hL1 2]
  have h2 : b * L ≤ κ * (L ^ 2 / 2) := by
    have : b ≤ κ * L / 2 := by rw [div_le_iff₀ hκ] at hL2; linarith
    nlinarith
  have h3 : κ * (L ^ 2 / 2) ≤ κ * (L ^ 4 / (1 + L ^ 2)) := mul_le_mul_of_nonneg_left h1 hκ.le
  rw [neg_div, mul_div_assoc]
  linarith

/-- The side of the torus against `(log β)^6`. -/
theorem ev_side6 (K₁ K₂ κN : ℝ) (hκN : 0 < κN) :
    ∀ᶠ β : ℝ in atTop, 2 * Real.log β ^ 6 + 3 < Real.exp (((β - K₁) / 2 - K₂) / κN) := by
  have h := Real.tendsto_log_atTop.eventually (YMFlow.Lib.Misc.ev_side
    (5 * Real.exp ((K₁ / 2 + K₂) / κN)) (1 / (2 * κN)) 6 (by positivity) (by norm_num))
  filter_upwards [h, YMFlow.Lib.Laplace.ev_log_ge 1, eventually_gt_atTop 0] with β h1 hL hβ
  rw [Real.exp_log hβ] at h1
  have e6 : Real.log β ^ (6 : ℝ) = Real.log β ^ 6 := by exact_mod_cast Real.rpow_natCast _ 6
  rw [e6] at h1
  have h6 : 1 ≤ Real.log β ^ 6 := one_le_pow₀ hL
  have hsplit : Real.exp (1 / (2 * κN) * β) =
      Real.exp ((K₁ / 2 + K₂) / κN) * Real.exp (((β - K₁) / 2 - K₂) / κN) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hsplit, mul_comm 5, mul_assoc] at h1
  have := lt_of_mul_lt_mul_left h1 (Real.exp_pos _).le
  linarith

/-- The conditions "for `β` large enough". -/
structure GoodBeta (D D₀ DE K₁ K₂ κN C₀ Cbar TA TP κT KA KP κ v ε₁ : ℝ) (n : ℕ) (β : ℝ) : Prop where
  g3 : 3 ≤ β
  gC0 : C₀ ≤ β
  gCbar : Cbar + K₁ ≤ β
  gHalf : 2 * K₁ ≤ β
  gH : (2 : ℝ) ^ (D₀ + 1) < β
  gL : 32 ≤ Real.log β
  gLD : (2 : ℝ) ^ (D + 1) ≤ Real.log β
  gB : 2 * Real.log β ^ 6 + 3 < Real.exp (((β - K₁) / 2 - K₂) / κN)
  gM1 : TA * (2 : ℝ) ^ (n + 3) * Real.log β ^ (D * (n + 3)) ≤ β
  gM2 : decay κT (Real.log β ^ 4) β ≤ β ^ (-(TP + 1 + v))
  gN : (3 ^ 4 * 4 : ℝ) ^ 2 * (2 : ℝ) ^ D * Real.log β ^ (32 + 4 * D) ≤ β ^ (ε₁ / 2)
  gO1 : 2 * KA * (2 : ℝ) ^ (n + 3) * Real.log β ^ (D * (n + 3)) ≤ β
  gO2 : decay κ (Real.log β ^ 4) β ≤ β ^ (-(KP + 1 + v))

theorem good_beta (D D₀ DE K₁ K₂ κN C₀ Cbar TA TP κT KA KP κ v ε₁ : ℝ) (n : ℕ) (hκN : 0 < κN)
    (hκT : 0 < κT) (hκ : 0 < κ) (hε₁ : 0 < ε₁) :
    ∃ A₀ : ℝ, ∀ β, A₀ ≤ β → GoodBeta D D₀ DE K₁ K₂ κN C₀ Cbar TA TP κT KA KP κ v ε₁ n β := by
  have h := (eventually_ge_atTop 3).and ((eventually_ge_atTop C₀).and
    ((eventually_ge_atTop (Cbar + K₁)).and ((eventually_ge_atTop (2 * K₁)).and
    ((eventually_gt_atTop ((2 : ℝ) ^ (D₀ + 1))).and ((YMFlow.Lib.Laplace.ev_log_ge 32).and
    ((YMFlow.Lib.Laplace.ev_log_ge ((2 : ℝ) ^ (D + 1))).and ((ev_side6 K₁ K₂ κN hκN).and
    (((ev_polylog (TA * (2 : ℝ) ^ (n + 3)) (D * (n + 3)) 1 one_pos)).and
    ((ev_decay κT (TP + 1 + v) hκT).and
    ((ev_polylog ((3 ^ 4 * 4 : ℝ) ^ 2 * (2 : ℝ) ^ D) (32 + 4 * D) (ε₁ / 2) (by positivity)).and
    ((ev_polylog (2 * KA * (2 : ℝ) ^ (n + 3)) (D * (n + 3)) 1 one_pos).and
    (ev_decay κ (KP + 1 + v) hκ))))))))))))
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 h
  refine ⟨A₀, fun β hβ => ?_⟩
  obtain ⟨g3, gC0, gCbar, gHalf, gH, gL, gLD, gB, gM1, gM2, gN, gO1, gO2⟩ := hA₀ β hβ
  rw [Real.rpow_one] at gM1 gO1
  exact ⟨g3, gC0, gCbar, gHalf, gH, gL, gLD, gB, gM1, gM2, gN, gO1, gO2⟩

end YMFlow.M2.Proofs.Comparison
