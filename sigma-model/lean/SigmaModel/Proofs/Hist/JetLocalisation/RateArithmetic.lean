module

public import SigmaModel.Proofs.Hist.JetLocalisation.LocalisationSquare
import all SigmaModel.Proofs.Hist.Insertion.Smallness

/-! Uniform rates for one logarithmic short cutoff, P2:L2269–2275 and P2:L2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist HistoryInsertionSmallness Filter

/-- Growth and reserved drop can be required at the same threshold. -/
theorem short_scale_eventually (B : ℝ) (Q : ℕ) {v c : ℝ} (hB : 0 < B)
    (hQ : 1 ≤ Q) (hv : 0 < v) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ b in atTop, 0 < logarithmic B Q b ∧ K / logarithmic B Q b ≤ v ∧
      16 * v ≤ c * b / logarithmic B Q b := by
  have hthr := threshold (B * (32 * v)) Q 0 1 hc
  filter_upwards [hthr, eventually_ge_atTop (Real.exp (max 0 (K / (B * v))))] with b ht hb
  have hb1 : 1 ≤ b := (Real.one_le_exp (le_max_left _ _)).trans hb
  have hlog : max 0 (K / (B * v)) ≤ Real.log b := by
    rw [← Real.log_exp (max 0 (K / (B * v)))]
    exact Real.log_le_log (Real.exp_pos _) hb
  have hbase : 1 ≤ 1 + Real.log b := by linarith [Real.log_nonneg hb1]
  have hpow : 1 + Real.log b ≤ (1 + Real.log b) ^ Q := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase hQ
  let M := logarithmic B Q b
  have hM : 0 < M := mul_pos hB (pow_pos (zero_lt_one.trans_le hbase) _)
  have hK : K ≤ B * v * (1 + Real.log b) ^ Q := by
    rw [mul_comm, ← div_le_iff₀ (mul_pos hB hv)]
    linarith [le_max_right 0 (K / (B * v))]
  have ht' : 32 * v * M ≤ c / 2 * b := by
    calc
      32 * v * M = logarithmic (B * (32 * v)) Q b := by unfold M logarithmic; ring
      _ ≤ _ := by simpa only [add_zero] using ht.1
  refine ⟨hM, (div_le_iff₀ hM).mpr ?_, (le_div_iff₀ hM).mpr ?_⟩
  · calc K ≤ B * v * (1 + Real.log b) ^ Q := hK
         _ = v * M := by unfold M logarithmic; ring
  · nlinarith [mul_nonneg hv.le hM.le]

theorem logarithmic_mono {B₀ B b : ℝ} {Q₀ Q : ℕ} (hB₀ : 0 ≤ B₀)
    (hB : B₀ ≤ B) (hQ : Q₀ ≤ Q) (hb : 1 ≤ b) :
    logarithmic B₀ Q₀ b ≤ logarithmic B Q b := by
  have h : 1 ≤ 1 + Real.log b := by linarith [Real.log_nonneg hb]
  exact mul_le_mul hB (pow_le_pow_right₀ h hQ) (pow_nonneg (zero_le_one.trans h) _)
    (hB₀.trans hB)

/-- Comparing exponential factors after reserving the spatial rate. -/
theorem exp_product_rate {x y z t : ℝ} (h : x + y - z ≤ t) :
    Real.exp x * Real.exp y * Real.exp (-z) ≤ Real.exp t := by
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The common power of the strength absorbs the lower powers in the estimates. -/
theorem prefactor_mono {K B p q b : ℝ} {N Q : ℕ}
    (hK : 0 ≤ K) (hB : K ≤ B) (hb : 1 ≤ b) (hN : N ≤ Q) (hp : p ≤ q) :
    K * b ^ N * Real.exp p ≤ B * b ^ Q * Real.exp q := by
  have hb₀ := zero_le_one.trans hb
  exact mul_le_mul (mul_le_mul hB (pow_le_pow_right₀ hb hN) (pow_nonneg hb₀ _) (hK.trans hB))
    (Real.exp_le_exp.mpr hp) (Real.exp_nonneg _) (mul_nonneg (hK.trans hB) (pow_nonneg hb₀ _))

end SigmaModel.HistoryJetLocalisation
