module

public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Hist.BirthRates.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `HistoryWordSum.Stmt` from `HistoryWordCount.Stmt` (e.hist.sum, P2:L2037–2040)

The words through `x` with `k` failures have mass at most `e^{Mk}` and satisfy
`diam S_g ≤ M k`, with `M` polylogarithmic in `b`. Since `M = o(b)` the sum over `k ≥ 1` is a
geometric series.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.HistoryWordSum

open Hist Compact

/-- A polylogarithm is eventually below any positive multiple of its argument. -/
private theorem eventually_polylog_le (B : ℝ) (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, B * (1 + Real.log b) ^ Q ≤ ε * b := by
  have h1 : ∀ᶠ b : ℝ in atTop, ‖Real.log b ^ Q‖ ≤ ε / (|B| * 2 ^ Q + 1) * ‖id b‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := Q)).def (by positivity)
  filter_upwards [h1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (0 : ℝ)] with b h hl hb
  have hl0 : 0 ≤ Real.log b := by linarith
  rw [Real.norm_of_nonneg (pow_nonneg hl0 _), id_eq, Real.norm_of_nonneg hb] at h
  have h2 : (1 + Real.log b) ^ Q ≤ 2 ^ Q * Real.log b ^ Q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  calc B * (1 + Real.log b) ^ Q ≤ |B| * (1 + Real.log b) ^ Q :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg (by linarith) _)
    _ ≤ |B| * (2 ^ Q * Real.log b ^ Q) := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
    _ = (|B| * 2 ^ Q) * Real.log b ^ Q := by ring
    _ ≤ (|B| * 2 ^ Q + 1) * (ε / (|B| * 2 ^ Q + 1) * b) :=
        mul_le_mul (by linarith) h (pow_nonneg hl0 _) (by positivity)
    _ = ε * b := by
        have : |B| * 2 ^ Q + 1 ≠ 0 := by positivity
        field_simp

/-- The geometric series over the number of failures. -/
private theorem tsum_exp_le {a : ℝ} (ha : Real.log 2 ≤ a) :
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (-a * (k + 1 : ℕ))) ≤
      ENNReal.ofReal (2 * Real.exp (-a)) := by
  set q := Real.exp (-a) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq2 : q ≤ 1 / 2 := by
    have h := Real.exp_le_exp.mpr (neg_le_neg ha)
    rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos, ← hq] at h
    simpa using h
  have hterm : ∀ k : ℕ, Real.exp (-a * (k + 1 : ℕ)) = q * q ^ k := by
    intro k
    rw [← pow_succ', hq, ← Real.exp_nat_mul, mul_comm]
  have hs : Summable fun k : ℕ => q * q ^ k :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left q
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hq0 (pow_nonneg hq0 k)) hs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hq0
  rw [inv_le_comm₀ (by linarith) two_pos]
  linarith

end SigmaModel.HistoryWordSum

namespace SigmaModel

open Hist Compact HistoryWordSum

/-- e.hist.sum (P2:L2037–2040), from the word count `HistoryWordCount` (P2:L2022–2036). -/
theorem HistoryWordSum.proof_of (hcount : HistoryWordCount.Stmt) : HistoryWordSum.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcP p c' hp hc'
  obtain ⟨B, Q, b₁, hB, hb₁, H⟩ := hcount n hn C P c₀ cPath hC hc₀ hcP
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.mp
    (eventually_polylog_le B Q (ε := c' / (4 * (p + 1))) (by positivity))
  refine ⟨1, max (max b₁ b₂) (4 * (p + Real.log 2) / c'), one_pos,
    hb₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hprop hsmooth x
  obtain ⟨hmass, hsize⟩ := H R hR X Y J d
    ((le_max_left _ _).trans ((le_max_left _ _).trans hb)) hprop hsmooth
  set M := logarithmic B Q d.b with hM
  set a := c' * d.b - p - (p + 1) * M with ha
  have hpoly : (p + 1) * M ≤ c' * d.b / 4 := by
    have h := hb₂ d.b ((le_max_right _ _).trans ((le_max_left _ _).trans hb))
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ p + 1 by linarith)
    refine h'.trans_eq ?_
    have : p + 1 ≠ 0 := by positivity
    field_simp
  have hbig : p + Real.log 2 ≤ c' * d.b / 4 := by
    have h := (div_le_iff₀ hc').mp ((le_max_right _ _).trans hb)
    linarith
  have haL : c' * d.b / 2 + Real.log 2 ≤ a := by
    rw [ha]
    linarith
  have hb0 : 0 ≤ d.b := zero_le_one.trans hprop.positive.2.1
  have hlog2 : Real.log 2 ≤ a := by
    have : 0 ≤ c' * d.b / 2 := by
      have := mul_nonneg hc'.le hb0
      linarith
    linarith
  set μ := historyReference (rules := d.rules) (budget := d.budget) d.cap with hμ
  set f : d.Word → ℝ≥0∞ := fun g => ENNReal.ofReal
    (Real.exp (-c' * d.b * g.1.count + p * (g.1.count + setDiameter g.sites))) with hf
  -- the histories through `x`, sorted by the number of failures
  set A : ℕ → Set d.Word := fun k =>
    {g | g.IsHistory d.cap ∧ x ∈ g.sites ∧ g.1.count = k + 1} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    HistoryBirthRates.measurableSet_isHistory.inter
      (HistoryBirthRates.measurableSet_shape fun s =>
        x ∈ s.1.biUnion (fun j => (d.rules j).patch) ∧ s.count = k + 1)
  have hcover : ∀ᵐ g ∂μ, g ∈ {g : d.Word | x ∈ g.sites} → g ∈ ⋃ k, A k := by
    have h : ∀ᵐ g ∂μ, g.IsHistory d.cap :=
      ae_restrict_mem HistoryBirthRates.measurableSet_isHistory
    filter_upwards [h] with g hg hx
    have hk : 1 ≤ g.1.count := by
      obtain ⟨j, hj⟩ := hg.2.1.1
      obtain ⟨i, hi, -⟩ := Finset.mem_image.mp hj
      exact Finset.card_pos.mpr ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨g.1.count - 1, hg, hx, by omega⟩
  have hpiece : ∀ k, ∫⁻ g in A k, f g ∂μ ≤ ENNReal.ofReal (Real.exp (-a * (k + 1 : ℕ))) := by
    intro k
    have hbound : ∀ g ∈ A k, f g ≤ ENNReal.ofReal
        (Real.exp (-c' * d.b * (k + 1 : ℕ) + p * ((k + 1 : ℕ) + M * (k + 1 : ℕ)))) := by
      rintro g ⟨hg, -, hk⟩
      have h := (hsize g hg).2.1
      rw [hk] at h
      have hdiam : (setDiameter g.sites : ℝ) ≤ M * (k + 1 : ℕ) := by
        refine le_trans ?_ h
        exact_mod_cast Nat.le_add_left _ _
      simp only [hf, hk]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiam) hp)))
    have hm : μ (A k) ≤ ENNReal.ofReal (Real.exp (M * (k + 1 : ℕ))) :=
      (measure_mono fun g hg => hg.2).trans (hmass x (k + 1) (Nat.succ_pos k))
    refine (setLIntegral_mono measurable_const hbound).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right hm _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ha]
    congr 2
    ring
  calc ∫⁻ g in {g : d.Word | x ∈ g.sites}, f g ∂μ
      ≤ ∫⁻ g in ⋃ k, A k, f g ∂μ := lintegral_mono_set' hcover
    _ ≤ ∑' k, ∫⁻ g in A k, f g ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-a * (k + 1 : ℕ))) := ENNReal.tsum_le_tsum hpiece
    _ ≤ ENNReal.ofReal (2 * Real.exp (-a)) := tsum_exp_le hlog2
    _ ≤ ENNReal.ofReal (1 * Real.exp (-c' * d.b / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_mul]
        have h : Real.exp (-a) ≤ Real.exp (-c' * d.b / 2) * (1 / 2) := by
          rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log two_pos, one_div], ← Real.exp_add, Real.exp_le_exp]
          linarith
        linarith

end SigmaModel
