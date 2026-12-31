module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Corollary 1.2 of the SHF paper: counting the bad disks

Source: `paper-shf/sections/06-fluctuations.tex:204` (Step 1 of the proof of Corollary 1.2): "each
disk has a mass below `e^{γ_*T - zA_*(T)}` with probability at most `C/z`. By Markov's inequality
the number of such disks exceeds half the number of the squares with probability at most `2C/z`,
and otherwise the mass of `B_q` is at least …"

* `markov_one`: `P[‖f‖ ≥ b] ≤ ‖f‖₁ / b`;
* `prob_many_bad_le`: if each of the events `B_j`, `j ∈ S`, has probability at most `p`, then
  the probability that at least half of them occur is at most `2p`;
* `le_mass_of_abs_lt`: a disk whose log-mass `log(T⁻¹ m)` is within `εT` of `γT`, with
  `γ + ε < 0`, has mass `m ≥ T e^{(γ - ε)T}` (the bound excludes `m = 0` and `m = ∞`, where
  `log (T⁻¹ m).toReal = 0`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF.LargeDisksProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Markov's inequality in `L¹`: `P[‖f‖ ≥ b] ≤ ‖f‖₁ / b`. -/
theorem markov_one {f : Ω → ℝ} {A b : ℝ} (hb : 0 < b)
    (hf : eLpNorm f (ENNReal.ofReal 1) P ≤ ENNReal.ofReal A) :
    P {ω | ENNReal.ofReal b ≤ ‖f ω‖ₑ} ≤ ENNReal.ofReal (A / b) := by
  have h := mul_meas_ge_le_pow_eLpNorm' P (p := ENNReal.ofReal 1) (by simp) (by simp) (f := f)
    (ENNReal.ofReal b)
  simp only [ENNReal.ofReal_one, ENNReal.toReal_one, ENNReal.rpow_one] at h
  rw [ENNReal.ofReal_one] at hf
  rw [ENNReal.ofReal_div_of_pos hb, ENNReal.le_div_iff_mul_le (by simp [hb]) (by simp), mul_comm]
  exact h.trans hf

open Classical in
/-- **At least half of the bad events occur with probability at most `2p`.** -/
theorem prob_many_bad_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (B : ι → Set Ω)
    (hB : ∀ j, MeasurableSet (B j)) {p : ℝ} (hBp : ∀ j ∈ S, P (B j) ≤ ENNReal.ofReal p) :
    P {ω | S.card ≤ 2 * (S.filter fun j => ω ∈ B j).card} ≤ ENNReal.ofReal (2 * p) := by
  set f : Ω → ℝ≥0∞ := fun ω => ∑ j ∈ S, (B j).indicator (fun _ => (1 : ℝ≥0∞)) ω with hfdef
  have hf_card (ω : Ω) : f ω = ((S.filter fun j => ω ∈ B j).card : ℝ≥0∞) := by
    simp only [hfdef, Set.indicator_apply, Finset.sum_boole]
  have hfm : Measurable f :=
    Finset.measurable_sum _ fun j _ => measurable_const.indicator (hB j)
  have hint : ∫⁻ ω, 2 * f ω ∂P ≤ 2 * (S.card * ENNReal.ofReal p) := by
    rw [lintegral_const_mul _ hfm, hfdef, lintegral_finsetSum _
      fun j _ => measurable_const.indicator (hB j)]
    gcongr
    calc ∑ j ∈ S, ∫⁻ ω, (B j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
        = ∑ j ∈ S, P (B j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_const (hB j), one_mul]
      _ ≤ ∑ _j ∈ S, ENNReal.ofReal p := Finset.sum_le_sum hBp
      _ = S.card * ENNReal.ofReal p := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : {ω | S.card ≤ 2 * (S.filter fun j => ω ∈ B j).card} ⊆
      {ω | (S.card : ℝ≥0∞) ≤ 2 * f ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hf_card]
    exact_mod_cast hω
  have hM := mul_meas_ge_le_lintegral₀ (μ := P) (hfm.const_mul 2).aemeasurable (S.card : ℝ≥0∞)
  have hc0 : (S.card : ℝ≥0∞) ≠ 0 := by simp [hS.ne_empty]
  have hct : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.mul_le_mul_iff_right hc0 hct]
  calc (S.card : ℝ≥0∞) * P {ω | (S.card : ℝ≥0∞) ≤ 2 * f ω} ≤ 2 * (S.card * ENNReal.ofReal p) :=
        hM.trans hint
    _ = S.card * ENNReal.ofReal (2 * p) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      ring

/-- **A good disk has a large mass.** If `|log(T⁻¹ m) - γT| < εT` with `γ + ε < 0`, then
`m ≥ T e^{(γ - ε)T}`. -/
theorem le_mass_of_abs_lt {T γ ε : ℝ} {m : ℝ≥0∞} (hT : 0 < T) (hneg : γ + ε < 0)
    (h : |Real.log (ENNReal.ofReal T⁻¹ * m).toReal - γ * T| < ε * T) :
    ENNReal.ofReal (T * Real.exp ((γ - ε) * T)) ≤ m := by
  set x := (ENNReal.ofReal T⁻¹ * m).toReal with hx
  have hx' : x = T⁻¹ * m.toReal := by
    rw [hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hT.le)]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hlog : Real.log x < 0 := by nlinarith
  have hx0 : 0 < x := by
    rcases (ENNReal.toReal_nonneg : 0 ≤ (ENNReal.ofReal T⁻¹ * m).toReal).lt_or_eq with h0 | h0
    · exact h0
    · rw [← hx] at h0
      rw [← h0, Real.log_zero] at hlog
      exact absurd hlog (lt_irrefl 0)
  have hexp : Real.exp ((γ - ε) * T) ≤ x := by
    rw [← Real.exp_log hx0]
    exact Real.exp_le_exp.2 (by nlinarith)
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have : m.toReal = T * x := by rw [hx']; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hexp hT.le

end KPZ.SHF.LargeDisksProof
