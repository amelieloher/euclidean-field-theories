module

import KPZ.Proofs.Sec11.GoodScales.Coordinates
public import KPZ.Statements.Sec11.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The two tail estimates and the measurable exceptions used in Lemma 11.14. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Confinement

/-- On a sufficiently large scale the window's stretched exponential tail is
bounded by the inverse square of the scale. -/
public theorem window_tail_le_inverse_square {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ N : ℝ, ∀ n ≥ N, 1 ≤ n → C * Real.exp (-((n ^ (1 / 50 : ℝ)) ^ c)) ≤ n ^ (-2 : ℝ) := by
  let a := (1 / 50 : ℝ) * c
  have ha : 0 < a := by dsimp [a]; positivity
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / a) 1 zero_lt_one).comp
    (tendsto_rpow_atTop ha)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const (inv_pos.mpr hC))
  refine ⟨N, fun n hn hn₁ => ?_⟩
  have hn₀ := zero_lt_one.trans_le hn₁
  have he := hN n hn
  change (n ^ a) ^ (2 / a) * Real.exp (-(1 : ℝ) * n ^ a) < C⁻¹ at he
  rw [← Real.rpow_mul hn₀.le, mul_div_cancel₀ _ ha.ne', neg_mul, one_mul] at he
  rw [← Real.rpow_mul hn₀.le]
  change C * Real.exp (-(n ^ a)) ≤ n ^ (-2 : ℝ)
  rw [Real.rpow_neg hn₀.le]
  have hpow : 0 < n ^ (2 : ℝ) := Real.rpow_pos_of_pos hn₀ _
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hpow).2
  calc
    _ = C * (n ^ (2 : ℝ) * Real.exp (-(n ^ a))) := by ring
    _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left he.le hC.le
    _ = 1 := mul_inv_cancel₀ hC.ne'

private def heightBad (b : ℝ) : Set (Landscape × LimitHeight) :=
  {z | ∃ x : Plane, b * (1 + ‖x‖) ^ (9 / 10 : ℝ) < |z.2 (0, x)|}

private theorem measurableSet_heightBad (b : ℝ) : MeasurableSet (heightBad b) := by
  have he : heightBad b =
      ⋃ x : Plane, {z : Landscape × LimitHeight | b * (1 + ‖x‖) ^ (9 / 10 : ℝ) < |z.2 (0, x)|} := by
    ext z
    simp only [heightBad, mem_ofPred_eq, mem_iUnion]
  rw [he]
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun x => isOpen_lt continuous_const
    ((continuous_eval_const ((0 : ℝ), x)).comp continuous_snd).abs

/-- Transfer the height moment tail to the reanchored height at time `-n`
using the equality of joint laws. -/
public theorem height_bad_event {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Landscape × LimitHeight) (hmZ : Measurable Z)
    {n Cm : ℝ} (hn : 1 ≤ n)
    (hshift : P.map (fun ω => translateLimit (-n) 0 (Z ω)) = P.map Z)
    (hmoment : (∫⁻ ω, weightedHeight (fun x => (Z ω).2 (0, x)) ^ (100 : ℝ) ∂P) ≤
      ENNReal.ofReal Cm) :
    ∃ B : Set Ω, MeasurableSet B ∧ P B ≤ ENNReal.ofReal (max Cm 0 * n ^ (-2 : ℝ)) ∧
      ∀ ω ∉ B, ∀ x : Plane,
        |(Z ω).2 (-n, x) - (Z ω).2 (-n, 0)| ≤ n ^ (1 / 50 : ℝ) * (1 + ‖x‖) ^ (9 / 10 : ℝ) := by
  let b := n ^ (1 / 50 : ℝ)
  let A := heightBad b
  let Z' := fun ω => translateLimit (-n) 0 (Z ω)
  have hA : MeasurableSet A := measurableSet_heightBad b
  have hZ' : Measurable Z' := (GoodScalesProof.measurable_translate (-n)).comp hmZ
  let B := Z' ⁻¹' A
  have hB : P B = P (Z ⁻¹' A) := by
    change P (Z' ⁻¹' A) = _
    rw [← Measure.map_apply hZ' hA, show P.map Z' = P.map Z from hshift, Measure.map_apply hmZ hA]
  have hn₀ := zero_lt_one.trans_le hn
  have hmark : ENNReal.ofReal (n ^ (2 : ℝ)) * P (Z ⁻¹' A) ≤ ENNReal.ofReal Cm := by
    rw [← lintegral_indicator_const (hA.preimage hmZ)]
    refine (lintegral_mono fun ω => ?_).trans hmoment
    by_cases hω : ω ∈ Z ⁻¹' A
    · have hω' := hω
      obtain ⟨x, hx⟩ := hω'
      rw [indicator_of_mem hω]
      have hW : ENNReal.ofReal b ≤ weightedHeight (fun x => (Z ω).2 (0, x)) :=
        (ENNReal.ofReal_le_ofReal (le_div_iff₀ (by positivity) |>.2 hx.le)).trans
          (le_iSup (fun y : Plane => ENNReal.ofReal
            (|(Z ω).2 (0, y)| / (1 + ‖y‖) ^ (9 / 10 : ℝ))) x)
      have hr := ENNReal.rpow_le_rpow hW (by norm_num : (0 : ℝ) ≤ 100)
      have hb₁ : 0 ≤ b := Real.rpow_nonneg hn₀.le _
      rw [ENNReal.ofReal_rpow_of_nonneg hb₁ (by norm_num : (0 : ℝ) ≤ 100)] at hr
      have hb₂ : b ^ (100 : ℝ) = n ^ (2 : ℝ) := by
        dsimp [b]
        rw [← Real.rpow_mul hn₀.le]
        congr 1
        norm_num
      rwa [hb₂] at hr
    · rw [indicator_of_notMem hω]
      exact zero_le
  have hinv : ENNReal.ofReal (n ^ (-2 : ℝ)) * ENNReal.ofReal (n ^ (2 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn₀.le _), ← Real.rpow_add hn₀]
    norm_num
  have htail : P B ≤ ENNReal.ofReal (max Cm 0 * n ^ (-2 : ℝ)) := by
    calc
      _ = ENNReal.ofReal (n ^ (-2 : ℝ)) * (ENNReal.ofReal (n ^ (2 : ℝ)) * P (Z ⁻¹' A)) := by
        rw [← mul_assoc, hinv, one_mul, hB]
      _ ≤ ENNReal.ofReal (n ^ (-2 : ℝ)) * ENNReal.ofReal (max Cm 0) :=
        mul_le_mul_right (hmark.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn₀.le _), mul_comm]
  refine ⟨B, hA.preimage hZ', htail, fun ω hω x => le_of_not_gt fun hx => hω ⟨x, ?_⟩⟩
  change b * (1 + ‖x‖) ^ (9 / 10 : ℝ) < |(Z ω).2 (0 + -n, x + 0) - (Z ω).2 (-n, 0)|
  simpa only [zero_add, add_zero] using hx

/-- A window-measurable random variable is measurable for the ambient law. -/
public theorem measurable_of_window_measurable {Ω : Type} [m : MeasurableSpace Ω]
    {L : Ω → Landscape} (hL : Measurable L) {I : Set ℝ} {U : Ω → ℝ}
    (hU : Measurable[landscapeSigma L I] U) : Measurable U := by
  have hle : landscapeSigma L I ≤ m := by
    apply iSup_le
    intro st
    have hc : Continuous (fun l : Landscape => kernelSlice l st.1) := by
      unfold kernelSlice
      fun_prop
    exact (hc.measurable.comp hL).comap_le
  exact hU.mono hle le_rfl

end KPZ.Confinement
