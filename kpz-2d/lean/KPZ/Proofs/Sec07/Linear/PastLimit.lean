module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.HeatDuhamel
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The initial heat term in Step 2 of the proof of Lemma 7.1 vanishes along integer elapsed times.
The expectations of its exponentially damped bounds are summable. -/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.LinearExpansion

theorem old_heat_tendsto_zero {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → Height} {B : ℝ}
    (hreg : ∀ n, ∀ᵐ ω ∂P, IsPeriodic l (U n ω) ∧ cellMean l (U n ω) = 0)
    (hm : ∀ n, AEMeasurable (fun ω => spatialCnNorm 0 (U n ω)) P)
    (hB : ∀ n, eLpNorm (fun ω => spatialCnNorm 0 (U n ω)) 1 P ≤ ENNReal.ofReal B) :
    ∀ᵐ ω ∂P, ∀ x, Tendsto (fun n : ℕ => heatFlow ((n : ℝ)+1) (U n ω) x)
      atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hgap, _⟩ :=
    Foundations.centeredHeatDuhamelMemLp l hl hlt 0 1 le_rfl
  let a (n : ℕ) := C * Real.exp (-c*((n : ℝ)+1))
  let Z (n : ℕ) (ω : Ω) := ENNReal.ofReal (a n) * spatialCnNorm 0 (U n ω)
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg hC.le (Real.exp_pos _).le
  have haSum : Summable (fun n => a n * B) := by
    have hr : ‖Real.exp (-c)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
    have hsum := ((summable_geometric_of_norm_lt_one hr).mul_left
      (C * Real.exp (-c))).mul_right B
    refine hsum.congr fun n => ?_
    dsimp only [a]
    rw [mul_add, mul_one, Real.exp_add, mul_comm (-c) (n : ℝ), Real.exp_nat_mul]
    ring
  have hZm (n : ℕ) : AEMeasurable (Z n) P := aemeasurable_const.mul (hm n)
  have hZn (n : ℕ) : ∫⁻ ω, Z n ω ∂P ≤ ENNReal.ofReal (a n * B) := by
    rw [lintegral_const_mul'' _ (hm n), ENNReal.ofReal_mul (ha n)]
    exact mul_le_mul_right
      (by simpa only [eLpNorm_one_eq_lintegral_enorm (hm n).aestronglyMeasurable,
        enorm_eq_self] using hB n) _
  have hZi : ∫⁻ ω, ∑' n, Z n ω ∂P < ⊤ := by
    rw [lintegral_tsum hZm]
    exact (ENNReal.tsum_le_tsum hZn).trans_lt haSum.tsum_ofReal_ne_top.lt_top
  filter_upwards [ae_all_iff.2 hreg, ae_lt_top' (AEMeasurable.tsum hZm) hZi.ne] with ω hr hω x
  have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hpoint (n : ℕ) : ‖heatFlow ((n : ℝ)+1) (U n ω) x‖ₑ ≤ Z n ω := by
    refine (le_iSup (fun y => ‖heatFlow ((n : ℝ)+1) (U n ω) y‖ₑ) x).trans ?_
    have hsup : (⨆ y, ‖heatFlow ((n : ℝ)+1) (U n ω) y‖ₑ) ≤
        spatialCnNorm 0 (heatFlow ((n : ℝ)+1) (U n ω)) := by
      unfold spatialCnNorm
      simpa only [Fin.val_zero, ← ofReal_norm, norm_iteratedFDeriv_zero] using
        (le_iSup (fun i : Fin (0+1) => ⨆ y, ‖iteratedFDeriv ℝ (i : ℕ)
          (heatFlow ((n : ℝ)+1) (U n ω)) y‖ₑ) 0)
    exact hsup.trans (hgap (U n ω) (hr n).1 (hr n).2
      (contDiff_zero.mpr (U n ω).continuous) _ (by positivity))
  apply tendsto_zero_iff_enorm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hpoint

end KPZ.LinearExpansion
