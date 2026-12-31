module

public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Trace estimates at the cell side for MassLocalCost (L6248, L6262). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MassLocalCost

/-- A measurable majorant for the relative trace excess gives a moment estimate
at the cell side by monotonicity in the radius. -/
theorem ratio_bound {n R v : ℕ} [NeZero R] (hn : 3 ≤ n) (hv : 0 < v)
    {β B p C : ℝ} (hβ : 0 < β) (hB : 1 ≤ B) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (o : Site R R)
    (hb : TraceBound (n := n) β B o v ((v : ℝ) * B ^ (-1 : ℝ)) p
      (C * B ^ (-(1 / 3 : ℝ)))) :
    eLpNorm (FormCalc.traceRatio (n := n) β v o v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal ((1 + C) * (B / β)) := by
  have := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hsmall : 0 < (v : ℝ) * B ^ (-1 : ℝ) := by positivity
  have hrad : (v : ℝ) * B ^ (-1 : ℝ) ≤ v :=
    mul_le_of_le_one_right hv'.le (Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num))
  have ht : 0 < B / β := by positivity
  let Z := FormCalc.traceRatio (n := n) β v o v
  have hbounds := FormCalc.TraceRatioBounds.proof n R R (by omega) β hβ o v hv
  obtain ⟨G, hG, hnorm, hae⟩ := hb
  have hZ : Measurable Z := (hbounds.1 v hv').1
  have hmono : eLpNorm Z (ENNReal.ofReal p) (torusLaw β R R n) ≤
      eLpNorm ((B / β) • (fun q => 1 + G q)) (ENNReal.ofReal p) (torusLaw β R R n) := by
    apply eLpNorm_mono_ae hZ.aestronglyMeasurable
    filter_upwards [hae] with q hq
    have hz := (hbounds.1 v hv').2.1 q
    have hle := hbounds.2 _ _ hsmall hrad q
    change ‖Z q‖ ≤ ‖(B / β) * (1 + G q)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1,
      abs_of_nonneg (mul_nonneg ht.le (by linarith [hq.1]))]
    have he := hq.2
    rw [← div_div] at he
    change FormCalc.traceRatio β ((v : ℝ) * B ^ (-1 : ℝ)) o v q / (B / β) - 1 ≤ G q at he
    have hupper := (div_le_iff₀ ht).mp (show
      FormCalc.traceRatio β ((v : ℝ) * B ^ (-1 : ℝ)) o v q / (B / β) ≤ 1 + G q by
      linarith)
    exact hle.trans (by simpa [mul_comm] using hupper)
  have hm : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hg : eLpNorm G (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C :=
    hnorm.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num))))
  have hsum : eLpNorm (fun q => 1 + G q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (1 + C) := by
    calc
      _ ≤ eLpNorm (fun _ => (1 : ℝ)) (ENNReal.ofReal p) (torusLaw β R R n) +
          eLpNorm G (ENNReal.ofReal p) (torusLaw β R R n) := eLpNorm_add_le hm
      _ ≤ 1 + ENNReal.ofReal C := by
        rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero _)]
        simp only [measure_univ, ENNReal.one_rpow, mul_one, enorm_one]
        gcongr
      _ = _ := by rw [ENNReal.ofReal_add (by norm_num) hC, ENNReal.ofReal_one]
  refine hmono.trans ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ht.le, mul_comm (1 + C),
    ENNReal.ofReal_mul ht.le]
  gcongr

end SigmaModel.MassLocalCost
