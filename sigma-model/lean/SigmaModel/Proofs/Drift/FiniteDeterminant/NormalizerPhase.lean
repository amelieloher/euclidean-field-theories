module

public import SigmaModel.Proofs.Drift.TorusIntegrals.ScaledLaplace
import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The scaled one-spin integral for DriftFiniteDeterminant

L2195 and L2243. The chord action in the graph chart is
(1-\sqrt{1-|z|^2}). Its quotient by t is smooth in the scaled variable.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped Topology

namespace SigmaModel.DriftFiniteDet

open DriftTorus

noncomputable section

private def clipped (x : ℝ) : ℝ := x * Real.smoothTransition (2 - 4*x)

private theorem clipped_eq {x : ℝ} (hx : x ≤ 1/4) : clipped x = x := by
  rw [clipped, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem clipped_lt (x : ℝ) : clipped x < 1 := by
  unfold clipped
  by_cases hx : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.smoothTransition.nonneg _)).trans_lt one_pos
  by_cases hy : x < 1/2
  · exact (mul_le_of_le_one_right (le_of_not_ge hx) (Real.smoothTransition.le_one _)).trans_lt
      (hy.trans (by norm_num))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num

private theorem clipped_smooth : ContDiff ℝ 3 clipped :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spinPhase (v : (E × ℝ) × ℝ) : ℝ :=
  let r := clipped (v.2 * ‖v.1.1‖ ^ 2)
  (-‖v.1.1‖ ^ 2 / (1 + Real.sqrt (1-r)) - v.1.2 * Real.log (1-r) / 2)

private theorem spinPhase_smooth : ContDiff ℝ 3 (spinPhase (E := E)) := by
  have hN : ContDiff ℝ 3 (fun v : (E × ℝ) × ℝ => ‖v.1.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst.fst
  have hr := clipped_smooth.comp (contDiff_snd.mul hN)
  have h := (contDiff_const (c := (1 : ℝ))).sub hr
  have hp (v : (E × ℝ) × ℝ) : 0 < 1 - clipped (v.2 * ‖v.1.1‖ ^ 2) :=
    sub_pos.mpr (clipped_lt _)
  exact (hN.neg.div (contDiff_const.add (h.sqrt fun v => (hp v).ne'))
    (fun v => by positivity)).sub ((contDiff_fst.snd.mul (h.log
      (fun v => (hp v).ne'))).div_const 2)

theorem spinPhase_value (u : E) (t : ℝ)
    (hr : t * ‖u‖ ^ 2 ≤ 1/4) :
    scaledExponent spinPhase t u =
      -‖u‖ ^ 2 / (1 + Real.sqrt (1 - t * ‖u‖ ^ 2)) -
        Real.log (1 - t * ‖u‖ ^ 2) / 2 := by
  have hp := laplaceScale_pos u
  have hnorm : ‖(laplaceScale u)⁻¹ • u‖ ^ 2 =
      ‖u‖ ^ 2 / laplaceScale u ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    field_simp
  unfold scaledExponent spinPhase laplaceBase
  dsimp only
  rw [hnorm, show t * laplaceScale u ^ 2 * (‖u‖ ^ 2 / laplaceScale u ^ 2) =
    t * ‖u‖ ^ 2 by field_simp, clipped_eq hr]
  have hden : 0 < 1 + Real.sqrt (1 - t * ‖u‖ ^ 2) := by positivity
  field_simp

@[expose] def spinCutoff (t : ℝ) (u : E) : ℝ :=
  if t * ‖u‖ ^ 2 ≤ 1/16 then 1 else 0

private theorem spinPhase_decay (u : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/16)
    (hr : t * ‖u‖ ^ 2 ≤ 1/16) :
    scaledExponent spinPhase t u ≤ -(1/4 * ‖u‖ ^ 2) := by
  rw [spinPhase_value u t (hr.trans (by norm_num))]
  let x := t * ‖u‖ ^ 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxb : x ≤ 1/16 := hr
  have hp : 0 < 1-x := by linarith
  have hrad : Real.sqrt (1-x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h₁ : ‖u‖ ^ 2 / 2 ≤ ‖u‖ ^ 2 / (1 + Real.sqrt (1-x)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have h₂ : (1-x)⁻¹ - 1 ≤ 2*x := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  change -‖u‖ ^ 2 / (1 + Real.sqrt (1-x)) - Real.log (1-x) / 2 ≤ _
  have htx : x ≤ ‖u‖ ^ 2 / 16 := by
    dsimp [x]
    nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖u‖)]
  rw [neg_div]
  linarith only [h₁, hlog, h₂, htx, sq_nonneg ‖u‖]

theorem spin_integral_expansion [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ z a b : ℝ, 0 < z ∧
      (fun t => (∫ u, spinCutoff t u * Real.exp (scaledExponent spinPhase t u) ∂μ) -
        (z + t*a + t^2*b)) =O[𝓝[>] 0] (fun t => t^3) := by
  apply scaled_integral_expansion μ spinPhase spinPhase_smooth spinCutoff
    (r := 1/4) (t₀ := 1/16) (c := 1/4) (δ := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro u
    linarith [spinPhase_decay u (t := 0) (by norm_num) (by norm_num) (by norm_num)]
  · intro t u _ _
    unfold spinCutoff
    split_ifs with h
    · norm_num
    · refine ⟨by norm_num, by norm_num, fun ht => False.elim (h ?_)⟩
      norm_num at ht
      exact ht
  · intro t _ _
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  · intro t u ht ht' hn
    have hr : t * ‖u‖ ^ 2 ≤ 1/16 := by
      by_contra h
      exact hn (by unfold spinCutoff; rw [ite_eq_right h])
    refine ⟨?_, spinPhase_decay u ht.le ht'.le hr⟩
    unfold laplaceScale
    nlinarith [mul_nonneg ht.le (sq_nonneg (‖u‖-1))]

end

end SigmaModel.DriftFiniteDet
