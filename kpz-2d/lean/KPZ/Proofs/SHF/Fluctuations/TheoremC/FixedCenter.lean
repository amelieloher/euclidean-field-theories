module

public import KPZ.Defs.SHF.Kernels
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Bridge
import KPZ.Proofs.SHF.Fluctuations.TheoremC.FixedBound
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Theorem C(d) of the SHF paper: the gain from the value at the centre

Source: `paper-shf/sections/06-fluctuations.tex:66`: "By (e.fixed) and Jensen's inequality on
`□ × □` ... The function `(x,y) ↦ log K^{θ_*,1}_{s,T-s}(x,y) + (|x|²+|y|²)/2` is convex, by
Lemma 2.3(c), and `□ × □` is symmetric about the origin, so the mean of this function over
`□ × □` is at least its value at the origin. ... On `□ × □` we have `ω ≥ cT^{-2}` ... So
`G ≥ G^*_{s,T-s}(0,0) - 2 log T - C`."

Lean form. `S = B̄₁ × B̄₁` (closed unit disks) in place of `□ × □`. Instead of Jensen's inequality,
`e^{F(z)} + e^{F(-z)} ≥ 2e^{F(0)}` for the convex `F` and the symmetry of `S`
(`lintegral_exp_convex_ge`), which gives `∫_S e^F ≥ |S| e^{F(0)}`. On `S`, `p_s ≥ (2πT)⁻¹e^{-1}`
(`1 ≤ s ≤ T`) and `e^{-(|x|²+|y|²)/2} ≥ e^{-1}`; with `p_{T'}(0) ≥ (2πT)⁻¹` this is
`G^{Z,B}_{0,T}(0,0) ≥ G^{Z,1}_{s,T-s}(0,0) - 2 log T - C₀` (`gain_ge_center`), with the absolute
constant `C₀ = centerConst`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

/-- The symmetric set `B̄₁ × B̄₁`. -/
def centerSet : Set (Plane × Plane) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

theorem measurableSet_centerSet : MeasurableSet centerSet :=
  measurableSet_closedBall.prod measurableSet_closedBall

theorem volume_centerSet_pos : 0 < volume centerSet := by
  rw [centerSet, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_pos (Metric.measure_closedBall_pos _ _ one_pos).ne'
    (Metric.measure_closedBall_pos _ _ one_pos).ne'

theorem volume_centerSet_lt_top : volume centerSet < ⊤ := by
  rw [centerSet, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top

/-- The absolute constant `C₀`. -/
noncomputable def centerConst : ℝ :=
  3 + 2 * Real.log (2 * Real.pi) - Real.log (volume centerSet).toReal

theorem measurePreserving_neg :
    MeasurePreserving (fun z : Plane × Plane => -z) volume volume := by
  have h1 : MeasurePreserving (fun z : Plane => -z) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Plane)).measurePreserving
  rw [Measure.volume_eq_prod]
  exact h1.prod h1

/-- **`∫_S e^F ≥ |S| e^{F(0)}`** for convex `F` and the symmetric set `S`. -/
theorem lintegral_exp_convex_ge {F : Plane × Plane → ℝ} (hF : ConvexOn ℝ univ F) :
    volume centerSet * ENNReal.ofReal (Real.exp (F 0)) ≤
      ∫⁻ z in centerSet, ENNReal.ofReal (Real.exp (F z)) := by
  have hcont : Continuous F := continuousOn_univ.1 (hF.continuousOn isOpen_univ)
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (F z)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hcont).measurable
  have hS : (fun z : Plane × Plane => -z) ⁻¹' centerSet = centerSet := by
    ext z
    simp [centerSet, Metric.mem_closedBall]
  have hsym : ∫⁻ z in centerSet, ENNReal.ofReal (Real.exp (F (-z))) =
      ∫⁻ z in centerSet, ENNReal.ofReal (Real.exp (F z)) := by
    have := measurePreserving_neg.setLIntegral_comp_preimage measurableSet_centerSet hm
    rwa [hS] at this
  have hpt : ∀ z : Plane × Plane, 2 * ENNReal.ofReal (Real.exp (F 0)) ≤
      ENNReal.ofReal (Real.exp (F z)) + ENNReal.ofReal (Real.exp (F (-z))) := by
    intro z
    have hc := hF.2 (mem_univ z) (mem_univ (-z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul] at hc
    have e1 := Real.exp_pos (F z / 2)
    have e2 := Real.exp_pos (F (-z) / 2)
    have hz : Real.exp (F z) = Real.exp (F z / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hz' : Real.exp (F (-z)) = Real.exp (F (-z) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h0 : Real.exp (F 0) ≤ Real.exp (F z / 2) * Real.exp (F (-z) / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (F 0)) =
        ENNReal.ofReal (2 * Real.exp (F 0)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hz, hz']
    nlinarith [sq_nonneg (Real.exp (F z / 2) - Real.exp (F (-z) / 2))]
  have h2 : 2 * (volume centerSet * ENNReal.ofReal (Real.exp (F 0))) ≤
      2 * ∫⁻ z in centerSet, ENNReal.ofReal (Real.exp (F z)) := by
    calc 2 * (volume centerSet * ENNReal.ofReal (Real.exp (F 0)))
        = ∫⁻ _ in centerSet, 2 * ENNReal.ofReal (Real.exp (F 0)) := by
          rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ z in centerSet, (ENNReal.ofReal (Real.exp (F z)) +
            ENNReal.ofReal (Real.exp (F (-z)))) := lintegral_mono fun z => hpt z
      _ = 2 * ∫⁻ z in centerSet, ENNReal.ofReal (Real.exp (F z)) := by
          rw [lintegral_add_left hm, hsym, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **`G^{Z,B}_{0,T}(0,0) ≥ G^{Z,1}_{s,T-s}(0,0) - 2 log T - C₀`**, `s = B - 1`. -/
theorem gain_ge_center {Z : Flow Ω} (hZ : IsRandomFlow Z) {B T : ℝ} {ω : Ω} (hB : 2 ≤ B)
    (hT : 2 * B < T)
    (hfin : ∀ x y, 0 < flowKernel Z 1 (B - 1) (T - (B - 1)) x y ω ∧
      flowKernel Z 1 (B - 1) (T - (B - 1)) x y ω < ⊤)
    (hKfin : flowKernel Z B 0 T 0 0 ω < ⊤)
    (hconv : ConvexOn ℝ univ (fun z : Plane × Plane =>
      Real.log (flowKernel Z 1 (B - 1) (T - (B - 1)) z.1 z.2 ω).toReal +
        (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * 1))) :
    flowGain Z 1 (B - 1) (T - (B - 1)) 0 0 ω - 2 * Real.log T - centerConst ≤
      flowGain Z B 0 T 0 0 ω := by
  set s := B - 1 with hs_def
  have hs : 1 ≤ s := by linarith
  have hsT : s ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set T' := T - s - s with hT'_def
  have hT' : 2 ≤ T' := by linarith
  have hT'T : T' ≤ T := by linarith
  have hst : s < T - s := by linarith
  set F := fun z : Plane × Plane =>
    Real.log (flowKernel Z 1 s (T - s) z.1 z.2 ω).toReal + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * 1)
  have hKpos : ∀ z : Plane × Plane, 0 < (flowKernel Z 1 s (T - s) z.1 z.2 ω).toReal := fun z =>
    ENNReal.toReal_pos (hfin z.1 z.2).1.ne' (hfin z.1 z.2).2.ne
  have hKF : ∀ z : Plane × Plane, flowKernel Z 1 s (T - s) z.1 z.2 ω =
      ENNReal.ofReal (Real.exp (F z) * Real.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2))) := by
    intro z
    rw [← Real.exp_add, show F z + -((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2) =
      Real.log (flowKernel Z 1 s (T - s) z.1 z.2 ω).toReal by simp only [F]; ring,
      Real.exp_log (hKpos z), ENNReal.ofReal_toReal (hfin z.1 z.2).2.ne]
  -- lower bounds on `S`
  have hπ := Real.pi_pos
  set c₁ : ℝ := (2 * Real.pi * T)⁻¹ * Real.exp (-1)
  have hc₁ : 0 < c₁ := by positivity
  have hps : ∀ x : Plane, ‖x‖ ≤ 1 → c₁ ≤ heatKernel s x := by
    intro x hx
    unfold heatKernel
    refine mul_le_mul (inv_anti₀ (by positivity) (by nlinarith)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
    nlinarith [norm_nonneg x]
  have hcomp := flowKernel_compose hZ (by linarith) hT ω
  rw [← hs_def] at hcomp
  have hlow : ENNReal.ofReal (c₁ ^ 2 * Real.exp (-1)) * (volume centerSet *
      ENNReal.ofReal (Real.exp (F 0))) ≤ flowKernel Z B 0 T 0 0 ω := by
    calc ENNReal.ofReal (c₁ ^ 2 * Real.exp (-1)) * (volume centerSet *
          ENNReal.ofReal (Real.exp (F 0)))
        ≤ ENNReal.ofReal (c₁ ^ 2 * Real.exp (-1)) *
            ∫⁻ z in centerSet, ENNReal.ofReal (Real.exp (F z)) := by
          gcongr
          exact lintegral_exp_convex_ge hconv
      _ = ∫⁻ z in centerSet, ENNReal.ofReal (c₁ ^ 2 * Real.exp (-1)) *
            ENNReal.ofReal (Real.exp (F z)) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ z in centerSet, ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
            flowKernel Z 1 s (T - s) z.1 z.2 ω := by
          refine setLIntegral_mono' measurableSet_centerSet fun z hz => ?_
          obtain ⟨hz1, hz2⟩ := hz
          rw [Metric.mem_closedBall, dist_zero_right] at hz1 hz2
          rw [hKF z, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
            (mul_pos (hk_pos (by linarith) _) (hk_pos (by linarith) _)).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := hps z.1 hz1
          have h2 := hps z.2 hz2
          have h3 : Real.exp (-1) ≤ Real.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)) :=
            Real.exp_le_exp.2 (by nlinarith [norm_nonneg z.1, norm_nonneg z.2])
          have hE := Real.exp_pos (F z)
          have h12 : c₁ ^ 2 ≤ heatKernel s z.1 * heatKernel s z.2 := by
            rw [sq]; exact mul_le_mul h1 h2 hc₁.le (hc₁.le.trans h1)
          calc c₁ ^ 2 * Real.exp (-1) * Real.exp (F z)
              = c₁ ^ 2 * (Real.exp (F z) * Real.exp (-1)) := by ring
            _ ≤ heatKernel s z.1 * heatKernel s z.2 *
                (Real.exp (F z) * Real.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2))) :=
              mul_le_mul h12 (mul_le_mul_of_nonneg_left h3 hE.le)
                (mul_pos hE (Real.exp_pos _)).le
                (mul_pos (hk_pos (by linarith) z.1) (hk_pos (by linarith) z.2)).le
      _ ≤ flowKernel Z B 0 T 0 0 ω := by
          rw [hcomp]
          exact setLIntegral_le_lintegral _ _
  -- in real numbers
  set v := (volume centerSet).toReal
  have hv : 0 < v := ENNReal.toReal_pos volume_centerSet_pos.ne' volume_centerSet_lt_top.ne
  set k := (flowKernel Z 1 s (T - s) 0 0 ω).toReal
  have hk : 0 < k := hKpos (0, 0)
  set K := (flowKernel Z B 0 T 0 0 ω).toReal
  have hF0 : Real.exp (F 0) = k := by
    simp only [F, Prod.fst_zero, Prod.snd_zero, norm_zero]
    rw [show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num, zero_div, add_zero, Real.exp_log hk]
  rw [hF0] at hlow
  have hK' : c₁ ^ 2 * Real.exp (-1) * v * k ≤ K := by
    have := (ENNReal.toReal_le_toReal (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        volume_centerSet_lt_top.ne ENNReal.ofReal_ne_top)) hKfin.ne).2 hlow
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hk.le] at this
    linarith
  have hKpos' : 0 < K := lt_of_lt_of_le (by positivity) hK'
  have hlogK := Real.log_le_log (by positivity) hK'
  have e1 : Real.log (c₁ ^ 2 * Real.exp (-1) * v * k) =
      2 * Real.log c₁ - 1 + Real.log v + Real.log k := by
    rw [Real.log_mul (by positivity) hk.ne', Real.log_mul (by positivity) hv.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    push_cast; ring
  have e2 : Real.log c₁ = -(Real.log (2 * Real.pi) + Real.log T) - 1 := by
    simp only [c₁]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_mul (by positivity) hT0.ne', Real.log_exp]
    ring
  have hT'0 : 0 < T' := by linarith
  have e5 : Real.log T' ≤ Real.log T := Real.log_le_log hT'0 hT'T
  have hGs : flowGain Z 1 s (T - s) 0 0 ω =
      Real.log k + Real.log (2 * Real.pi) + Real.log T' := by
    unfold flowGain
    rw [sub_self, ← hT'_def, hk_zero, div_inv_eq_mul, Real.log_mul hk.ne' (by positivity),
      Real.log_mul (by positivity) hT'0.ne']
    ring
  have hGB : flowGain Z B 0 T 0 0 ω = Real.log K + Real.log (2 * Real.pi) + Real.log T := by
    unfold flowGain
    rw [sub_self, sub_zero, hk_zero, div_inv_eq_mul, Real.log_mul hKpos'.ne' (by positivity),
      Real.log_mul (by positivity) hT0.ne']
    ring
  rw [hGs, hGB]
  unfold centerConst
  linarith

end KPZ.SHF.TheoremCProof
