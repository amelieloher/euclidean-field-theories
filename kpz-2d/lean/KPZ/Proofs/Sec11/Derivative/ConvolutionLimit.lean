module

public import KPZ.Proofs.Sec11.Derivative.ConvolutionBound
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KPZ.Proofs.Sec11.Derivative.Modulus
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sanity

/-! # The unit heat convolution is negligible in probability

This gives the probabilistic passage for one
of the two axial slices. The global upper envelope is used only for the
Gaussian tail outside a fixed rescaled neighborhood.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- On varying probability spaces, an axial free-height field that is tight locally in
the compact-open topology and globally bounded above relative to its value at the
observation point is stable under convolution with the microscopic heat kernel. -/
public theorem convolution_error_tendsto
    {η : Mollifier} {Cw : ℝ} {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ∀ n, (S n).Ω → Plane → ℝ} (hF : ∀ n ω, Measurable (F n ω))
    {X : ∀ n, (S n).Ω → C(Plane, ℝ)} {Z : Ω → C(Plane, ℝ)}
    (hX : TendstoInDistribution X atTop Z (fun n => (S n).P) P) (y : Plane)
    (hrel : ∀ᶠ n in atTop, ∀ ω z,
      F n ω ((S n).radius η • z) - F n ω ((S n).radius η • y) =
        (S n).size η (S n).T * (X n ω z - X n ω y))
    (hglobal : ∀ p : ℝ≥0∞, 0 < p → ∃ B : ℝ, ∀ᶠ n in atTop,
      (S n).P {ω | ¬ ∀ z, F n ω ((S n).radius η • z) - F n ω ((S n).radius η • y) ≤
        (S n).size η (S n).T * B} < p)
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω | e < |Real.log (∫⁻ z,
      ENNReal.ofReal (heatKernel 1 ((S n).radius η • y - z)) *
        ENNReal.ofReal (Real.exp (F n ω z))).toReal -
      F n ω ((S n).radius η • y)| / (S n).size η (S n).T}) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun p hp => (not_lt_of_ge bot_le hp).elim, ?_⟩
  intro p hp
  obtain ⟨p', hp', hpp⟩ : ∃ p' : ℝ≥0∞, 0 < p' ∧ p' + p' < p := by
    obtain ⟨q, hq, hqp⟩ := exists_between hp
    refine ⟨q / 2, ENNReal.div_pos_iff.2 ⟨hq.ne', by simp⟩, ?_⟩
    rwa [ENNReal.add_halves]
  obtain ⟨B, hB⟩ := hglobal p' hp'
  let K := Metric.closedBall y 1
  obtain ⟨r, hr, hmod⟩ := eventually_measure_large_oscillation_lt hX
    (K := K) (isCompact_closedBall _ _) (ε := e / 2) (half_pos he) hp'
  let d := min 1 r
  have hd : 0 < d := lt_min one_pos hr
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdr : d ≤ r := min_le_right _ _
  let M := max (Real.log 4) (B + Real.log 2)
  have ht := ((hS.1.atTop_mul_const (show 0 < d ^ 2 / 4 by positivity)).eventually_ge_atTop M)
  have hA := (size_tendsto hS hG).eventually_ge_atTop (Real.log 2 / (e / 2))
  filter_upwards [hB, hmod, ht, hA, hrel, hS.1.eventually_gt_atTop 0]
    with n hnB hnmod hnT hnA hnrel hnTpos
  let T := (S n).T
  let A := (S n).size η T
  let R := (S n).radius η
  have hA₁ : 1 ≤ A := one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp T
  have hApos := zero_lt_one.trans_le hA₁
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hnTpos hApos)
  have hRT : R ^ 2 = T * A := Real.sq_sqrt (mul_nonneg hnTpos.le hApos.le)
  have hlog₄ : Real.log 4 ≤ T * d ^ 2 / 4 := (le_max_left _ _).trans (by
    simpa only [mul_div_assoc] using hnT)
  have hlog₂ : B + Real.log 2 ≤ T * d ^ 2 / 4 := (le_max_right _ _).trans (by
    simpa only [mul_div_assoc] using hnT)
  have htail₁ : 2 * Real.exp (-(T * A * d ^ 2) / 4) ≤ 1 / 2 := by
    have hh : Real.log 4 ≤ T * A * d ^ 2 / 4 := hlog₄.trans (by
      gcongr
      exact le_mul_of_one_le_right hnTpos.le hA₁)
    have h := Real.exp_le_exp.mpr (show -(T * A * d ^ 2) / 4 ≤ -Real.log 4 by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
    linarith
  have htail₂ : 2 * Real.exp (A * B - T * A * d ^ 2 / 4) ≤ 1 := by
    have hh : A * (B - T * d ^ 2 / 4) ≤ A * -Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hApos.le
    have hh' : A * -Real.log 2 ≤ -Real.log 2 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonpos_right hA₁ (neg_nonpos.mpr (Real.log_nonneg one_le_two))
    have hx : A * B - T * A * d ^ 2 / 4 ≤ -Real.log 2 := by
      convert hh.trans hh' using 1
      ring
    have h := Real.exp_le_exp.mpr hx
    rw [Real.exp_neg, Real.exp_log two_pos] at h
    linarith
  let E := {ω | ¬ ∀ z, F n ω (R • z) - F n ω (R • y) ≤ A * B}
  let D := {ω | ∃ x ∈ K, ∃ z ∈ K, dist x z ≤ r ∧ e / 2 ≤ dist (X n ω x) (X n ω z)}
  refine (measure_mono (t := E ∪ D) ?_).trans_lt ((measure_union_le _ _).trans_lt
    ((add_le_add hnB.le hnmod.le).trans_lt hpp))
  intro ω hbad
  by_contra hn
  have hGlob : ∀ z, F n ω (R • z) - F n ω (R • y) ≤ A * B :=
    not_not.mp fun h => hn (Or.inl h)
  have hLoc (z : Plane) (hz : z ∈ Metric.ball y d) :
      |F n ω (R • z) - F n ω (R • y)| ≤ A * (e / 2) := by
    have hdzy := (Metric.mem_ball.mp hz).le
    have hzK : z ∈ K := Metric.mem_closedBall.mpr (hdzy.trans hd1)
    have hyK : y ∈ K := Metric.mem_closedBall_self zero_le_one
    have hg : dist (X n ω z) (X n ω y) < e / 2 :=
      lt_of_not_ge fun h => hn (Or.inr ⟨z, hzK, y, hyK, hdzy.trans hdr, h⟩)
    rw [hnrel ω z, abs_mul, abs_of_nonneg hApos.le]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hg.le) hApos.le
  have he' := rescaled_heat_log_error (hF n ω) y hApos hR hd.le (half_pos he).le hRT
    hLoc hGlob htail₁ htail₂
  have hh : Real.log 2 ≤ A * (e / 2) := by
    have h := (div_le_iff₀ (half_pos he)).1 hnA
    simpa only [mul_comm] using h
  have hfinal := he'.trans (show A * (e / 2) + Real.log 2 ≤ e * A by linarith)
  exact (not_lt_of_ge ((div_le_iff₀ hApos).2 hfinal)) hbad

end KPZ.DerivativeProof
