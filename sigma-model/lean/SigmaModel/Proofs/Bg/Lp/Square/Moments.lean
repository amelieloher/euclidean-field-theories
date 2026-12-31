module

public import SigmaModel.Proofs.Bg.Lp.Square.Pointwise
public import SigmaModel.Statements.Bg.Lp.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Differentiating the moments in the squared `L^p` estimate

These lemmas justify the two differentiations and Hölder at L4224–L4226 and L5012.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SigmaModel.Bg.LpSquare

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {p : ℝ} {v w : Ω → E}

@[expose] noncomputable def moment (μ : Measure Ω) (p : ℝ) (v : Ω → E) : ℝ :=
  ∫ ω, ‖v ω‖ ^ p ∂μ

theorem moment_nonneg : 0 ≤ moment μ p v := integral_nonneg fun _ => by positivity

theorem integrable_norm_power (hp : 0 < p) (hv : MemLp v (ENNReal.ofReal p) μ) :
    Integrable (fun ω => ‖v ω‖ ^ p) μ := by
  simpa [ENNReal.toReal_ofReal hp.le] using
    hv.integrable_norm_rpow (by simp [hp]) ENNReal.ofReal_ne_top

private theorem power_product_le (hp : 2 ≤ p) {a b c M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (haM : a ≤ M) (hbM : b ≤ M)
    (hcM : c ≤ M) : a ^ (p - 2) * b * c ≤ M ^ p := by
  have hM := ha.trans haM
  calc
    a ^ (p - 2) * b * c ≤ M ^ (p - 2) * M * M := by
      gcongr
    _ = M ^ (p - 2) * M ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    _ = M ^ p := by
      rw [← Real.rpow_add' hM (by linarith : p - 2 + 2 ≠ 0), sub_add_cancel]

private theorem integrable_majorant (hp : 0 < p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun ω => (‖v ω‖ + K * ‖w ω‖) ^ p) μ := by
  have h := integrable_norm_power hp (hv.norm.add (hw.norm.const_smul K))
  convert h using 1
  ext ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity)]

private theorem aestronglyMeasurable_norm_rpow (hv : AEStronglyMeasurable v μ) (r : ℝ) :
    AEStronglyMeasurable (fun ω => ‖v ω‖ ^ r) μ := by
  by_cases hr : 0 ≤ r
  · exact (Real.continuous_rpow_const hr).comp_aestronglyMeasurable hv.norm
  · have h' : AEStronglyMeasurable (fun ω => ‖v ω‖ ^ (-r)) μ :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ -r)).comp_aestronglyMeasurable hv.norm
    convert h'.aemeasurable.inv.aestronglyMeasurable using 1
    ext ω
    simp [Real.rpow_neg (norm_nonneg _)]

theorem integrable_weighted_norm_sq (hp : 2 ≤ p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) :
    Integrable (fun ω => ‖v ω‖ ^ (p - 2) * ‖w ω‖ ^ 2) μ := by
  refine (integrable_majorant (by linarith) hv hw zero_le_one).mono ?_ ?_
  · exact (aestronglyMeasurable_norm_rpow hv.aestronglyMeasurable _).mul
      (hw.aestronglyMeasurable.norm.pow _)
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq,
      ← mul_assoc]
    exact power_product_le hp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))

private theorem memLp_norm_rpow {r : ℝ} (hr : 0 < r) (hv : MemLp v (ENNReal.ofReal p) μ)
    : MemLp (fun ω => ‖v ω‖ ^ r) (ENNReal.ofReal (p / r)) μ := by
  have h := hv.norm_rpow_div (ENNReal.ofReal r)
  rwa [ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_div_of_pos hr] at h

private theorem weighted_norm_sq_le (hp : 2 < p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) :
    (∫ ω, ‖v ω‖ ^ (p - 2) * ‖w ω‖ ^ 2 ∂μ) ≤
      moment μ p v ^ (1 - 2 / p) * moment μ p w ^ (2 / p) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  have hconj : (p / (p - 2)).HolderConjugate (p / 2) := by
    refine Real.holderConjugate_iff.mpr ⟨(lt_div_iff₀ hp2).2 (by linarith), ?_⟩
    field_simp
    ring
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun ω => Real.rpow_nonneg (norm_nonneg (v ω)) _)
    (.of_forall fun ω => Real.rpow_nonneg (norm_nonneg (w ω)) _)
    (memLp_norm_rpow hp2 hv) (memLp_norm_rpow zero_lt_two hw)
  have hvpow (ω : Ω) : (‖v ω‖ ^ (p - 2)) ^ (p / (p - 2)) = ‖v ω‖ ^ p := by
    rw [← Real.rpow_mul (norm_nonneg _), show (p - 2) * (p / (p - 2)) = p by field_simp]
  have hwpow (ω : Ω) : (‖w ω‖ ^ (2 : ℝ)) ^ (p / 2) = ‖w ω‖ ^ p := by
    rw [← Real.rpow_mul (norm_nonneg _), show 2 * (p / 2) = p by ring]
  simp_rw [hvpow, hwpow] at h
  simpa only [Real.rpow_two, moment,
    show 1 / (p / (p - 2)) = 1 - 2 / p by field_simp,
    show 1 / (p / 2) = 2 / p by field_simp] using h

variable [InnerProductSpace ℝ E]

theorem integrable_pairing (hp : 2 ≤ p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) :
    Integrable (fun ω => pairing p (v ω) (w ω)) μ := by
  refine (integrable_majorant (by linarith) hv hw zero_le_one).mono ?_ ?_
  · unfold pairing
    have hv' := hv.aestronglyMeasurable
    have hw' := hw.aestronglyMeasurable
    fun_prop (discharger := linarith)
  · refine Filter.Eventually.of_forall fun ω => (norm_pairing_le _ _ _).trans ?_
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact power_product_le hp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))

private theorem norm_line_le (x y : E) {s K : ℝ} (hs : ‖s‖ ≤ K) :
    ‖x + s • y‖ ≤ ‖x‖ + K * ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) _

private theorem norm_line_pairing_le (hp : 2 ≤ p) (x y : E) {s K : ℝ}
    (hK : 1 ≤ K) (hs : ‖s‖ ≤ K) :
    ‖pairing p (x + s • y) y‖ ≤ (‖x‖ + K * ‖y‖) ^ p := by
  have hx := norm_line_le x y hs
  have hy : ‖y‖ ≤ ‖x‖ + K * ‖y‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) hK).trans (le_add_of_nonneg_left (norm_nonneg _))
  exact (norm_pairing_le _ _ _).trans
    (power_product_le hp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hx hx hy)

theorem hasDerivAt_moment (hp : 2 ≤ p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => moment μ p (v + s • w))
      (p * ∫ ω, pairing p (v ω + t • w ω) (w ω) ∂μ) t := by
  let K : ℝ := ‖t‖ + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (norm_nonneg _)
  have hs : Metric.ball (0 : ℝ) K ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds (by
    simp [Metric.mem_ball, dist_zero_right, K])
  have hpos : 0 < p := by linarith
  have hF (s : ℝ) : Integrable (fun ω => ‖v ω + s • w ω‖ ^ p) μ :=
    integrable_norm_power hpos (hv.add (hw.const_smul s))
  have hP := (integrable_pairing hp (hv.add (hw.const_smul t)) hw).const_mul p
  have hM := (integrable_majorant hpos hv hw (zero_le_one.trans hK)).const_mul p
  have hbound (ω : Ω) (s : ℝ) (h : s ∈ Metric.ball (0 : ℝ) K) :
      ‖p * pairing p (v ω + s • w ω) (w ω)‖ ≤ p * (‖v ω‖ + K * ‖w ω‖) ^ p := by
    rw [Metric.mem_ball, dist_zero_right] at h
    rw [norm_mul, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left (norm_line_pairing_le hp _ _ hK h.le) hpos.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℝ) (ω : Ω) => ‖v ω + s • w ω‖ ^ p)
    (F' := fun s ω => p * pairing p (v ω + s • w ω) (w ω))
    (bound := fun ω => p * (‖v ω‖ + K * ‖w ω‖) ^ p) hs
    (.of_forall fun s => (hF s).aestronglyMeasurable) (hF t) hP.aestronglyMeasurable
    (.of_forall hbound) hM
    (.of_forall fun ω s _ => hasDerivAt_line_norm_rpow (v ω) (w ω) s (by linarith))
  simpa only [moment, Pi.add_apply, Pi.smul_apply, integral_const_mul] using h.2

private theorem aestronglyMeasurable_curvature (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun ω => curvature p (v ω) (w ω)) μ := by
  unfold curvature
  have hi : AEStronglyMeasurable (fun ω => inner ℝ (v ω) (w ω)) μ := by fun_prop
  exact ((aestronglyMeasurable_norm_rpow hv _).mul (hw.norm.pow _)).add
    (((aestronglyMeasurable_norm_rpow hv _).const_mul _).mul (hi.pow _))

private theorem norm_line_curvature_le (hp : 2 ≤ p) (x y : E) {s K : ℝ}
    (hK : 1 ≤ K) (hs : ‖s‖ ≤ K) :
    ‖curvature p (x + s • y) y‖ ≤ (p - 1) * (‖x‖ + K * ‖y‖) ^ p := by
  have hx := norm_line_le x y hs
  have hy : ‖y‖ ≤ ‖x‖ + K * ‖y‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) hK).trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [Real.norm_of_nonneg (curvature_nonneg hp _ _)]
  refine (curvature_le hp _ _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [sq, ← mul_assoc]
  exact power_product_le hp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hx hy hy

theorem hasDerivAt_pairing_integral (hp : 2 < p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ ω, pairing p (v ω + s • w ω) (w ω) ∂μ)
      (∫ ω, curvature p (v ω + t • w ω) (w ω) ∂μ) t := by
  let K : ℝ := ‖t‖ + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (norm_nonneg _)
  have hs : Metric.ball (0 : ℝ) K ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds (by
    simp [Metric.mem_ball, dist_zero_right, K])
  have hF (s : ℝ) : Integrable (fun ω => pairing p (v ω + s • w ω) (w ω)) μ :=
    integrable_pairing hp.le (hv.add (hw.const_smul s)) hw
  have ht : AEStronglyMeasurable (fun ω => v ω + t • w ω) μ :=
    (hv.add (hw.const_smul t)).aestronglyMeasurable
  have hM := (integrable_majorant (by linarith) hv hw (zero_le_one.trans hK)).const_mul (p - 1)
  have hbound (ω : Ω) (s : ℝ) (h : s ∈ Metric.ball (0 : ℝ) K) :
      ‖curvature p (v ω + s • w ω) (w ω)‖ ≤ (p - 1) * (‖v ω‖ + K * ‖w ω‖) ^ p := by
    rw [Metric.mem_ball, dist_zero_right] at h
    exact norm_line_curvature_le hp.le _ _ hK h.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (.of_forall fun s => (hF s).aestronglyMeasurable) (hF t)
    (aestronglyMeasurable_curvature ht hw.aestronglyMeasurable)
    (.of_forall hbound) hM
    (.of_forall fun ω s _ => hasDerivAt_line_pairing (v ω) (w ω) s hp)).2

theorem integral_curvature_le (hp : 2 < p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) :
    (∫ ω, curvature p (v ω) (w ω) ∂μ) ≤
      moment μ p v ^ (1 - 2 / p) * ((p - 1) * moment μ p w ^ (2 / p)) := by
  have hInt := (integrable_weighted_norm_sq hp.le hv hw).const_mul (p - 1)
  calc
    _ ≤ ∫ ω, (p - 1) * (‖v ω‖ ^ (p - 2) * ‖w ω‖ ^ 2) ∂μ :=
      integral_mono_of_nonneg (.of_forall fun ω => curvature_nonneg hp.le _ _)
        hInt (.of_forall fun ω => curvature_le hp.le _ _)
    _ = (p - 1) * ∫ ω, ‖v ω‖ ^ (p - 2) * ‖w ω‖ ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ (p - 1) * (moment μ p v ^ (1 - 2 / p) * moment μ p w ^ (2 / p)) :=
      mul_le_mul_of_nonneg_left (weighted_norm_sq_le hp hv hw) (by linarith)
    _ = _ := by ring

end SigmaModel.Bg.LpSquare
