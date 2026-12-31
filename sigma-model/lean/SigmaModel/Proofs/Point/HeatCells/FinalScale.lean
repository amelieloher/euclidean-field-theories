module

public import SigmaModel.Proofs.Point.HeatCells.Uniform
public import SigmaModel.Proofs.Point.HeatCells.Rescale
public import SigmaModel.Proofs.Point.HeatCells.Finish

/-! Change the cell stiffness to B(r) and assemble the estimates of L7680–L7704. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem sqrt_ratio {x y C : ℝ} (hC : 0 ≤ C) (hx : 0 < x)
    (hy : 0 < y) (hxy : x ≤ 2 * y) : C / Real.sqrt y ≤ 2 * C / Real.sqrt x := by
  have hs : Real.sqrt x ≤ 2 * Real.sqrt y := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hx.le, mul_pow, Real.sq_sqrt hy.le]
    linarith
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hx)).2
  nlinarith [mul_le_mul_of_nonneg_left hs hC]

theorem rescaled_cell {n l R ell : ℕ} [NeZero R] (hn : 3 ≤ n) {β B b K C D : ℝ}
    (hβ : 0 < β) (hB : 1 ≤ B) (hb : 1 ≤ b) (hhalf : B / 2 ≤ b)
    (hbb : b ≤ B) (hgap : B - b ≤ D) (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (o : Site R R) (hell : 0 < ell) (w : CellWitness n l R ell β b K C o) :
    let S := spinAmplitude n l β B
    let M := max 1 (spinNu n l) * D
    eLpNorm (fun q => ‖cellAverage l S (mobCellSpins (s := ell) o q)‖ - 1)
      2 (torusLaw β R R n) ≤ ENNReal.ofReal ((2 * C + M) / B) ∧
    eLpNorm (fun q => cellAverage l S (mobCellSpins (s := ell) o q) -
      w.H (w.y (ambient (mobCellSpins o q)))) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal ((2 * C + M * (1 + 2 * K)) / Real.sqrt B) ∧
    eLpNorm (fun q => MassLocalDirection.jacobianSize w.y (mobCellSpins o q)) 2
      (torusLaw β R R n) ≤ ENNReal.ofReal (2 * C / (ell * Real.sqrt (B / β))) := by
  dsimp only
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let α := spinAmplitude n l β b / spinAmplitude n l β B
  let M := max 1 (spinNu n l) * D
  have hB' : 0 < B := by linarith
  have hb' : 0 < b := by linarith
  have hS : 0 < spinAmplitude n l β B := by unfold spinAmplitude; positivity
  have hS' : 0 < spinAmplitude n l β b := by unfold spinAmplitude; positivity
  obtain ⟨hα, hα', hαgap⟩ := amplitude_ratio (l := l) hn hβ hB' hb' hbb hgap
  let U (q : Config (Site R R) n) := cellAverage l (spinAmplitude n l β b)
    (mobCellSpins (s := ell) o q)
  let V (q : Config (Site R R) n) := w.H (w.y (ambient (mobCellSpins o q)))
  have hV : eLpNorm V 2 μ ≤ ENNReal.ofReal (1 + 2 * K) := by
    have hlocal : Continuous (fun q : Config (MobOffset ell) n => w.H (w.y (ambient q))) :=
      (w.smooth_H.comp w.smooth_y).continuous.comp (continuous_pi fun d =>
        continuous_subtype_val.comp (continuous_apply d))
    have hc : Continuous V := hlocal.comp (MassLocalDirection.continuous_cell o)
    have hh := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) hc.aestronglyMeasurable
      (ae_of_all _ fun q => w.size_H _ (w.unit_y (mobCellSpins o q)))
    simpa using hh
  have he (q : Config (Site R R) n) : cellAverage l (spinAmplitude n l β B)
      (mobCellSpins (s := ell) o q) = α • U q :=
    cellAverage_rescale hS.ne' hS'.ne' _
  simp_rw [he]
  have hlen := rescale_length (μ := μ) (f := U) (div_nonneg hC hb'.le)
    hα.le hα' w.length
  have hdiff := rescale_difference (μ := μ) (f := U) (g := V)
    (div_nonneg hC (Real.sqrt_nonneg _)) (by positivity : 0 ≤ 1 + 2 * K)
    hα.le hα' w.error hV
  refine ⟨hlen.trans (ENNReal.ofReal_le_ofReal ?_),
    hdiff.trans (ENNReal.ofReal_le_ofReal ?_), w.gradient.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h : C / b ≤ 2 * C / B := (div_le_div_iff₀ hb' hB').2 (by nlinarith)
    rw [add_div]
    exact add_le_add h hαgap
  · have hM : 0 ≤ M := by dsimp [M]; positivity
    have hm := div_le_div_of_nonneg_left hM (Real.sqrt_pos.mpr hB')
      (Real.sqrt_le_self_iff.mpr (Or.inr hB))
    rw [add_div, mul_div_assoc]
    refine add_le_add ?_ ?_
    · simpa only [mul_div_assoc] using sqrt_ratio hC hB' hb' (by linarith)
    · rw [mul_comm M, mul_div_assoc]
      nlinarith only [mul_le_mul_of_nonneg_left (hαgap.trans hm)
        (show 0 ≤ 1 + 2 * K by positivity)]
  · have hell' : 0 < (ell : ℝ) := by positivity
    have hh := sqrt_ratio (C := C / ell) (by positivity) (div_pos hB' hβ)
      (div_pos hb' hβ) (by rw [← mul_div_assoc]; gcongr; linarith)
    convert hh using 1 <;> ring

end

end SigmaModel.PointHeatCells
