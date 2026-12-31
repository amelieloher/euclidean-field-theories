module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.CutoffData.Limits
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Mass.Kernels

/-!
# Masses and moments of the fixed point with a cutoff

Paper `paper/phi44eps.tex`, lines 4271–4277. `cutoffFixedPointDataMass_of` proves `CutoffFixedPointData.partMass.Stmt`: the total masses follow from those of `P_*` and `μ_{2,*}`. `cutoffFixedPointDataMoments_of` proves
`CutoffFixedPointData.partMoments.Stmt` (e.ampl.moments): the bounds (e.flow.weak) of the weak region hold for the critical field at every late length, and they pass to the limit.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open CutoffData

/-- **The masses** (line 4271), from the statements of Section 10. -/
theorem cutoffFixedPointDataMass_of (h1 : Phi44Eps.FixedPointData.Stmt) (_h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt)
    (_h3 : Phi44Eps.FixedPointLimits.partStationary.Stmt) (_h4 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) : Phi44Eps.CutoffFixedPointData.partMass.Stmt := by
  obtain ⟨ε₀, C, hε₀, H⟩ := h1
  refine ⟨C, min ε₀ (1 / 5), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨hy, hy'⟩, hg, hg0, hP, -, -, -, -, hm⟩ := H ε h0 (hlt.trans_le (min_le_left _ _))
  have hε1 : ε ≤ 1 / 5 := (hlt.trans_le (min_le_right _ _)).le
  refine ⟨hy, hy', hg, hP, fun n _ => inferInstance, fun r hr => ?_⟩
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (by linarith) (Cutoff.cutMass_pos h0.le hε1 one_pos).le
  have h1 : Measurable fun x : Space => r • x := by fun_prop
  have h2 : Measurable fun (z : Fin (2 * 2) → Space) i => r • z i := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [fixedCutCov, Measure.smul_apply, Measure.map_apply h1 MeasurableSet.univ, Set.preimage_univ, measure_univ, smul_eq_mul, mul_one, fixedScaledChi_mul_rpow ε hr]
  · rw [fixedCutShape, Measure.smul_apply, Measure.map_apply h2 MeasurableSet.univ, Set.preimage_univ, hm, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      ← fixedScaledChi_mul_rpow ε hr]
    congr 1
    have h3 : r ^ (((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1)) = r ^ (-ε) * (r ^ alphaExp ε) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      unfold alphaExp
      push_cast
      ring
    rw [h3]
    ring

private theorem pairDistSum_nonneg (k : ℕ) {m : ℕ} (z : Fin m → Space) : 0 ≤ pairDistSum k z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

private theorem continuous_pairDistSum (k m : ℕ) : Continuous (pairDistSum k : (Fin m → Space) → ℝ) := by unfold pairDistSum; fun_prop

private theorem pair_le {m : ℕ} (z : Fin m → Space) (i j : Fin m) : ‖z i - z j‖ ^ 2 ≤ pairDistSum 2 z := by
  have h (i j : Fin m) (hij : i < j) : ‖z i - z j‖ ^ 2 ≤ pairDistSum 2 z :=
    (single_le_sum (f := fun j => ‖z i - z j‖ ^ 2) (fun _ _ => by positivity) (mem_Ioi.2 hij)).trans
      (single_le_sum (f := fun i => ∑ j ∈ Ioi i, ‖z i - z j‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ i))
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · simpa using pairDistSum_nonneg 2 z
  · rw [norm_sub_rev]
    exact h j i hij

private theorem configDiam_sq_le {m : ℕ} (z : Fin m → Space) : configDiam z ^ 2 ≤ pairDistSum 2 z := by
  have h0 := pairDistSum_nonneg 2 z
  have h : configDiam z ≤ √(pairDistSum 2 z) := by
    refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (pair_le z i j)
  calc configDiam z ^ 2 ≤ √(pairDistSum 2 z) ^ 2 := pow_le_pow_left₀ Metric.diam_nonneg h 2
    _ = _ := Real.sq_sqrt h0

private theorem growth_pairDistSum {m : ℕ} : ∃ (A : ℝ) (p : ℕ), ∀ z : Fin m → Space, |1 + pairDistSum 2 z| ≤ A * (1 + ‖z‖) ^ p := by
  refine ⟨1 + ∑ i : Fin m, ∑ j ∈ Ioi i, 4, 2, fun z => ?_⟩
  have h0 := pairDistSum_nonneg 2 z
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
  rw [abs_of_nonneg (by linarith), add_mul, one_mul, sum_mul]
  refine add_le_add h1 (sum_le_sum fun i _ => ?_)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h2 : ‖z i - z j‖ ≤ 2 * (1 + ‖z‖) := (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm z i, norm_le_pi_norm z j])
  calc ‖z i - z j‖ ^ 2 ≤ (2 * (1 + ‖z‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = _ := by ring

/-- **The moments** (e.ampl.moments, line 4275), from the statements of Section 10. -/
theorem cutoffFixedPointDataMoments_of (h1 : Phi44Eps.FixedPointData.Stmt) (h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt)
    (_h3 : Phi44Eps.FixedPointLimits.partStationary.Stmt) (_h4 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) : Phi44Eps.CutoffFixedPointData.partMoments.Stmt := by
  obtain ⟨ε₁, C₁, hε₁, H1⟩ := h1
  obtain ⟨Cw, ε₂, hCw, hε₂, H2⟩ := exists_criticalLimits h2
  obtain ⟨d, hd, D, hdD⟩ := InsertionMass.exists_cutMass_bounds le_rfl
  -- absolute bounds of `g_*/ε` and of `χ̄_*`
  let G : ℝ := 2 * Real.pi ^ 2 / 9 + |C₁|
  let X : ℝ := (1 + |C₁|) / d
  have hG : 0 ≤ G := by positivity
  have hX : 0 ≤ X := by positivity
  refine ⟨X * (1 + Cw) + (X ^ 4 * ((6 + Cw) * G) + X ^ 6 * (Cw * G ^ 2)), min (min ε₁ ε₂) (1 / 5), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hlt
  obtain ⟨⟨hy, hy'⟩, hg, hg0, hP, -, -, -, -, hm⟩ := H1 ε h0 e1
  have H := H2 ε h0 e2
  have hgl := H.coupling hg0 hm
  have hgε : fixedCoupling ε ≤ G * ε := by
    have h := (abs_le.1 hg).2
    have h3 : C₁ * ε ^ 2 ≤ |C₁| * ε := (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg ε)).trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
    change _ ≤ (2 * Real.pi ^ 2 / 9 + |C₁|) * ε
    rw [add_mul]
    linarith
  have hχ0 : 0 ≤ fixedScaledChi ε := div_nonneg (by linarith) (Cutoff.cutMass_pos h0.le e3.le one_pos).le
  have hχ : fixedScaledChi ε ≤ X := by
    refine div_le_div₀ (by positivity) (hy'.trans ?_) hd (hdD ε ⟨h0.le, e3.le⟩).1
    have h3 : C₁ * ε ≤ |C₁| * 1 := mul_le_mul (le_abs_self C₁) (by linarith) h0.le (abs_nonneg _)
    linarith
  have hprof : ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ 2) ∂fixedProfile ε ≤ ENNReal.ofReal (1 + Cw) := by
    have h3 := lintegral_le_of_limit (c := fun _ => Cw) H.profile (F := fun x => ‖x‖ ^ 2) (by fun_prop) (fun x => by positivity)
      ⟨1, 2, fun x => by rw [abs_of_nonneg (by positivity), one_mul]; exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2⟩ tendsto_const_nhds
      (H.bounds.mono fun k hk => ⟨hCw, hk.profile⟩)
    simp only [ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_add zero_le_one hCw]
    gcongr
  have hfour : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum 2 z) ∂fixedShape ε 2 ≤ ENNReal.ofReal ((6 + Cw) * fixedCoupling ε) := by
    refine lintegral_le_of_limit (F := fun z => 1 + pairDistSum 2 z) (H.shape 2 (by norm_num)) (continuous_const.add (continuous_pairDistSum 2 _)) (fun z => by linarith [pairDistSum_nonneg 2 z]) growth_pairDistSum
      (hgl.const_mul (6 + Cw)) ?_
    filter_upwards [H.bounds, pos_eventually] with k hk hk0
    have hgk := H.coupling_pos hk0
    refine ⟨by positivity, ?_⟩
    simp only [ENNReal.ofReal_add zero_le_one (pairDistSum_nonneg 2 _)]
    rw [lintegral_add_left measurable_const, lintegral_const, H.mass_two hk0, ENNReal.ofReal_one, one_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add le_rfl hk.quartic
  have hsix : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum 2 z) ∂fixedShape ε 3 ≤ ENNReal.ofReal (Cw * fixedCoupling ε ^ 2) :=
    lintegral_le_of_limit (F := fun z => 1 + pairDistSum 2 z) (H.shape 3 (by norm_num)) (continuous_const.add (continuous_pairDistSum 2 _)) (fun z => by linarith [pairDistSum_nonneg 2 z]) growth_pairDistSum
      ((hgl.pow 2).const_mul Cw) (H.bounds.mono fun k hk => ⟨by positivity, hk.sextic⟩)
  have hcut (n : ℕ) {B : ℝ} (hB : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum 2 z) ∂fixedShape ε n ≤ ENNReal.ofReal B) :
      ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂fixedCutShape ε n 1 ≤ ENNReal.ofReal (fixedScaledChi ε ^ (2 * n) * B) := by
    have h3 : (fixedShape ε n).map (fun z i => (1 : ℝ) • z i) = fixedShape ε n := by simp only [one_smul]; exact Measure.map_id
    rw [fixedCutShape, h3, Real.one_rpow, mul_one, lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by linarith [configDiam_sq_le z])).trans hB
  have hp2 : 0 ≤ X ^ 4 * ((6 + Cw) * G) := by positivity
  have hp3 : 0 ≤ X ^ 6 * (Cw * G ^ 2) := by positivity
  have hp1 : 0 ≤ X * (1 + Cw) := by positivity
  refine ⟨?_, ?_⟩
  · have h3 : (fixedProfile ε).map (fun x => (1 : ℝ) • x) = fixedProfile ε := by simp only [one_smul]; exact Measure.map_id
    rw [fixedCutCov, h3, Real.one_rpow, mul_one, lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul_right hprof _).trans ?_
    rw [← ENNReal.ofReal_mul hχ0]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hχ (by positivity)).trans (by linarith))
  · rintro n (rfl | rfl)
    · refine (hcut 2 hfour).trans (ENNReal.ofReal_le_ofReal ?_)
      calc fixedScaledChi ε ^ (2 * 2) * ((6 + Cw) * fixedCoupling ε) ≤ X ^ (2 * 2) * ((6 + Cw) * (G * ε)) := by gcongr
        _ = X ^ 4 * ((6 + Cw) * G) * ε ^ (2 - 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine (hcut 3 hsix).trans (ENNReal.ofReal_le_ofReal ?_)
      calc fixedScaledChi ε ^ (2 * 3) * (Cw * fixedCoupling ε ^ 2) ≤ X ^ (2 * 3) * (Cw * (G * ε) ^ 2) := by gcongr
        _ = X ^ 6 * (Cw * G ^ 2) * ε ^ (3 - 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Phi44Eps.Proofs
