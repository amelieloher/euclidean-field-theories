module

public import Phi44.Proofs.S1314.Generator.CylinderIto
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Taking expectations in the cylinder Itô formula using uniform integrability. -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

namespace Phi44.Proofs.Generator

private theorem mean_zero_of_ae_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {M : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ}
    (hM : ∀ q, MemLp (M q) 2 P ∧ (∫ w, M q w ∂P) = 0 ∧ (∫ w, M q w ^ 2 ∂P) ≤ C)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n => M n w) atTop (𝓝 (Y w))) :
    Integrable Y P ∧ (∫ w, Y w ∂P) = 0 := by
  let A : ℝ≥0 := Real.sqrt (max C 0) |>.toNNReal
  have hA (q : ℕ) : eLpNorm (M q) 2 P ≤ A := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hM q).1.aestronglyMeasurable
    have h' : eLpNorm (M q) 2 P ^ 2 = ENNReal.ofReal (∫ w, M q w ^ 2 ∂P) := by
      convert h using 1
      · norm_num [ENNReal.rpow_natCast]
      · rw [ofReal_integral_eq_lintegral_ofReal (hM q).1.integrable_sq
          (ae_of_all P fun _ => sq_nonneg _)]
        apply lintegral_congr
        intro w
        rw [← sq_abs (M q w), ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
        norm_num [ENNReal.rpow_natCast]
    have hA' : (A : ℝ≥0∞) ^ 2 = ENNReal.ofReal (max C 0) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg A)]
      rw [show (A : ℝ) = Real.sqrt (max C 0) from Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_max_right _ _)]
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast, hA', h']
    exact ENNReal.ofReal_le_ofReal ((hM q).2.2.trans (le_max_left _ _))
  have hUI : UnifIntegrable M 1 P := by
    rw [unifIntegrable_iff]
    intro ε hε
    let d := ε / (A + 1 : ℝ≥0∞)
    have hd : d ≠ 0 := (ENNReal.div_pos hε.ne' (by simp)).ne'
    refine ⟨d ^ 2, pos_iff_ne_zero.mpr (pow_ne_zero _ hd), fun q s hs => ?_⟩
    have hpow : (d ^ 2) ^ (1 / 2 : ℝ) = d := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    calc
      _ ≤ eLpNorm (M q) 2 (P.restrict s) * (P.restrict s Set.univ) ^ (1 / 2 : ℝ) := by
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := P.restrict s)
          (by norm_num) (hM q).1.aestronglyMeasurable.restrict
        convert h using 2; norm_num
      _ ≤ (A : ℝ≥0∞) * d := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← hpow]
        exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hA q))
          (ENNReal.rpow_le_rpow hs (by norm_num))
      _ ≤ (A + 1 : ℝ≥0∞) * d := mul_le_mul' (by simp) le_rfl
      _ = ε := by
        rw [mul_comm, ENNReal.div_mul_cancel (by simp) (by simp)]
  have hU : UniformIntegrable M 1 P := by
    refine ⟨hUI, ⟨A * (P Set.univ).toNNReal ^ (1 / 2 : ℝ), fun q => ?_⟩⟩
    have hq := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (by norm_num) (hM q).1.aestronglyMeasurable
    norm_num at hq
    refine hq.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_toNNReal (measure_ne_top P _)]
    exact mul_le_mul' (hA q) le_rfl
  have hY := hU.memLp_of_ae_tendsto hlim
  have hI := memLp_one_iff_integrable.mp hY
  refine ⟨hI, ?_⟩
  have ht := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun q => (hM q).1.aestronglyMeasurable) hY hUI hlim
  have hnorm : Tendsto (fun q => (eLpNorm (M q - Y) 1 P).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hab (q : ℕ) : |∫ w, Y w ∂P| ≤ (eLpNorm (M q - Y) 1 P).toReal := by
    have hi := (hM q).1.integrable (by norm_num)
    have h := norm_integral_le_integral_norm (f := M q - Y) (μ := P)
    simp only [Pi.sub_apply] at h
    rw [integral_sub hi hI, (hM q).2.1, zero_sub, norm_neg, Real.norm_eq_abs] at h
    change _ ≤ ∫ w, ‖(M q - Y) w‖ ∂P at h
    rw [integral_norm_eq_lintegral_enorm (hi.sub hI).aestronglyMeasurable] at h
    rw [eLpNorm_one_eq_lintegral_enorm (hi.sub hI).aestronglyMeasurable]
    exact h
  have hzero := ge_of_tendsto hnorm (Eventually.of_forall hab)
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

/-- The tested cylinder Itô residual is integrable and has zero expectation. -/
public theorem cylinder_ito_tested {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m g : ℝ} {μ : Measure Field}
    {η : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}
    (hwalk : WalkBounds.Stmt) (hg : 0 ≤ g) (hφ : IsLangevinSolution m g μ η φ P)
    (S : Finset Site) {t : ℝ} (ht : 0 ≤ t)
    (F : EuclideanSpace ℝ S → ℝ) (hF : ContDiff ℝ 2 F)
    {D : ℝ} (hD : ∀ z, ‖fderiv ℝ F z‖ ≤ D) (G : Field → ℝ) (hG : Measurable G)
    {K : ℝ} (hK : ∀ u, ‖G u‖ ≤ K) :
    let Y (w : Ω) := G (φ 0 w) * (F (spinVec S (φ t w)) - F (spinVec S (φ 0 w)) -
      ∫ s in (0 : ℝ)..t, itoCylinderDrift S m g F (φ s w))
    Integrable Y P ∧ (∫ w, Y w ∂P) = 0 := by
  obtain ⟨M, C, hM, hlim⟩ := cylinder_ito_sums hwalk hg hφ S ht F hF hD G hG hK
  exact mean_zero_of_ae_limit hM (hlim.mono fun _ h => h.2)

end Phi44.Proofs.Generator
