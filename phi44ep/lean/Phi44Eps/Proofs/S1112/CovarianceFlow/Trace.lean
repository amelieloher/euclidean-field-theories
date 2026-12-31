module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Signed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.CutoffData.Transforms

/-!
# The trace of `ℛ_r`

Paper `paper/phi44eps.tex`, lines 4288–4294 and 4350: "The trace of `𝒫_r^{⊗4}` is a multiple of `𝒫_r * 𝒫_r`." So the transform of `tr_r(V - κ P^{⊗4})` is that of `tr_r V` minus a multiple of `P̂²`. The total variation of a
trace is at most `Q_r(0)` times that of the measure.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.CovFlow

/-! ### Four independent points -/

private theorem pi_four (P : Measure Space) [IsFiniteMeasure P] :
    (Measure.pi fun _ : Fin 4 => P) = ((P.prod P).prod (P.prod P)).map fun p => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
  have hm : Measurable fun p : (Space × Space) × (Space × Space) => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun p : (Space × Space) × (Space × Space) => ![p.1.1, p.1.2, p.2.1, p.2.2]) ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext p
    simp [Set.mem_pi, Fin.forall_fin_succ, and_assoc]
  rw [h, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four, mul_assoc, mul_assoc, mul_assoc]

/-- The first two and the last two points of `P^{⊗4}` are independent. -/
private theorem integral_star_four (P : Measure Space) [IsFiniteMeasure P] {k f : Space → ℝ} (hk : Continuous k) (hf : Continuous f) :
    ∫ z, k (z 2 - z 3) * f (z 0 - z 1) ∂(starConfig fun _ : Fin 4 => P) = (∫ p, k (p.1 - p.2) ∂P.prod P) * ∫ p, f (p.1 - p.2) ∂P.prod P := by
  have hc : Continuous fun z : Fin 4 → Space => k (z 2 - z 3) * f (z 0 - z 1) := by fun_prop
  have hp : Continuous (pinConfig : (Fin 4 → Space) → Fin 4 → Space) := by unfold pinConfig; fun_prop
  have hm : Continuous fun p : (Space × Space) × (Space × Space) => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hcp : Continuous fun z : Fin 4 → Space => k (pinConfig z 2 - pinConfig z 3) * f (pinConfig z 0 - pinConfig z 1) := hc.comp hp
  rw [starConfig, integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable, pi_four P, integral_map hm.measurable.aemeasurable hcp.aestronglyMeasurable, mul_comm, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [pinConfig, mul_comm]

private theorem integral_cos_sub {P : Measure Space} [IsFiniteMeasure P] (h : IsEvenMeasure P) (q : Space) : ∫ p, Real.cos ⟪q, p.1 - p.2⟫ ∂P.prod P = measureFourier P q ^ 2 := by
  have hc : Integrable (fun x : Space => Real.cos ⟪q, x⟫) P := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_cos_le_one _)
  have hs : Integrable (fun x : Space => Real.sin ⟪q, x⟫) P := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_sin_le_one _)
  simp only [inner_sub_right, Real.cos_sub]
  rw [integral_add (hc.mul_prod hc) (hs.mul_prod hs), integral_prod_mul (fun x => Real.cos ⟪q, x⟫) fun x => Real.cos ⟪q, x⟫,
    integral_prod_mul (fun x => Real.sin ⟪q, x⟫) fun x => Real.sin ⟪q, x⟫, integral_sin_of_even h, mul_zero, add_zero, sq, measureFourier]

private theorem integral_sin_sub {P : Measure Space} [IsFiniteMeasure P] (h : IsEvenMeasure P) (q : Space) : ∫ p, Real.sin ⟪q, p.1 - p.2⟫ ∂P.prod P = 0 := by
  have hc : Integrable (fun x : Space => Real.cos ⟪q, x⟫) P := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_cos_le_one _)
  have hs : Integrable (fun x : Space => Real.sin ⟪q, x⟫) P := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_sin_le_one _)
  simp only [inner_sub_right, Real.sin_sub]
  rw [integral_sub (hs.mul_prod hc) (hc.mul_prod hs), integral_prod_mul (fun x => Real.sin ⟪q, x⟫) fun x => Real.cos ⟪q, x⟫,
    integral_prod_mul (fun x => Real.cos ⟪q, x⟫) fun x => Real.sin ⟪q, x⟫, integral_sin_of_even h, mul_zero, zero_mul, sub_zero]

private theorem star_univ (P : Measure Space) [IsFiniteMeasure P] : (starConfig fun _ : Fin 4 => P) Set.univ = P Set.univ ^ 4 := by
  rw [starConfig, Measure.map_apply (by unfold pinConfig; fun_prop) MeasurableSet.univ, Set.preimage_univ, Measure.pi_univ, Fin.prod_const]

theorem isFiniteMeasure_star (P : Measure Space) [IsFiniteMeasure P] : IsFiniteMeasure (starConfig fun _ : Fin 4 => P) :=
  ⟨by rw [star_univ]; exact ENNReal.pow_lt_top (measure_lt_top _ _)⟩

/-! ### Traces -/

section Trace

variable {ε r : ℝ} (hd : 0 ≤ alphaExp ε * cutMass ε r)

private theorem continuous_cutDensity (ε r : ℝ) : Continuous (cutDensity ε r) := continuous_const.mul (CutoffData.continuous_heatKernel r)

include hd

theorem cutDensity_nonneg (x : Space) : 0 ≤ cutDensity ε r x := mul_nonneg hd (spaceHeatKernel_nonneg r x)

theorem cutDensity_le (x : Space) : cutDensity ε r x ≤ cutDensity ε r 0 := by
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hd
  rw [Real.exp_le_exp, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Left.neg_nonpos_iff]
  positivity

private theorem configTrace_univ_le (μ : Measure (Fin 4 → Space)) : configTrace (cutDensity ε r) (m := 2) μ Set.univ ≤ ENNReal.ofReal (cutDensity ε r 0) * μ Set.univ := by
  rw [configTrace, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_const]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (cutDensity_le hd _)

private theorem isFiniteMeasure_configTrace (μ : Measure (Fin 4 → Space)) [IsFiniteMeasure μ] : IsFiniteMeasure (configTrace (cutDensity ε r) (m := 2) μ) :=
  ⟨(configTrace_univ_le hd μ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

theorem tv_signedPairTrace_le (μ : SignedMeasure (Fin 4 → Space)) : tv (signedPairTrace ε r μ) ≤ cutDensity ε r 0 * tv μ := by
  have := isFiniteMeasure_configTrace hd μ.toJordanDecomposition.posPart
  have := isFiniteMeasure_configTrace hd μ.toJordanDecomposition.negPart
  have h0 := cutDensity_nonneg hd 0
  have h (ν : Measure (Fin 4 → Space)) [IsFiniteMeasure ν] : (configTrace (cutDensity ε r) (m := 2) ν).real Set.univ ≤ cutDensity ε r 0 * ν.real Set.univ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((configTrace_univ_le hd ν).trans_eq ?_)
    rw [ENNReal.ofReal_mul h0, ofReal_measureReal]
  refine (tv_map_le (by fun_prop) _).trans ((tv_signedDiff_le _ _).trans ((add_le_add (h _) (h _)).trans_eq ?_))
  rw [← mul_add, tv, ← μ.totalVariation_eq_variation, SignedMeasure.totalVariation, measureReal_add_apply]

/-- The integral against the trace of a signed measure. -/
theorem vintegral_signedPairTrace (μ : SignedMeasure (Fin 4 → Space)) {f : Space → ℝ} (hf : Continuous f) (hf1 : ∀ x, |f x| ≤ 1) :
    ∫ᵛ x, f x ∂•signedPairTrace ε r μ = ∫ᵛ z, cutDensity ε r (z 2 - z 3) * f (z 0 - z 1) ∂•μ := by
  have := isFiniteMeasure_configTrace hd μ.toJordanDecomposition.posPart
  have := isFiniteMeasure_configTrace hd μ.toJordanDecomposition.negPart
  have hc : Continuous fun z : Fin 2 → Space => f (z 0 - z 1) := by fun_prop
  have hi (ν : Measure (Fin 2 → Space)) [IsFiniteMeasure ν] : Integrable (fun z : Fin 2 → Space => f (z 0 - z 1)) ν :=
    .of_bound hc.aestronglyMeasurable 1 (.of_forall fun x => hf1 _)
  have hk := continuous_cutDensity ε r
  have hb (z : Fin 4 → Space) : |cutDensity ε r (z 2 - z 3) * f (z 0 - z 1)| ≤ cutDensity ε r 0 := by
    rw [abs_mul, abs_of_nonneg (cutDensity_nonneg hd _)]
    exact (mul_le_of_le_one_right (cutDensity_nonneg hd _) (hf1 _)).trans (cutDensity_le hd _)
  rw [signedPairTrace, VectorMeasure.integral_map (by fun_prop) hf.aestronglyMeasurable (vintegrable _ hc.aestronglyMeasurable fun _ => hf1 _), signedConfigTrace,
    KernelNorm.integral_signedDiff _ _ (hi _) (hi _), CutoffData.integral_configTrace hk (cutDensity_nonneg hd) _ hc, CutoffData.integral_configTrace hk (cutDensity_nonneg hd) _ hc,
    KernelNorm.integral_jordan μ (vintegrable μ (Continuous.aestronglyMeasurable (by fun_prop)) hb)]
  rfl

theorem integral_pairTrace (μ : Measure (Fin 4 → Space)) {f : Space → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂pairTrace ε r μ = ∫ z, cutDensity ε r (z 2 - z 3) * f (z 0 - z 1) ∂μ := by
  rw [pairTrace, integral_map (by fun_prop) hf.aestronglyMeasurable, CutoffData.integral_configTrace (continuous_cutDensity ε r) (cutDensity_nonneg hd) _ (by fun_prop)]
  rfl

private theorem vintegral_trace_defect (V : Measure (Fin 4 → Space)) [IsFiniteMeasure V] (P : Measure Space) [IsFiniteMeasure P] {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) {f : Space → ℝ} (hf : Continuous f)
    (hf1 : ∀ x, |f x| ≤ 1) :
    ∫ᵛ x, f x ∂•signedPairTrace ε r (signedDiff V (κ • starConfig fun _ => P)) =
      ∫ x, f x ∂pairTrace ε r V - κ.toReal * (∫ p, cutDensity ε r (p.1 - p.2) ∂P.prod P) * ∫ p, f (p.1 - p.2) ∂P.prod P := by
  have := isFiniteMeasure_star P
  have : IsFiniteMeasure (κ • starConfig fun _ : Fin 4 => P) := ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top hκ.lt_top (measure_lt_top _ _)⟩
  have hk := continuous_cutDensity ε r
  have hi (ν : Measure (Fin 4 → Space)) [IsFiniteMeasure ν] : Integrable (fun z : Fin 4 → Space => cutDensity ε r (z 2 - z 3) * f (z 0 - z 1)) ν := by
    refine .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (cutDensity ε r 0) (.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (cutDensity_nonneg hd _)]
    exact (mul_le_of_le_one_right (cutDensity_nonneg hd _) (hf1 _)).trans (cutDensity_le hd _)
  rw [vintegral_signedPairTrace hd _ hf hf1, KernelNorm.integral_signedDiff _ _ (hi _) (hi _), integral_pairTrace hd V hf, integral_smul_measure, integral_star_four P hk hf, smul_eq_mul, mul_assoc]

/-- The transform of `tr_r(V - κ P^{⊗4})`. -/
theorem fourier_trace_defect (V : Measure (Fin 4 → Space)) [IsFiniteMeasure V] {P : Measure Space} [IsFiniteMeasure P] (hP : IsEvenMeasure P) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (q : Space) :
    signedFourier (signedPairTrace ε r (signedDiff V (κ • starConfig fun _ => P))) q =
      measureFourier (pairTrace ε r V) q - κ.toReal * (∫ p, cutDensity ε r (p.1 - p.2) ∂P.prod P) * measureFourier P q ^ 2 := by
  rw [signedFourier, vintegral_trace_defect hd V P hκ (by fun_prop) fun _ => Real.abs_cos_le_one _, integral_cos_sub hP]
  rfl

theorem sineFree_trace_defect {V : Measure (Fin 4 → Space)} [IsFiniteMeasure V] (hV : IsEvenMeasure V) {P : Measure Space} [IsFiniteMeasure P] (hP : IsEvenMeasure P) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) :
    SineFree (signedPairTrace ε r (signedDiff V (κ • starConfig fun _ => P))) := fun q => by
  have hk := continuous_cutDensity ε r
  have hn (x : Space) : cutDensity ε r (-x) = cutDensity ε r x := by simp only [cutDensity, spaceHeatKernel, norm_neg]
  have hc : Continuous fun z : Fin 4 → Space => cutDensity ε r (z 2 - z 3) * Real.sin ⟪q, z 0 - z 1⟫ := by fun_prop
  have h1 : ∫ z, cutDensity ε r (z 2 - z 3) * Real.sin ⟪q, z 0 - z 1⟫ ∂V = 0 := by
    have h2 := integral_map (μ := V) (φ := fun z => -z) (by fun_prop) hc.aestronglyMeasurable
    rw [show V.map (fun z => -z) = V from hV] at h2
    simp only [Pi.neg_apply, ← neg_sub', hn, inner_neg_right, Real.sin_neg, mul_neg, integral_neg] at h2
    linarith
  rw [vintegral_trace_defect hd V P hκ (by fun_prop) fun _ => Real.abs_sin_le_one _, integral_sin_sub hP, mul_zero, sub_zero, integral_pairTrace hd V (by fun_prop), h1]

theorem tv_trace_defect_le (V : Measure (Fin 4 → Space)) [IsFiniteMeasure V] (P : Measure Space) [IsFiniteMeasure P] {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) :
    tv (signedPairTrace ε r (signedDiff V (κ • starConfig fun _ => P))) ≤ cutDensity ε r 0 * (V.real Set.univ + κ.toReal * P.real Set.univ ^ 4) := by
  have := isFiniteMeasure_star P
  have : IsFiniteMeasure (κ • starConfig fun _ : Fin 4 => P) := ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top hκ.lt_top (measure_lt_top _ _)⟩
  refine (tv_signedPairTrace_le hd _).trans (mul_le_mul_of_nonneg_left ((tv_signedDiff_le _ _).trans_eq ?_) (cutDensity_nonneg hd 0))
  rw [measureReal_def (κ • _), Measure.smul_apply, star_univ, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, measureReal_def P]

end Trace

end Phi44Eps.Proofs.CovFlow
