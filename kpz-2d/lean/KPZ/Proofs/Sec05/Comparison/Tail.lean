module

public import KPZ.Proofs.Sec05.Comparison.TailRatio
public import KPZ.Proofs.Sec05.Comparison.Measure
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Weighted spatial tails

On the good event, compare the entire product law at s to the product
law at 2s by the planar Gaussian density ratio.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.Comparison

/-- The box of configurations with all torus distances at most R. -/
@[expose] public def torusBox (l : ℝ≥0∞) (n : ℕ) (R : ℝ) : Set (Fin n → Plane) :=
  {X | ∀ i, torusNorm l (X i) ≤ R}

public theorem measurableSet_torusBox (l : ℝ≥0∞) (n : ℕ) (R : ℝ) :
    MeasurableSet (torusBox l n R) := by
  have he : torusBox l n R = ⋂ i : Fin n, {X | torusNorm l (X i) ≤ R} := by
    ext X
    simp only [torusBox, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_le
    ((continuous_infDist_pt (s := lattice l)).measurable.comp (measurable_pi_apply i))
    measurable_const

/-- Absolute multiplier mass of the configurations outside the box. -/
@[expose] public noncomputable def spatialTail (l : ℝ≥0∞) (n : ℕ) (R : ℝ)
    (W : Plane → ℝ) (A : Measure Plane) : ℝ≥0∞ :=
  ∫⁻ X : Fin (n + 2) → Plane in (torusBox l (n + 2) R)ᶜ,
    ENNReal.ofReal |W (X 0 - X 1)| ∂Measure.pi fun _ => A

public theorem spatialTail_le_absoluteMass {l : ℝ≥0∞} {n : ℕ} {R : ℝ} {W : Plane → ℝ}
    (hW : Measurable W) {A : Measure Plane} [IsProbabilityMeasure A] :
    spatialTail l n R W A ≤ absoluteMass W A := by
  rw [← lintegral_firstPair n hW A]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private theorem maximiser_withDensity_double {s : ℝ} (hs : 0 < s) (h : Height) :
    maximiser s h 0 = (maximiser (2 * s) h 0).withDensity
      (fun x => ENNReal.ofReal (Real.exp (logLoss s h - ‖x‖ ^ 2 / (4 * s)))) := by
  let f (x : Plane) := ENNReal.ofReal (heatKernel (2 * s) (0 - x) *
    Real.exp (h x - smoothedHeight (2 * s) h 0))
  let g (x : Plane) := ENNReal.ofReal (Real.exp (logLoss s h - ‖x‖ ^ 2 / (4 * s)))
  have hf : Measurable f := by unfold f heatKernel; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have he (x : Plane) :
      ENNReal.ofReal (heatKernel s (0 - x) * Real.exp (h x - smoothedHeight s h 0)) = f x * g x := by
    have hg₀ := (Real.exp_pos (logLoss s h - ‖x‖ ^ 2 / (4 * s))).le
    rw [density_double hs, ENNReal.ofReal_mul hg₀, mul_comm]
  change (volume.withDensity fun x =>
    ENNReal.ofReal (heatKernel s (0 - x) * Real.exp (h x - smoothedHeight s h 0))) =
      (volume.withDensity f).withDensity g
  rw [← withDensity_mul volume hf hg]
  simp only [he]
  rfl

/-- Restricting to the spatial tail makes the product density uniformly
exponentially small if the logarithmic loss stays below the chosen threshold. -/
public theorem spatialTail_good {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {n : ℕ} {s R : ℝ} (hs : 0 < s) (hs₂ : s ≤ 2) (hR : 0 ≤ R)
    {h : Height} (hh : IsPeriodic l h)
    (hgood : logLoss s h ≤ R ^ 2 / (16 * (n + 2 : ℕ)))
    {W : Plane → ℝ} (hW : Measurable W) :
    spatialTail l n R W (maximiser s h 0) ≤
      ENNReal.ofReal (Real.exp (-(R ^ 2) / 16)) * absoluteMass W (maximiser (2 * s) h 0) := by
  let A := maximiser s h 0
  let B := maximiser (2 * s) h 0
  let N := n + 2
  let E := (torusBox l N R)ᶜ
  let w (X : Fin N → Plane) := ENNReal.ofReal |W (X 0 - X 1)|
  let g (x : Plane) := ENNReal.ofReal (Real.exp (logLoss s h - ‖x‖ ^ 2 / (4 * s)))
  have hg : Measurable g := by unfold g; fun_prop
  have he : A = B.withDensity g := maximiser_withDensity_double hs h
  let _ : IsProbabilityMeasure B := Energy.probability_maximiser hl hlt (by positivity) hh 0
  let _ : IsProbabilityMeasure A := Energy.probability_maximiser hl hlt hs hh 0
  let _ : IsProbabilityMeasure (B.withDensity g) := he ▸ inferInstanceAs (IsProbabilityMeasure A)
  have hpi : Measure.pi (fun _ : Fin N => A) =
      (Measure.pi (fun _ : Fin N => B)).withDensity (fun X => ∏ i, g (X i)) :=
    (congrArg (fun M => Measure.pi (fun _ : Fin N => M)) he).trans
      (LocalTest.pi_withDensity _ _ (fun _ => hg))
  have hE : MeasurableSet E := (measurableSet_torusBox l N R).compl
  have hm : Measurable w := by
    have hπ (i : Fin N) : Measurable (fun X : Fin N → Plane => X i) := measurable_pi_apply i
    exact (hW.comp ((hπ 0).sub (hπ 1))).norm.ennreal_ofReal
  have hd : Measurable (fun X : Fin N → Plane => ∏ i, g (X i)) :=
    Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  change (∫⁻ X in E, w X ∂Measure.pi fun _ => A) ≤ _
  rw [← lintegral_indicator hE, hpi, lintegral_withDensity_eq_lintegral_mul _ hd (hm.indicator hE),
    ← lintegral_firstPair n hW B, ← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro X
  change (∏ i, g (X i)) * E.indicator w X ≤ ENNReal.ofReal (Real.exp (-(R ^ 2) / 16)) * w X
  by_cases hx : X ∈ E
  · rw [indicator_of_mem hx]
    apply mul_le_mul_of_nonneg_right _ bot_le
    have hex : ∃ i : Fin N, R < torusNorm l (X i) := by
      simpa only [E, torusBox, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] using hx
    obtain ⟨i,hi⟩ := hex
    have hi' := hi.trans_le (show torusNorm l (X i) ≤ ‖X i‖ from by
      simpa only [torusNorm, dist_zero_right] using
        infDist_le_dist_of_mem (x := X i) (WeightAux.zero_mem_lattice l))
    have hsum : R ^ 2 ≤ ∑ j : Fin N, ‖X j‖ ^ 2 := by
      refine (pow_le_pow_left₀ hR hi'.le 2).trans ?_
      exact Finset.single_le_sum (f := fun j : Fin N => ‖X j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simp only [g, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
    have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
    have hgood' := mul_le_mul_of_nonneg_left hgood hN.le
    change (N : ℝ) * logLoss s h ≤ (N : ℝ) * (R ^ 2 / (16 * N)) at hgood'
    rw [show (N : ℝ) * (R ^ 2 / (16 * N)) = R ^ 2 / 16 by field_simp [hN.ne']] at hgood'
    have hratio : R ^ 2 / 8 ≤ (∑ j : Fin N, ‖X j‖ ^ 2) / (4 * s) :=
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right hsum (by positivity))
    linarith only [hgood', hratio]
  · rw [indicator_of_notMem hx, mul_zero]
    exact bot_le

/-- Markov's inequality for the event on which the density ratio is large. -/
public theorem logLoss_bad_probability {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {μ : Measure Height} (hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    {s b L : ℝ} (hs : 0 < s) (hb : 0 < b) (hi : Integrable (logLoss s) μ)
    (hL : (∫ h, logLoss s h ∂μ) ≤ L) :
    μ {h | b < logLoss s h} ≤ ENNReal.ofReal (L / b) := by
  have hm := mul_meas_ge_le_lintegral (μ := μ) (measurable_logLoss s).ennreal_ofReal
    (ENNReal.ofReal b)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (hper.mono fun h hh => logLoss_nonneg hl hlt hs hh)] at hm
  have hsubset : {h : Height | b < logLoss s h} ⊆
      {h | ENNReal.ofReal b ≤ ENNReal.ofReal (logLoss s h)} :=
    fun h hh => ENNReal.ofReal_le_ofReal hh.le
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hb)
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hb.le, mul_div_cancel₀ _ hb.ne']
  exact (mul_le_mul_of_nonneg_left (measure_mono hsubset) bot_le).trans
    (hm.trans (ENNReal.ofReal_le_ofReal hL))

end KPZ.Comparison
