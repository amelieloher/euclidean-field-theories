module

public import KPZ.Proofs.Sec08.TailsHeight.MassLimit
public import Mathlib.Analysis.Convex.Function
import KPZ.Proofs.Foundations.Law.Approx
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Continuity of the survival formula in the mass

The cap in Step 3 of the proof of Lemma 8.2 is bounded and Lipschitz in the mass for
every fixed level. The (L^1) convergence there can therefore be used before taking logarithms.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.TailsHeight

/-- The expected capped mass at level `z`. -/
@[expose] public noncomputable def cappedMass {Ω : Type*} [MeasurableSpace Ω]
    {l : ℝ≥0∞} {U : Type*} [MeasurableSpace U] (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)
    (c : ℝ) (μ : Measure U) (f : U → NoiseSpace l) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, min 1 ((∫⁻ u, ENNReal.ofReal (testWeight ξ c (f u) ω) ∂μ) /
    ENNReal.ofReal (Real.exp z)) ∂P

section
variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure U} [IsProbabilityMeasure μ]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)

include hξ

omit [IsProbabilityMeasure P] in
private theorem measurable_weight {f : U → NoiseSpace l} (hf : Measurable f) (c : ℝ) :
    Measurable (fun p : U × Ω => testWeight ξ c (f p.1) p.2) :=
  ((Foundations.Law.measurable_eval hξ hf).sub_const c).exp

/-- The expected capped mass is strictly positive for every finite level. -/
public theorem cappedMass_pos {f : U → NoiseSpace l} (hf : Measurable f) (c z : ℝ) :
    0 < (cappedMass P ξ c μ f z).toReal := by
  let M := fun ω => ∫⁻ u, ENNReal.ofReal (testWeight ξ c (f u) ω) ∂μ
  have hm : Measurable M :=
    (ENNReal.measurable_ofReal.comp (measurable_weight hξ hf c)).lintegral_prod_left'
  have hpos (ω : Ω) : 0 < M ω := by
    have hh : Measurable (fun u => testWeight ξ c (f u) ω) :=
      (measurable_weight hξ hf c).comp (measurable_id.prodMk measurable_const)
    have hs : Function.support (fun u => ENNReal.ofReal (testWeight ξ c (f u) ω)) = univ :=
      eq_univ_of_forall fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    change 0 < ∫⁻ u, ENNReal.ofReal (testWeight ξ c (f u) ω) ∂μ
    rw [lintegral_pos_iff_support hh.ennreal_ofReal, hs, measure_univ]
    exact one_pos
  have h₀ (ω : Ω) : 0 < min 1 (M ω / ENNReal.ofReal (Real.exp z)) := by
    refine lt_min one_pos ?_
    exact ENNReal.div_pos (hpos ω).ne' ENNReal.ofReal_ne_top
  unfold cappedMass
  apply ENNReal.toReal_pos
  · have hs : Function.support (fun ω => min 1 (M ω / ENNReal.ofReal (Real.exp z))) = univ :=
      eq_univ_of_forall fun ω => (h₀ ω).ne'
    rw [← pos_iff_ne_zero, lintegral_pos_iff_support (measurable_const.min (hm.div_const _)),
      hs, measure_univ]
    exact one_pos
  · refine ne_of_lt ((lintegral_mono fun _ => min_le_left _ _).trans_lt ?_)
    rw [lintegral_one, measure_univ]
    exact ENNReal.one_lt_top

omit hξ in
private theorem integrable_cap {M : Ω → ℝ} (hM : AEStronglyMeasurable M P) (h₀ : ∀ ω, 0 ≤ M ω) :
    Integrable (fun ω => min 1 (M ω)) P :=
  (integrable_const (1 : ℝ)).mono'
    ((LipschitzWith.id.const_min 1).continuous.comp_aestronglyMeasurable hM)
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (le_min zero_le_one (h₀ ω))).trans_le (min_le_left _ _))

private theorem cappedMass_real {f : U → NoiseSpace l} (hf : Measurable f) (c z R : ℝ)
    (hR : ∀ u, ‖f u‖ ≤ R) :
    (cappedMass P ξ c μ f z).toReal =
      ∫ ω, min 1 (testMass ξ c μ f ω / Real.exp z) ∂P := by
  have hi := integrable_testMass (μ := μ) hξ hf c R hR
  have hm : AEStronglyMeasurable (fun ω => min 1 (testMass ξ c μ f ω / Real.exp z)) P :=
    (integrable_cap (hi.div_const _).aestronglyMeasurable
      (fun _ => div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le)
      ).aestronglyMeasurable
  have hr (ω : Ω) : 0 ≤ min 1 (testMass ξ c μ f ω / Real.exp z) := by
    exact le_min zero_le_one (div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hr) hm]
  unfold cappedMass
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [ae_testMass_eq_lintegral (μ := μ) hξ hf c R hR] with ω hω
  rw [← hω, ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]

/-- The capped mass converges when the tests converge pointwise in Hilbert norm under a
common norm bound. -/
public theorem cappedMass_tendsto {f : ℕ → U → NoiseSpace l} {g : U → NoiseSpace l}
    (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (c z R : ℝ) (hR : ∀ j u, ‖f j u‖ ≤ R) (hgR : ∀ u, ‖g u‖ ≤ R)
    (hlim : ∀ u, Tendsto (fun j => f j u) atTop (𝓝 (g u))) :
    Tendsto (fun j => (cappedMass P ξ c μ (f j) z).toReal) atTop
      (𝓝 (cappedMass P ξ c μ g z).toReal) := by
  simp_rw [cappedMass_real hξ (hf _) c z R (hR _), cappedMass_real hξ hg c z R hgR]
  let r := Real.exp z
  let A := fun j ω => min 1 (testMass ξ c μ (f j) ω / r)
  let B := fun ω => min 1 (testMass ξ c μ g ω / r)
  have hi (j : ℕ) : Integrable (A j) P :=
    integrable_cap ((integrable_testMass hξ (hf j) c R (hR j)).div_const r).aestronglyMeasurable
      (fun _ => div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hj : Integrable B P :=
    integrable_cap ((integrable_testMass hξ hg c R hgR).div_const r).aestronglyMeasurable
      (fun _ => div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hlim' := tendsto_integral_abs_mass_sub (μ := μ) hξ hf hg c R hR hgR hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := hlim'.div_const r
  rw [zero_div] at h
  refine squeeze_zero_norm (fun j => ?_) h
  change ‖‖(∫ ω, A j ω ∂P) - ∫ ω, B ω ∂P‖‖ ≤ _
  rw [norm_norm, ← integral_sub (hi j) hj]
  refine (norm_integral_le_integral_norm (fun ω => A j ω - B ω)).trans ?_
  rw [← integral_div]
  refine integral_mono ((hi j).sub hj).norm
    (((integrable_testMass hξ (hf j) c R (hR j)).sub (integrable_testMass hξ hg c R hgR)).norm.div_const r)
    (fun ω => ?_)
  have hmin : LipschitzWith 1 (fun t : ℝ => min 1 t) := LipschitzWith.id.const_min 1
  have hm := hmin.dist_le_mul (testMass ξ c μ (f j) ω / r) (testMass ξ c μ g ω / r)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (Real.exp_pos _).le] at hm
  exact hm

end

end KPZ.TailsHeight
