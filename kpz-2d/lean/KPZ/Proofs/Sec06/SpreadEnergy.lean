module

public import KPZ.Statements.Sec06.MeasurementEnergies
import KPZ.Proofs.Sec06.SpreadEnergy.Heat
import KPZ.Proofs.Foundations.Flow.Weak.MildHeat
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec06.FirstOrder.Density
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.Moments
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Closed.MeanVelocityPartIdentity
import KPZ.Proofs.Sec06.Spread
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The maximiser at infinite smoothing time and the spread

The maximiser of (2.3) converges to the Gibbs density as the smoothing time grows. Lemma 6.1
and Corollary 5.3 express the spread through the difference of the two squared energy norms.
-/

open Filter MeasureTheory KPZ.Foundations KPZ.Foundations.HeightHeat
open scoped ENNReal Topology

namespace KPZ

namespace HelfferSjostrand.Spread

private theorem exp_height_bound {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) : ∃ B : ℝ, 0 < B ∧ ∀ y, |Real.exp (h y)| ≤ B := by
  obtain ⟨C, hC⟩ := Tools.bounded_of_periodic hl hlt hp
  refine ⟨Real.exp C, Real.exp_pos _, fun y => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC y))

private theorem gibbs_normalizer {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) :
    IntegrableOn (fun y => Real.exp (h y)) (cell l) ∧
      0 < ∫ y in cell l, Real.exp (h y) := by
  let := isFiniteMeasure_cell hl hlt
  obtain ⟨B, _, hB⟩ := exp_height_bound hl hlt hp
  have hm := Real.measurable_exp.comp h.continuous.measurable
  have hi := Integrable.of_bound (μ := volume.restrict (cell l))
    hm.aestronglyMeasurable B (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hB y))
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).2 ?_⟩
  rw [show Function.support (fun y => Real.exp (h y)) = Set.univ from
    Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne'), Measure.restrict_apply_univ,
    Tools.volume_cell_eq hl hlt]
  exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (ENNReal.toReal_pos hl.ne' hlt.ne))

private theorem partition_limit {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) (x : Plane) :
    Tendsto (fun s => heatAverage s (fun y => Real.exp (h y)) x) atTop
      (𝓝 ((l.toReal ^ 2)⁻¹ * ∫ y in cell l, Real.exp (h y))) := by
  let := isFiniteMeasure_cell hl hlt
  let V := (l.toReal ^ 2)⁻¹
  let g (y : Plane) := Real.exp (h y)
  obtain ⟨B, hB₀, hB⟩ := exp_height_bound hl hlt hp
  obtain ⟨b, hb, herror⟩ := heat_uniform_error hl hlt
  have hg : Measurable g := Real.measurable_exp.comp h.continuous.measurable
  have hgp : IsPeriodic l g := fun a ha y => congrArg Real.exp (hp a ha y)
  have he (y : Plane) : Tendsto (fun s => periodize l (heatKernel s) (x - y)) atTop (𝓝 V) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (herror.mono fun s hs => hs _) hb
  rw [← integral_const_mul]
  refine (tendsto_integral_filter_of_norm_le_const
    (F := fun s y => periodize l (heatKernel s) (x - y) * g y)
    (μ := volume.restrict (cell l)) ?_ ?_ (ae_of_all _ fun y => (he y).mul_const (g y))).congr' ?_
  · exact Eventually.of_forall fun s =>
      (((KPZ.Contraction.periodicHeat_measurable l s).comp
        (measurable_const.sub measurable_id)).mul hg).aestronglyMeasurable
  · refine ⟨(V + 1) * B, ?_⟩
    filter_upwards [herror, hb.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      eventually_gt_atTop (0 : ℝ)] with s hserr hbs hs
    refine ae_of_all _ fun y => ?_
    have hpos := freeHeat_periodized_pos
      (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hs (x - y)
    rw [norm_mul, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hB y) (abs_nonneg _) (by positivity)
    have h := (le_abs_self _).trans ((hserr (x - y)).trans hbs)
    linarith only [h]
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun s hs =>
      (flowMild_heat_unfold hl hlt hs x hg hgp hB).2

end HelfferSjostrand.Spread

open HelfferSjostrand.Spread

/-- The torus density of the maximiser in (2.3) converges to the Gibbs density in variation. -/
public theorem maximiserLimit : MaximiserLimit.Stmt := by
  intro l hl hlt h hp x
  let := isFiniteMeasure_cell hl hlt
  let V := (l.toReal ^ 2)⁻¹
  let g (y : Plane) := Real.exp (h y)
  let Z := ∫ y in cell l, g y
  let A (s : ℝ) := heatAverage s g x
  have hZ : 0 < Z := (gibbs_normalizer hl hlt hp).2
  have hV : 0 < V := inv_pos.mpr (sq_pos_of_pos (ENNReal.toReal_pos hl.ne' hlt.ne))
  have hlim : Tendsto A atTop (𝓝 (V * Z)) := partition_limit hl hlt hp x
  have hhalf : 0 < V * Z / 2 := half_pos (mul_pos hV hZ)
  obtain ⟨B, hB₀, hB⟩ := exp_height_bound hl hlt hp
  obtain ⟨b, hb, herror⟩ := heat_uniform_error hl hlt
  have hden := hlim.eventually_const_le (show V * Z / 2 < V * Z from
    half_lt_self (mul_pos hV hZ))
  let F (s : ℝ) (y : Plane) := |periodize l (heatKernel s) (x - y) * g y / A s - g y / Z|
  have hF (y : Plane) : Tendsto (fun s => F s y) atTop (𝓝 0) := by
    have hk : Tendsto (fun s => periodize l (heatKernel s) (x - y)) atTop (𝓝 V) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        (herror.mono fun s hs => hs _) hb
    have ht := (((hk.mul_const (g y)).div hlim (mul_pos hV hZ).ne').sub_const (g y / Z)).abs
    have he : |V * g y / (V * Z) - g y / Z| = 0 := by
      rw [mul_div_mul_left _ _ hV.ne', sub_self, abs_zero]
    rwa [he] at ht
  have ht := tendsto_integral_filter_of_norm_le_const (F := F)
    (μ := volume.restrict (cell l)) (f := fun _ => 0) ?_ ?_ (ae_of_all _ hF)
  · rw [integral_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hden] with s hs
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    have ha : 0 < A s := hhalf.trans_le hs
    have he : Real.exp (smoothedHeight s h x) = A s := Real.exp_log ha
    dsimp only [F, g, Z]
    rw [Real.exp_sub, he, mul_div_assoc]
  · refine Eventually.of_forall fun s => ?_
    have hg : Measurable g := Real.measurable_exp.comp h.continuous.measurable
    have hk : Measurable (fun y => periodize l (heatKernel s) (x - y)) :=
      (KPZ.Contraction.periodicHeat_measurable l s).comp (measurable_const.sub measurable_id)
    simpa only [F, Real.norm_eq_abs, Pi.sub_apply, Pi.mul_apply] using
      ((((hk.mul hg).div_const (A s)).sub (hg.div_const Z)).norm.aestronglyMeasurable
        (μ := volume.restrict (cell l)))
  · refine ⟨(V + 1) * B / (V * Z / 2) + B / Z, ?_⟩
    filter_upwards [herror, hb.eventually_le_const (by norm_num : (0 : ℝ) < 1), hden,
      eventually_gt_atTop (0 : ℝ)] with s hserr hbs hs hsp
    refine ae_of_all _ fun y => ?_
    have hpos := freeHeat_periodized_pos
      (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hsp (x - y)
    have hu : periodize l (heatKernel s) (x - y) ≤ V + 1 := by
      have hh := (le_abs_self _).trans ((hserr (x - y)).trans hbs)
      linarith only [hh]
    dsimp only [F]
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos hpos, abs_of_pos (hhalf.trans_le hs)]
      exact (div_le_div_of_nonneg_left (by positivity) hhalf hs).trans
        (div_le_div_of_nonneg_right (mul_le_mul hu (hB y) (abs_nonneg _) (by positivity)) hhalf.le)
    · rw [abs_div, abs_of_pos hZ]
      exact div_le_div_of_nonneg_right (hB y) hZ.le

namespace HelfferSjostrand.Spread

private noncomputable def tilted (l : ℝ≥0∞) (s : ℝ) (h : Height) (x y : Plane) : ℝ :=
  periodize l (heatKernel s) (x - y) * Real.exp (h y - smoothedHeight s h x)

private noncomputable def equilibrium (l : ℝ≥0∞) (h : Height) (y : Plane) : ℝ :=
  Real.exp (h y) / ∫ z in cell l, Real.exp (h z)

private theorem equilibrium_nonneg {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) (y : Plane) : 0 ≤ equilibrium l h y :=
  div_nonneg (Real.exp_pos _).le (gibbs_normalizer hl hlt hp).2.le

private theorem gibbs_probability {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) : IsProbabilityMeasure (gibbs l h) := by
  obtain ⟨hi, hZ⟩ := gibbs_normalizer hl hlt hp
  constructor
  rw [gibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _
      (equilibrium_nonneg hl hlt hp)), integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- A periodic test of the planar maximiser of (2.3) can be integrated on the cell. -/
private theorem tilted_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hp : IsPeriodic l h) (x : Plane)
    {f : Plane → ℝ} (hf : Measurable f) (hfp : IsPeriodic l f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    IntegrableOn (fun y => tilted l s h x y * f y) (cell l) ∧
      (∫ y, f y ∂maximiser s h x) = ∫ y in cell l, tilted l s h x y * f y := by
  let g (y : Plane) := Real.exp (h y)
  let A := heatAverage s g x
  obtain ⟨B, _, hB⟩ := exp_height_bound hl hlt hp
  have hm := h.continuous.measurable
  have hg : Measurable g := Real.measurable_exp.comp hm
  have hfgp : IsPeriodic l (fun y => f y * g y) := fun a ha y => by
    dsimp only [g]
    rw [hfp a ha y, hp a ha y]
  have hfg (y : Plane) : |f y * g y| ≤ C * B := by
    rw [abs_mul]
    exact mul_le_mul (hC y) (hB y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
  have ha : 0 < A := by
    obtain ⟨K, hK⟩ := Tools.bounded_of_periodic hl hlt hp
    exact average_pos hs hm (fun y => (le_abs_self _).trans (hK y)) x
  have hA : Real.exp (smoothedHeight s h x) = A := Real.exp_log ha
  obtain ⟨hi, he⟩ := flowMild_heat_unfold hl hlt hs x (hf.mul hg) hfgp hfg
  have hd (y : Plane) :
      tilted l s h x y * f y = periodize l (heatKernel s) (x - y) * (f y * g y) / A := by
    rw [tilted, Real.exp_sub, hA]
    unfold g
    ring
  refine ⟨(hi.div_const A).congr (ae_of_all _ fun y => (hd y).symm), ?_⟩
  simp_rw [hd]
  simp only [Pi.mul_apply] at he
  rw [integral_div, he, maximiser_integral_eq hs hm x ha]
  rfl

private theorem equilibrium_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) {f : Plane → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    IntegrableOn (fun y => equilibrium l h y * f y) (cell l) ∧
      (∫ y, f y ∂gibbs l h) = ∫ y in cell l, equilibrium l h y * f y := by
  have hi := (gibbs_normalizer hl hlt hp).1.div_const (∫ z in cell l, Real.exp (h z))
  refine ⟨hi.mul_bdd hf.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hC y)), ?_⟩
  have hm : Measurable (fun y => ENNReal.ofReal (equilibrium l h y)) :=
    ((Real.measurable_exp.comp h.continuous.measurable).div_const _).ennreal_ofReal
  change (∫ y, f y ∂(volume.restrict (cell l)).withDensity
    (fun z => ENNReal.ofReal (equilibrium l h z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (equilibrium_nonneg hl hlt hp _), smul_eq_mul]

private theorem test_difference_bound {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hp : IsPeriodic l h) (x : Plane)
    {f : Plane → ℝ} (hf : Measurable f) (hfp : IsPeriodic l f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    |(∫ y, f y ∂maximiser s h x) - ∫ y, f y ∂gibbs l h| ≤
      C * ∫ y in cell l, |tilted l s h x y - equilibrium l h y| := by
  obtain ⟨hi, he⟩ := tilted_integral hl hlt hs hp x hf hfp hC
  obtain ⟨hj, hg⟩ := equilibrium_integral hl hlt hp hf hC
  have h₁ : IntegrableOn (tilted l s h x) (cell l) := by
    simpa only [mul_one] using (tilted_integral hl hlt hs hp x
      (f := fun _ => 1) measurable_const (fun _ _ _ => rfl) (C := 1)
      (fun _ => by rw [abs_one])).1
  have h₂ : IntegrableOn (equilibrium l h) (cell l) :=
    (gibbs_normalizer hl hlt hp).1.div_const _
  rw [he, hg, ← integral_sub hi hj, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub hj).abs ((h₁.sub h₂).abs.const_mul C) fun y => ?_)
  dsimp only [Pi.sub_apply]
  rw [← sub_mul, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)

private theorem pairing_limit (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) :
    Tendsto (fun s : ℝ => pairing η d v l (maximiser s h 0) (maximiser s h 0)) atTop
      (𝓝 (pairing η d v l (gibbs l h) (gibbs l h))) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let W := torusPotential η d v l
  let C := v * rescale d η.autocorr 0
  have hw : Measurable W := (moments_continuous_periodized_pairPotential η hd hl).measurable
  have hW (z : Plane) : |W z| ≤ C := by
    obtain ⟨hpos, hb⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl z
    exact (abs_of_nonneg hpos).trans_le hb
  let J (m : Measure Plane) (y : Plane) := ∫ z, W (y - z) ∂m
  have hJ (m : Measure Plane) [IsProbabilityMeasure m] : ∀ y, |J m y| ≤ C :=
    fun y => abs_integral_le_const (fun z => hW (y - z))
  have hmJ (m : Measure Plane) [IsProbabilityMeasure m] : Measurable (J m) :=
    (hw.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  let n := gibbs l h
  let : IsProbabilityMeasure n := gibbs_probability hl hlt hp
  let D (s : ℝ) := ∫ y in cell l, |tilted l s h 0 y - equilibrium l h y|
  have hD : Tendsto D atTop (𝓝 0) := maximiserLimit l hl hlt h hp 0
  have hb : ∀ᶠ s in atTop, |pairing η d v l (maximiser s h 0) (maximiser s h 0) -
        pairing η d v l n n| ≤ C * D s + C * D s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    let m := maximiser s h 0
    obtain ⟨B, hB⟩ := Tools.bounded_of_periodic hl hlt hp
    let : IsProbabilityMeasure m := maximiser_probability hs h.continuous.measurable
      (fun z => (le_abs_self _).trans (hB z)) 0
    have hbd (y : Plane) : |J m y - J n y| ≤ C * D s := by
      exact test_difference_bound hl hlt hs hp 0 (hw.comp (measurable_const.sub measurable_id))
        (fun a ha z => by
          change W (y - (z + a)) = W (y - z)
          rw [show y - (z + a) = (y - z) + (-a) by abel]
          exact WeightAux.periodize_add_lattice l _ _ (WeightAux.neg_mem_lattice ha))
        (fun z => hW (y - z))
    have hjp : IsPeriodic l (J n) := by
      intro a ha y
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      change W (y + a - z) = W (y - z)
      rw [show y + a - z = (y - z) + a by abel]
      exact WeightAux.periodize_add_lattice l _ _ ha
    have hji (p : Measure Plane) [IsProbabilityMeasure p] :
        Integrable (J m) p ∧ Integrable (J n) p :=
      ⟨Integrable.of_bound (hmJ m).aestronglyMeasurable C (ae_of_all _
        fun y => (Real.norm_eq_abs _).trans_le (hJ m y)),
      Integrable.of_bound (hmJ n).aestronglyMeasurable C (ae_of_all _
        fun y => (Real.norm_eq_abs _).trans_le (hJ n y))⟩
    change |(∫ y, J m y ∂m) - ∫ y, J n y ∂n| ≤ _
    rw [show (∫ y, J m y ∂m) - ∫ y, J n y ∂n =
        ((∫ y, J m y ∂m) - ∫ y, J n y ∂m) +
          ((∫ y, J n y ∂m) - ∫ y, J n y ∂n) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [← integral_sub (hji m).1 (hji m).2]
      exact abs_integral_le_const hbd
    · exact test_difference_bound hl hlt hs hp 0 (hmJ n) hjp (hJ n)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hb
    (by simpa only [mul_zero, add_zero] using (hD.const_mul C).add (hD.const_mul C))

/-- Uniform mixing makes the expected squared spatial derivative vanish at large times. -/
private theorem expected_gradient_limit {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {μ : Measure Height} [IsProbabilityMeasure μ] (hp : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    (hi : ∀ s : ℝ, 0 < s →
      Integrable (fun h : Height => ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2) μ) :
    Tendsto (fun s : ℝ => ∫ h : Height, ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C, c, hc, hmix⟩ := smoothedHeightMixing l hl hlt
  have hexp : Tendsto (fun s : ℝ => Real.exp (-c * s)) atTop (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => c * s) atTop atTop := tendsto_id.const_mul_atTop hc
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have ht : Tendsto (fun s : ℝ => (C * Real.exp (-c * s)) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (hexp.const_mul C).pow 2
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  calc
    _ ≤ ∫ _ : Height, (C * Real.exp (-c * s)) ^ 2 ∂μ :=
      integral_mono_ae (hi s (zero_lt_one.trans_le hs)) (integrable_const _) (hp.mono fun h hh =>
        pow_le_pow_left₀ (norm_nonneg _) (hmix s hs h hh 0 0).2.1 2)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

end HelfferSjostrand.Spread

/-- Lemma 6.1 and Corollary 5.3 express the spread through the difference between the energies
of the maximiser at finite and infinite smoothing times. -/
public theorem spreadEqEnergyDifference : SpreadEqEnergyDifference.Stmt := by
  intro η d v l hd hd₁ hv hl₁ hlt μ hμ
  let : IsProbabilityMeasure μ := hμ.1
  have hl := zero_lt_one.trans_le hl₁
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl₁
  let E (s : ℝ) (h : Height) := pairing η d v l (maximiser s h 0) (maximiser s h 0)
  let E₀ (h : Height) := pairing η d v l (gibbs l h) (gibbs l h)
  let G (s : ℝ) (h : Height) := ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2
  let K := (∫ h : Height, cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2) ∂μ) - pairPotential η d v 0
  let C := v * rescale d η.autocorr 0
  have hp : ∀ᵐ h : Height ∂μ, IsPeriodic l h := hμ.2.1.mono fun _ hh => hh.1
  have hvelocity (s : ℝ) (hs : 0 < s) :=
    meanVelocity_partIdentity η d v l hd hv.le hdl hlt μ hμ s hs
  have hG (s : ℝ) (hs : 0 < s) : Integrable (G s) μ := (hvelocity s hs).1
  have hE (s : ℝ) (hs : 0 < s) : Integrable (E s) μ := (hvelocity s hs).2.1
  have hlim : ∀ᵐ h ∂μ, Tendsto (fun s => E s h) atTop (𝓝 (E₀ h)) :=
    hp.mono fun _ hh => pairing_limit η hd hv.le hdl hlt hh
  have hbd (s : ℝ) (hs : 0 < s) : ∀ᵐ h ∂μ, ‖E s h‖ ≤ C := by
    filter_upwards [hp] with h hh
    obtain ⟨B, hB⟩ := Tools.bounded_of_periodic hl hlt hh
    let : IsProbabilityMeasure (maximiser s h 0) :=
      maximiser_probability hs h.continuous.measurable
        (fun z => (le_abs_self _).trans (hB z)) 0
    obtain ⟨hpos, hb⟩ := FirstOrder.pairing_bound η hd hv.le hdl
      (maximiser s h 0) (maximiser s h 0)
    exact (Real.norm_of_nonneg hpos).trans_le hb
  have hseq : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hmeas : AEStronglyMeasurable E₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ => (hE ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable)
      (hlim.mono fun _ hh => hh.comp hseq)
  have hE₀ : Integrable E₀ μ := by
    refine Integrable.of_bound hmeas C ?_
    filter_upwards [hp] with h hh
    let : IsProbabilityMeasure (gibbs l h) := gibbs_probability hl hlt hh
    obtain ⟨hpos, hb⟩ := FirstOrder.pairing_bound η hd hv.le hdl (gibbs l h) (gibbs l h)
    exact (Real.norm_of_nonneg hpos).trans_le hb
  have hElim : Tendsto (fun s => ∫ h, E s h ∂μ) atTop (𝓝 (∫ h, E₀ h ∂μ)) :=
    tendsto_integral_filter_of_norm_le_const
      ((eventually_gt_atTop 0).mono fun s hs => (hE s hs).aestronglyMeasurable)
      ⟨C, (eventually_gt_atTop 0).mono fun s hs => hbd s hs⟩ hlim
  have hGlim : Tendsto (fun s => ∫ h, G s h ∂μ) atTop (𝓝 0) :=
    expected_gradient_limit hl hlt hp hG
  have hK : K = -(∫ h, E₀ h ∂μ) := by
    have ht := (hGlim.sub hElim).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs =>
      (hvelocity s hs).2.2.2.1)
    rw [zero_sub] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have he (s : ℝ) (hs : 0 < s) : (∫ h, G s h ∂μ) = (∫ h, E s h ∂μ) - ∫ h, E₀ h ∂μ := by
    have hh := (hvelocity s hs).2.2.2.1
    change (∫ h, G s h ∂μ) - (∫ h, E s h ∂μ) = K at hh
    rw [hK] at hh
    linarith only [hh]
  have hgrad (s : ℝ) (h : Height) : ‖gradient (smoothedHeight s h) 0‖ ^ 2 = G s h := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  have hagree (s : ℝ) (hs : 0 < s) :
      (∫ h : Height, ‖gradient (smoothedHeight s h) 0‖ ^ 2 ∂μ) =
        ∫ h, (E s h - E₀ h) ∂μ := by
    simp_rw [hgrad]
    rw [integral_sub (hE s hs) hE₀, he s hs]
  obtain ⟨_, _, _, _, hInt, _, hSpread, _⟩ :=
    spreadEqSmoothedHeightDifference η d v l hd hd₁ hv hl₁ hlt μ hμ
  refine ⟨hE₀, fun s hs => ⟨hE s hs, hG s hs, he s hs⟩, ?_, ?_⟩
  · refine hInt.congr fun s hs => ?_
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
    exact hagree s (zero_lt_one.trans hs.1)
  · rw [hSpread, div_eq_mul_inv, mul_comm]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
    exact hagree s (zero_lt_one.trans_le hs.1)

end KPZ
