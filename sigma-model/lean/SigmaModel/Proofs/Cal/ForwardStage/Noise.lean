module

public import SigmaModel.Proofs.Cal.ForwardStage.Seeds
public import SigmaModel.Proofs.Compact.Truncation.NoiseLaw
public import SigmaModel.Proofs.Hist.ObservationKernel.Input
public import SigmaModel.Proofs.Lift.ResampleCoupled.ProductDensity
public import Mathlib.Probability.Kernel.Composition.WithDensity
import SigmaModel.Proofs.Gap.GradCosts
import SigmaModel.Proofs.Compact.Laws.LawGuards

/-!
# Sitewise observation noise, P2:L4633–4644
The normalized block noise is drawn from a kernel whose parameter is the direction of the
block mean. The incoming density is the compact input law times these conditional densities.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.CalForwardStage

noncomputable section

private def radialWeight {n : ℕ} (t : Tests) (b : ℝ) (u v : Sph n) : ℝ :=
  Real.exp (-b * (‖(v : Amb n) - (u : Amb n)‖ ^ 2 / 2 +
    t.ζ * t.B (t.h * t.δ) ‖(v : Amb n) - (u : Amb n)‖)) *
      t.noiseCut.f ‖(v : Amb n) - (u : Amb n)‖

private theorem radial_nonneg {n : ℕ} (t : Tests) (b : ℝ) (u v : Sph n) :
    0 ≤ radialWeight t b u v :=
  mul_nonneg (Real.exp_pos _).le (t.noiseCut.bounds _).1

private theorem radial_measurable {n : ℕ} (t : Tests) (b : ℝ) :
    Measurable (Function.uncurry (radialWeight (n := n) t b)) := by
  have hB := (Compact.penalty_smooth t (t.h * t.δ)).continuous
  have hc := t.noiseCut.smooth.continuous
  apply Continuous.measurable
  unfold Function.uncurry radialWeight
  fun_prop

private theorem radial_sampler {n : ℕ} (hn : 0 < n) (t : Tests) (b Z : ℝ) (hZ : 0 < Z)
    (h : ∀ u : Sph n, Integrable (radialWeight t b u) (sphUnif n) ∧
      ∫ v, radialWeight t b u v ∂sphUnif n = Z) :
    ∃ F : Sph n × unitInterval → Sph n, Measurable F ∧
      ∀ u, (volume : Measure unitInterval).map (fun z => F (u,z)) =
        (sphUnif n).withDensity (fun v => ENNReal.ofReal (radialWeight t b u v / Z)) := by
  have := isProbabilityMeasure_sphUnif hn
  let K := (Kernel.const (Sph n) (sphUnif n)).withDensity
    (fun u v => ENNReal.ofReal (radialWeight t b u v / Z))
  have hm : Measurable (Function.uncurry (fun (u v : Sph n) =>
      ENNReal.ofReal (radialWeight t b u v / Z))) :=
    ((radial_measurable t b).div_const Z).ennreal_ofReal
  have hK (u : Sph n) : K u = _ := Kernel.withDensity_apply _ hm u
  have : IsMarkovKernel K := ⟨fun u => by
    rw [hK, Kernel.const_apply, ← (h u).2]
    exact probability_withDensity_integral (h u).1
      (.of_forall (radial_nonneg t b u)) (by rw [(h u).2]; exact hZ)⟩
  have : Nonempty (Sph n) := ⟨⟨EuclideanSpace.single ⟨0,hn⟩ 1, by simp⟩⟩
  obtain ⟨F, hF, hmap⟩ := K.exists_measurable_map_eq_unitInterval
  exact ⟨fun z => F z.1 z.2, hF, fun u => (hmap u).trans (hK u)⟩

private def meanSpin {n : ℕ} (e : Sph n) (w : Amb n) : Sph n :=
  if h : w ≠ 0 then unitSpin w h else e

private theorem measurable_meanSpin {n : ℕ} (e : Sph n) :
    Measurable (meanSpin e) := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_singleton (0 : Amb n)).compl
  · have h : Measurable (fun w : ({0}ᶜ : Set (Amb n)) => unitSpin w.val w.2) :=
      (measurable_subtype_coe.norm.inv.smul measurable_subtype_coe).subtype_mk
    convert h using 1
    funext w
    exact dite_eq_left w.2
  · have he : (({0}ᶜ : Set (Amb n))ᶜ).domRestrict (meanSpin e) = fun _ => e := by
      funext w
      exact dite_eq_right (by simpa using w.2)
    rw [he]
    exact measurable_const

private theorem mean_eq_of_block_eq {g : Grid} {n : ℕ} {φ : ℝ → ℝ}
    {q q' : Config g.X n} (y : g.Y) (h : ∀ x, g.index x = y → q x = q' x) :
    g.mean φ q y = g.mean φ q' y := by
  unfold Grid.mean
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g.index x = y
  · rw [h x hx]
  · simp [Grid.Q, Grid.raw, hx]

private def noiseKernel {g : Grid} {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ) (t : Tests)
    (b c : ℝ) : Kernel (Config g.X n) (Config g.Y n) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
  exact (Kernel.const _ (productUnif g.Y n)).withDensity
    (fun q V => ENNReal.ofReal (g.noiseWeight φ t b q V / c))

private theorem noiseKernel_finite {g : Grid} {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ)
    (t : Tests) (b c : ℝ) : IsSFiniteKernel (noiseKernel (g := g) hn φ t b c) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
  unfold noiseKernel
  exact Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top

private theorem observation_density {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
    (d : StepData g.X g.Y g.Y g.TestLabel n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hn : 3 ≤ n) (hf : 3 ≤ g.fine)
    (φ : ℝ → ℝ) (t : Tests) (hguard : CutoffGuards (R := g.fine) (n := n) t)
    (U : Config g.X n → ℝ) {S θ a} (hstep : ObservationStep g d φ t U S θ a)
    (c : ℝ) (hc : 0 < c)
    (hnoise : ∀ q ∈ chart t.τ, Integrable (g.noiseWeight φ t d.b q) (productUnif g.Y n) ∧
      ∫ V, g.noiseWeight φ t d.b q V ∂productUnif g.Y n = c) :
    ∃ hn0 : 0 < n, IsProbabilityMeasure (compactLaw t d.b U) ∧
      d.input = compactLaw t d.b U ⊗ₘ noiseKernel hn0 φ t d.b c := by
  obtain ⟨_, _, _, hchart, _, _, henergy, hmean, hcutx, hcuty, _, _, _⟩ := hstep
  have hUs := HistoryObservationKernel.smooth_incoming hn hf φ t hguard.1 d U hchart henergy
    hd.energy.2 hmean
  have hUc := HistoryObservationKernel.continuousOn_of_normalizedExtension hUs.continuousOn
  obtain ⟨hw, _, hZ, hprob, _, _, _⟩ := CompactLawGuards.proof n g.fine hn hf t hguard.1
    hguard.2.1 hguard.2.2 d.b U (zero_lt_one.trans_le hd.positive.2.1) hUc
  have hInt := hd.normalizer.1
  have hN := HistoryObservationKernel.integral_inWeight d φ t U hchart henergy hcutx hcuty c
    hnoise (by omega) hInt
  have hpos : 0 < ∫ r, d.inWeight r ∂d.area := hd.normalizer.2
  have hwin (z : State g.X g.Y n) := HistoryObservationKernel.inWeight_eq d φ t U hchart
    henergy hcutx hcuty z
  have hncut (q : Config g.X n) (v : Config g.Y n) : 0 ≤ g.noiseWeight φ t d.b q v :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (t.noiseCut.bounds _).1)
  have hfcut (q : Config g.X n) : 0 ≤ compactWeight t d.b U q := by
    classical
    unfold compactWeight
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (t.cut.bounds _).1)
    · exact le_rfl
  have hw0 (z : State g.X g.Y n) : 0 ≤ d.inWeight z :=
    hwin z ▸ mul_nonneg (hfcut z.1) (hncut z.1 z.2)
  have hmass : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ =
      ENNReal.ofReal (∫ r, d.inWeight r ∂d.area) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hw0)]
  let f := fun (q : Config g.X n) (V : Config g.Y n) =>
    ENNReal.ofReal (g.noiseWeight φ t d.b q V / c)
  have hm : Measurable (Function.uncurry f) :=
    ((HistoryObservationKernel.measurable_noiseWeight g φ t d.b).div_const c).ennreal_ofReal
  have hn0 : 0 < n := by omega
  have := isProbabilityMeasure_sphUnif hn0
  have : IsProbabilityMeasure (productUnif g.X n) := by unfold productUnif; infer_instance
  have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
  have : IsSFiniteKernel ((Kernel.const (Config g.X n) (productUnif g.Y n)).withDensity f) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  refine ⟨hn0, hprob, ?_⟩
  rw [compactLaw, noiseKernel,
    Measure.withDensity_compProd_withDensity (hw.div_const _).ennreal_ofReal hm,
    Measure.compProd_const, StepData.input, normalize, hmass,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne')]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hpos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), hwin, hN]
  change ENNReal.ofReal _ = ENNReal.ofReal (compactWeight t d.b U z.1 / compactZ t d.b U) *
    ENNReal.ofReal (g.noiseWeight φ t d.b z.1 z.2 / c)
  rw [← ENNReal.ofReal_mul (div_nonneg (hfcut _) hZ.le)]
  congr 1
  field_simp

private theorem noise_weight_product {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (q : Config g.X n) (e : Sph n) (hq : ∀ y, g.mean φ q y ≠ 0) (V : Config g.Y n) :
    (∏ y, radialWeight t b (meanSpin e (g.mean φ q y)) (V y)) = g.noiseWeight φ t b q V := by
  have he (y : g.Y) : meanSpin e (g.mean φ q y) = unitSpin _ (hq y) := dite_eq_left (hq y)
  simp only [he, radialWeight, Grid.noiseWeight, Grid.Wzero, Grid.Nzero, Grid.noiseChord,
    unitSpin, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem observation_draw {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
    (d : StepData g.X g.Y g.Y g.TestLabel n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hn : 3 ≤ n) (hf : 3 ≤ g.fine)
    (φ : ℝ → ℝ) (t : Tests) (hguard : CutoffGuards (R := g.fine) (n := n) t)
    (U : Config g.X n → ℝ) {S θ a} (hstep : ObservationStep g d φ t U S θ a) :
    ∃ F : Config g.X n × SiteUniforms g.coarse → State g.X g.Y n, Measurable F ∧
      (∀ z, (F z).1 = z.1) ∧
      ((compactLaw t d.b U).prod (siteUniformLaw g.coarse)).map F = d.input ∧
      ∀ A z z', (∀ x, g.index x ∈ A → z.1 x = z'.1 x) →
        (∀ y ∈ A, z.2 y = z'.2 y) → d.Agree A (F z) (F z') := by
  obtain ⟨_, _, _, _, h⟩ := CompactNoiseLaw.proof n hn t hguard.1
  obtain ⟨Z, _, _, hZ, hu, hg⟩ := h d.b hd.positive.2.1
  have hn0 : 0 < n := by omega
  have hm0 (q : Config g.X n) (hq : q ∈ chart t.τ) (y : g.Y) : g.mean φ q y ≠ 0 := by
    have h := hstep.2.2.2.2.2.2.2.1 q hq y
    exact norm_ne_zero_iff.mp (by linarith)
  let c := Z ^ Fintype.card g.Y
  have hc : 0 < c := pow_pos hZ _
  have hnoise q hq := (hg g φ q (hm0 q hq)).2.1
  have hi : ∀ q ∈ chart t.τ, Integrable (g.noiseWeight φ t d.b q) (productUnif g.Y n) ∧
      ∫ V, g.noiseWeight φ t d.b q V ∂productUnif g.Y n = c := by
    intro q hq
    exact ⟨Integrable.of_integral_ne_zero ((hnoise q hq).trans_ne hc.ne'), hnoise q hq⟩
  obtain ⟨sample, hs, hsample⟩ := radial_sampler hn0 t d.b Z hZ hu
  let e : Sph n := ⟨EuclideanSpace.single ⟨0,hn0⟩ 1, by simp⟩
  let N : Config g.X n × SiteUniforms g.coarse → Config g.Y n :=
    fun z y => sample (meanSpin e (g.mean φ z.1 y),z.2 y)
  have hN : Measurable N := by
    apply Measurable.of_eval
    intro y
    have hmean : Continuous (fun z : Config g.X n × SiteUniforms g.coarse => g.mean φ z.1 y) :=
      continuous_finsetSum _ fun x _ => (continuous_const (y := g.Q φ y x)).smul
        (continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst))
    exact hs.comp (((measurable_meanSpin e).comp hmean.measurable).prodMk
      ((measurable_pi_apply y).comp measurable_snd))
  obtain ⟨hn0', hprob, hD⟩ := observation_density d hd hn hf φ t hguard U hstep c hc hi
  refine ⟨fun z => (z.1,N z), measurable_fst.prodMk hN, fun _ => rfl, ?_, ?_⟩
  · let K := noiseKernel (g := g) hn0' φ t d.b c
    have := isProbabilityMeasure_sphUnif hn0
    have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
    have : IsSFiniteKernel K := noiseKernel_finite hn0' φ t d.b c
    rw [hD]
    apply map_product_draw _ _ K hN
    filter_upwards [Gap.compactLaw_chart (t := t) (b := d.b) U] with q hq
    have hmeas : Measurable (Function.uncurry (fun (q : Config g.X n) (V : Config g.Y n) =>
        ENNReal.ofReal (g.noiseWeight φ t d.b q V / c))) :=
      ((HistoryObservationKernel.measurable_noiseWeight g φ t d.b).div_const c).ennreal_ofReal
    dsimp only [K]
    rw [noiseKernel, Kernel.withDensity_apply _ hmeas, Kernel.const_apply, productUnif]
    have hm (y : g.Y) : Measurable fun u => sample (meanSpin e (g.mean φ q y),u) :=
      hs.comp measurable_prodMk_left
    have hp (y : g.Y) : IsProbabilityMeasure ((volume : Measure unitInterval).map
        (fun u => sample (meanSpin e (g.mean φ q y),u))) :=
      (Measure.isProbabilityMeasure_map_iff (hm y).aemeasurable).2 inferInstance
    have (y : g.Y) : SigmaFinite ((volume : Measure unitInterval).map
        (fun u => sample (meanSpin e (g.mean φ q y),u))) := by
      have := hp y
      infer_instance
    change (Measure.pi fun _ : g.Y => (volume : Measure unitInterval)).map
      (fun u y => sample (meanSpin e (g.mean φ q y),u y)) = _
    rw [Measure.pi_map_pi (fun y => (hm y).aemeasurable)]
    simp_rw [hsample]
    rw [ResampleCoupled.pi_withDensity_ofReal]
    · congr 1
      funext V
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        noise_weight_product φ t d.b q e (hm0 q hq)]
    · exact fun y => (hu (meanSpin e (g.mean φ q y))).1.div_const Z
    · exact fun y V => div_nonneg (radial_nonneg t d.b _ V) hZ.le
  · intro A z z' hq hu x hx
    have hblock := hstep.1
    have hobs := hstep.2.1
    cases x with
    | inl x => exact hq x (by simpa only [StepData.blockOf, Sum.elim_inl, hblock] using hx)
    | inr y =>
      have hy : y ∈ A := by simpa only [StepData.blockOf, Sum.elim_inr, hobs, id_eq] using hx
      have he := mean_eq_of_block_eq (φ := φ) (q := z.1) (q' := z'.1) y
        (fun x hx => hq x (hx ▸ hy))
      change sample (meanSpin e (g.mean φ z.1 y),z.2 y) =
        sample (meanSpin e (g.mean φ z'.1 y),z'.2 y)
      rw [he, hu y hy]

end
end SigmaModel.CalForwardStage


