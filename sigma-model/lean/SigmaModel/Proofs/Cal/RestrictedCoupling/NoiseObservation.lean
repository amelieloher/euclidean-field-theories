module

public import SigmaModel.Proofs.Cal.RestrictedCoupling.Noise
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Disintegration

/-!
# The noise of a change of level
For `CalRestrictedCoupling`, P2:L4782. The incoming law of an observation step is the law of the
fine field times the product over the coarse sites of the laws of the observations.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

variable {n P : ℕ} {C c₀ cPath : ℝ} {t : Tests} {g : Grid}

/-- The product of the observation densities. -/
@[expose] noncomputable def noiseDensity (g : Grid) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (r : Config g.X n × Config g.Y n) : ℝ≥0∞ :=
  ∏ y, ENNReal.ofReal (siteWeight g φ t b y r.1 (r.2 y))

theorem noiseDensity_eq (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (q : Config g.X n) (W : Config g.Y n) :
    noiseDensity g φ t b (q, W) = ENNReal.ofReal (g.noiseWeight φ t b q W) := by
  unfold noiseDensity
  rw [noiseWeight_eq_prod, ENNReal.ofReal_prod_of_nonneg
    fun y _ => siteWeight_nonneg g φ t b y q _]

theorem measurable_noiseDensity (φ : ℝ → ℝ) (t : Tests) (b : ℝ) :
    Measurable (noiseDensity (n := n) g φ t b) := by
  have h : ∀ y : g.Y, Measurable (fun r : Config g.X n × Config g.Y n =>
      ENNReal.ofReal (siteWeight g φ t b y r.1 (r.2 y))) := by
    intro y
    have he : Measurable (fun r : Config g.X n × Config g.Y n => (r.1, r.2 y)) :=
      measurable_fst.prodMk ((measurable_pi_apply y).comp measurable_snd)
    exact ((measurable_siteWeight g φ t b y).comp he).ennreal_ofReal
  unfold noiseDensity
  exact Finset.measurable_prod Finset.univ fun y _ => h y

theorem isFiniteMeasure_siteMeasure (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ}
    (hb : 0 ≤ b) (y : g.Y) (q : Config g.X n) :
    IsFiniteMeasure (siteMeasure g φ t b y q) := by
  have := isProbabilityMeasure_sphUnif hn
  unfold siteMeasure
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
  refine (lintegral_mono fun v => ?_).trans (lintegral_one.trans measure_univ).le
  exact ENNReal.ofReal_le_one.mpr (siteWeight_le_one g φ ht hb y q v)

theorem pi_siteMeasure (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ} (hb : 0 ≤ b)
    (q : Config g.X n) :
    Measure.pi (fun y => siteMeasure g φ t b y q) =
      (productUnif g.Y n).withDensity (fun W => noiseDensity g φ t b (q, W)) := by
  have := isProbabilityMeasure_sphUnif hn
  have hfin : ∀ y, IsFiniteMeasure ((sphUnif n).withDensity
      fun v => ENNReal.ofReal (siteWeight g φ t b y q v)) :=
    fun y => isFiniteMeasure_siteMeasure hn φ ht hb y q
  exact EntropyExterior.pi_withDensity (fun _ : g.Y => sphUnif n)
    (fun y v => ENNReal.ofReal (siteWeight g φ t b y q v)) fun y =>
      ((measurable_siteWeight g φ t b y).comp measurable_prodMk_left).ennreal_ofReal

theorem lintegral_noiseDensity (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ} (hb : 0 ≤ b)
    (q : Config g.X n) :
    ∫⁻ W, noiseDensity g φ t b (q, W) ∂productUnif g.Y n =
      ∏ y, siteMeasure g φ t b y q Set.univ := by
  have := fun y => isFiniteMeasure_siteMeasure hn φ ht hb y q
  rw [← Measure.pi_univ, pi_siteMeasure hn φ ht hb q, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem lintegral_noiseDensity_ne_top (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ}
    (hb : 0 ≤ b) (q : Config g.X n) :
    ∫⁻ W, noiseDensity g φ t b (q, W) ∂productUnif g.Y n ≠ ⊤ := by
  have := fun y => isFiniteMeasure_siteMeasure hn φ ht hb y q
  rw [lintegral_noiseDensity hn φ ht hb q]
  exact ENNReal.prod_ne_top fun y _ => measure_ne_top _ _

theorem pi_siteKernel (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ} (hb : 0 ≤ b)
    (q : Config g.X n)
    (h0 : ∫⁻ W, noiseDensity g φ t b (q, W) ∂productUnif g.Y n ≠ 0) :
    Measure.pi (fun y => siteKernel g hn φ t b y q) =
      (∫⁻ W, noiseDensity g φ t b (q, W) ∂productUnif g.Y n)⁻¹ •
        (productUnif g.Y n).withDensity (fun W => noiseDensity g φ t b (q, W)) := by
  have := fun y => isFiniteMeasure_siteMeasure hn φ ht hb y q
  rw [lintegral_noiseDensity hn φ ht hb q] at h0 ⊢
  have h0' : ∀ y, siteMeasure (n := n) g φ t b y q Set.univ ≠ 0 :=
    fun y hy => h0 (Finset.prod_eq_zero (Finset.mem_univ y) hy)
  have e : (fun y => siteKernel (n := n) g hn φ t b y q) =
      fun y => SigmaModel.normalize (siteMeasure g φ t b y q) :=
    funext fun y => siteKernel_of_ne g hn φ t b y q (h0' y)
  rw [e, EntropyExterior.normalize_pi _ h0', ← pi_siteMeasure hn φ ht hb q]
  unfold SigmaModel.normalize
  rw [Measure.pi_univ]

theorem lintegral_noiseDensity_ne_zero (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ}
    (hb : 0 ≤ b) (q : Config g.X n) (hm : ∀ y, g.mean φ q y ≠ 0) :
    ∫⁻ W, noiseDensity g φ t b (q, W) ∂productUnif g.Y n ≠ 0 := by
  rw [lintegral_noiseDensity hn φ ht hb q]
  exact Finset.prod_ne_zero_iff.mpr fun y _ => siteMeasure_ne_zero g hn φ ht b y q (hm y)

variable [LinearOrder g.TestLabel] {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ}
  {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {θ : ℝ} {a : Allocation g}

omit [LinearOrder g.TestLabel] in
/-- On the chart the incoming density is a function of the fine field times the noise density. -/
theorem inWeight_factor (hd : ObservationStep g d φ t U S θ a) {q : Config g.X n}
    (hq : q ∈ chart t.τ) (W : Config g.Y n) :
    ENNReal.ofReal (d.inWeight (q, W)) =
      ENNReal.ofReal (Real.exp (-d.b * (U q + t.V q)) * ∏ x, t.χ q x) *
        noiseDensity g φ t d.b (q, W) := by
  classical
  obtain ⟨-, -, -, hchart, -, -, henergy, -, hfine, hnoise, -⟩ := hd
  have hc : (q, W) ∈ d.chart := by
    rw [hchart]; exact hq
  have h0 : 0 ≤ Real.exp (-d.b * (U q + t.V q)) * ∏ x, t.χ q x :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
  rw [noiseDensity_eq, ← ENNReal.ofReal_mul h0]
  congr 1
  unfold StepData.inWeight
  rw [ite_eq_left hc, henergy _ hc, Fintype.prod_sum_type]
  have h1 : ∏ x, d.cutoff (Sum.inl x) (q, W) = ∏ x, t.χ q x :=
    Finset.prod_congr rfl fun x _ => hfine x _ hc
  have h2 : ∏ y, d.cutoff (Sum.inr y) (q, W) = ∏ y, t.noiseCut.f (g.noiseChord φ q W y) :=
    Finset.prod_congr rfl fun y _ => hnoise y _ hc
  rw [h1, h2]
  have h3 : -d.b * g.Aincoming φ t U (q, W) =
      -d.b * (U q + t.V q) + -d.b * (g.Wzero φ q W + g.Nzero φ t q W) := by
    unfold Grid.Aincoming
    ring
  rw [h3, Real.exp_add]
  change _ = _ * (Real.exp (-d.b * (g.Wzero φ q W + g.Nzero φ t q W)) *
    ∏ y, t.noiseCut.f (g.noiseChord φ q W y))
  ring

omit [LinearOrder g.TestLabel] in
theorem noiseLaw_obs (hd : ObservationStep g d φ t U S θ a) (hn : 0 < n) (ht : t.Valid)
    (hb : 0 ≤ d.b) {q : Config g.X n} (hq : q ∈ chart t.τ) :
    Cal.noiseLaw d q = Measure.pi (fun y => siteKernel g hn φ t d.b y q) := by
  classical
  obtain ⟨-, -, -, hchart, -, -, henergy, hmean, -, hnoise, -⟩ := hd
  have h0 := lintegral_noiseDensity_ne_zero hn φ ht hb q fun y =>
    norm_pos_iff.mp (lt_trans (by norm_num) (hmean q hq y))
  rw [pi_siteKernel hn φ ht hb q h0]
  let c := Real.exp (-d.b * (U q + t.V q))
  have hρm : Measurable (fun W => noiseDensity (n := n) g φ t d.b (q, W)) :=
    (measurable_noiseDensity φ t d.b).comp measurable_prodMk_left
  have hdens : (fun W => ENNReal.ofReal (if (q, W) ∈ d.chart then
        Real.exp (-d.b * d.energy (q, W)) * ∏ y, d.cutoff (Sum.inr y) (q, W) else 0)) =
      ENNReal.ofReal c • fun W => noiseDensity g φ t d.b (q, W) := by
    funext W
    have hc : (q, W) ∈ d.chart := by
      rw [hchart]; exact hq
    rw [ite_eq_left hc, henergy _ hc, Pi.smul_apply, smul_eq_mul, noiseDensity_eq,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have h2 : ∏ y, d.cutoff (Sum.inr y) (q, W) = ∏ y, t.noiseCut.f (g.noiseChord φ q W y) :=
      Finset.prod_congr rfl fun y _ => hnoise y _ hc
    have h3 : -d.b * g.Aincoming φ t U (q, W) =
        -d.b * (U q + t.V q) + -d.b * (g.Wzero φ q W + g.Nzero φ t q W) := by
      unfold Grid.Aincoming
      ring
    rw [h2, h3, Real.exp_add]
    change _ = _ * (Real.exp (-d.b * (g.Wzero φ q W + g.Nzero φ t q W)) *
      ∏ y, t.noiseCut.f (g.noiseChord φ q W y))
    ring
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  unfold Cal.noiseLaw
  rw [hdens, withDensity_smul _ hρm]
  unfold SigmaModel.normalize
  rw [Measure.smul_apply, smul_eq_mul, smul_smul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top),
    mul_right_comm, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

omit [LinearOrder g.TestLabel] in
/-- The observations of an incoming field of the support lie in the input support. -/
theorem mem_inputSupport_obs (hd : ObservationStep g d φ t U S θ a) (hn : 0 < n)
    (ht : t.Valid) (hb : 0 ≤ d.b) (hg : CutoffGuards (R := g.fine) (n := n) t) {b : ℝ}
    {V : Config g.X n → ℝ} {q : Config g.X n} (hq : q ∈ fieldSupport t b V) :
    ∀ᵐ W ∂Measure.pi (fun y => siteKernel g hn φ t d.b y q), (q, W) ∈ d.inputSupport := by
  obtain ⟨-, -, -, hchart, -, -, -, hmean, hfine, hnoise, -⟩ := hd
  have hq' := fieldSupport_subset_chart hg hq
  have hq0 : ∀ y, g.mean φ q y ≠ 0 := fun y =>
    norm_pos_iff.mp (lt_trans (by norm_num) (hmean q hq' y))
  have hρm : Measurable (fun W => noiseDensity (n := n) g φ t d.b (q, W)) :=
    (measurable_noiseDensity φ t d.b).comp measurable_prodMk_left
  have hae : ∀ᵐ W ∂Measure.pi (fun y => siteKernel g hn φ t d.b y q),
      noiseDensity g φ t d.b (q, W) ≠ 0 := by
    rw [pi_siteKernel hn φ ht hb q (lintegral_noiseDensity_ne_zero hn φ ht hb q hq0)]
    refine Measure.ae_smul_measure ?_ _
    exact (ae_withDensity_iff hρm).mpr (ae_of_all _ fun W hW => hW)
  refine hae.mono fun W hW => ?_
  have hcut : ∀ y, 0 < t.noiseCut.f (g.noiseChord φ q W y) := by
    intro y
    have h2 := pos_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mp hW y (Finset.mem_univ _))
    rw [ENNReal.ofReal_pos] at h2
    exact pos_of_mul_pos_right h2 (Real.exp_pos _).le
  let O : Set (Config g.X n) := {q' | ∀ y, 0 < t.noiseCut.f (g.noiseChord φ q' W y)}
  have hmaps : Set.MapsTo (fun q' : Config g.X n => (q', W))
      (O ∩ {q' | 0 < compactWeight t b V q'}) {r | 0 < d.inWeight r} := by
    rintro q' ⟨hO, hw⟩
    obtain ⟨hc, hχ⟩ := chi_pos_of_weight hw
    have hmem : (q', W) ∈ d.chart := by
      rw [hchart]; exact hc
    change 0 < d.inWeight (q', W)
    unfold StepData.inWeight
    rw [ite_eq_left hmem]
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun z _ => ?_)
    cases z with
    | inl x => rw [hfine x _ hmem]; exact hχ x
    | inr y => rw [hnoise y _ hmem]; exact hO y
  have hnhds : ∀ᶠ q' in nhds q, q' ∈ O := by
    refine Filter.eventually_all.mpr fun y => ?_
    have hm : ContinuousAt (fun q' : Config g.X n => g.mean φ q' y) q :=
      (continuous_mean g φ y).continuousAt
    have hch : ContinuousAt (fun q' : Config g.X n => g.noiseChord φ q' W y) q := by
      unfold Grid.noiseChord hat
      exact (continuousAt_const.sub ((hm.norm.inv₀ (norm_ne_zero_iff.mpr (hq0 y))).smul
        hm)).norm
    have hcutc : ContinuousAt
        (fun q' : Config g.X n => t.noiseCut.f (g.noiseChord φ q' W y)) q :=
      t.noiseCut.smooth.continuous.continuousAt.comp hch
    exact hcutc.eventually (lt_mem_nhds (hcut y))
  have hcl : q ∈ closure (O ∩ {q' | 0 < compactWeight t b V q'}) := by
    refine mem_closure_iff_nhds.mpr fun s hs => ?_
    obtain ⟨z, ⟨hzs, hzO⟩, hz⟩ := mem_closure_iff_nhds.mp hq _ (Filter.inter_mem hs hnhds)
    exact ⟨z, hzs, hzO, hz⟩
  exact map_mem_closure (f := fun q' : Config g.X n => (q', W))
    (continuous_id.prodMk continuous_const) hcl hmaps

theorem noise_obs (h : RuleProperties d C P c₀ cPath)
    (hd : ObservationStep g d φ t U S θ a)
    (hg : CutoffGuards (R := g.fine) (n := n) t) (hn : 0 < n) (b : ℝ)
    (V : Config g.X n → ℝ) :
    Noise d (fun y => siteKernel g hn φ t d.b y) (fieldSupport t b V) := by
  have := isProbabilityMeasure_sphUnif hn
  have ht : t.Valid := hg.1
  have hb : 0 ≤ d.b := zero_le_one.trans h.positive.2.1
  have hmarkov : ∀ y, IsMarkovKernel (siteKernel (n := n) g hn φ t d.b y) :=
    fun y => isMarkov_siteKernel g hn φ ht hb y
  refine ⟨hmarkov, ?_, ?_, ?_, ?_⟩
  · intro y q q' hq
    refine siteKernel_congr g hn φ t d.b y fun x hx => hq x ?_
    rw [hd.1, hd.2.1]
    exact hx
  · intro q hq
    exact noiseLaw_obs hd hn ht hb (fieldSupport_subset_chart hg hq)
  · exact fun q hq => mem_inputSupport_obs hd hn ht hb hg hq
  · intro f hf
    have := hmarkov
    have : IsProbabilityMeasure (productUnif g.X n) := by unfold productUnif; infer_instance
    have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
    have hwm : Measurable (fun r : State g.X g.Y n => ENNReal.ofReal (d.inWeight r)) :=
      (HistoryRestrictedRun.measurable_inWeight h).ennreal_ofReal
    have hfac : ∀ (q : Config g.X n) (W : Config g.Y n), ENNReal.ofReal (d.inWeight (q, W)) =
        (open scoped Classical in if q ∈ chart t.τ then
          ENNReal.ofReal (Real.exp (-d.b * (U q + t.V q)) * ∏ x, t.χ q x) else 0) *
          noiseDensity g φ t d.b (q, W) := by
      intro q W
      by_cases hq : q ∈ chart t.τ
      · rw [ite_eq_left hq, inWeight_factor hd hq W]
      · have hc : (q, W) ∉ d.chart := by
          rw [hd.2.2.2.1]; exact hq
        rw [ite_eq_right hq, zero_mul]
        unfold StepData.inWeight
        rw [ite_eq_right hc, ENNReal.ofReal_zero]
    have key := lintegral_disintegrate (productUnif g.X n) (productUnif g.Y n)
      (fun r => ENNReal.ofReal (d.inWeight r)) (noiseDensity g φ t d.b) hwm
      (measurable_noiseDensity φ t d.b) _ hfac
      (lintegral_noiseDensity_ne_top hn φ ht hb)
      (ResampleCoupled.piKernel fun y => siteKernel (n := n) g hn φ t d.b y)
      (fun q h0 => pi_siteKernel hn φ ht hb q h0) f hf
    change ∫⁻ r, f r ∂SigmaModel.normalize (((productUnif g.X n).prod
        (productUnif g.Y n)).withDensity fun r => ENNReal.ofReal (d.inWeight r)) =
      ∫⁻ q, ∫⁻ W, f (q, W) ∂ResampleCoupled.piKernel
        (fun y => siteKernel (n := n) g hn φ t d.b y) q ∂(SigmaModel.normalize
          (((productUnif g.X n).prod (productUnif g.Y n)).withDensity
            fun r => ENNReal.ofReal (d.inWeight r))).map Prod.fst
    unfold SigmaModel.normalize
    rw [Measure.map_smul, lintegral_smul_measure, lintegral_smul_measure, key]
    exact measurable_fst.aemeasurable

end SigmaModel.CalRestrictedCoupling
