module

public import SigmaModel.Proofs.Cal.RestrictedCoupling.Coupling
public import SigmaModel.Proofs.Entropy.Exterior.ProductDensity
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Hist.TerminalData.Tests
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics

/-!
# The observation noise of the steps of the reference experiment
For `CalRestrictedCoupling`, P2:L4573–4582, L4782. Given the incoming field the observations of a
change of level are independent over the coarse sites and read the field on their own blocks. The
appended and terminal stages have no observations. In both cases the incoming law of the step
splits into the law of the field and this noise.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

variable {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ} {t : Tests}

/-- The incoming fields of a level: the closed support of the compact weight. -/
@[expose] def fieldSupport (t : Tests) (b : ℝ) (U : Config (Site R R) n → ℝ) :
    Set (Config (Site R R) n) :=
  closure {q | 0 < compactWeight t b U q}

theorem chi_pos_of_weight {b : ℝ} {U : Config (Site R R) n → ℝ} {q : Config (Site R R) n}
    (hq : 0 < compactWeight t b U q) : q ∈ chart t.τ ∧ ∀ x, 0 < t.χ q x := by
  classical
  unfold compactWeight at hq
  split at hq
  · rename_i hc
    refine ⟨hc, fun x => ?_⟩
    have hnn : ∀ y, 0 ≤ t.χ q y := fun y => (t.cut.bounds _).1
    have hprod := pos_of_mul_pos_right hq (Real.exp_pos _).le
    refine lt_of_le_of_ne (hnn x) fun h0 => ?_
    exact hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ x) h0.symm)
  · exact (lt_irrefl _ hq).elim

theorem fieldSupport_subset_chart (hg : CutoffGuards (R := R) (n := n) t) {b : ℝ}
    {U : Config (Site R R) n → ℝ} {q : Config (Site R R) n} (hq : q ∈ fieldSupport t b U) :
    q ∈ chart t.τ := by
  refine HistoryTerminalData.mem_chart_of_Ecut_le hg ?_
  refine closure_minimal (fun q' hq' => ?_) (HistoryTerminalData.isClosed_Ecut_le t.rate _) hq
  have hχ := (chi_pos_of_weight hq').2
  obtain ⟨hv, -, hE⟩ := hg
  have hT : 0 < t.T := hv.2.2.2.2.2.2.2.1
  change Ecut t.rate q' ≤ 6 * t.T
  unfold Ecut
  refine ciSup_le fun x => ?_
  have h2 : t.Ezero q' x / t.T < 2 := by
    by_contra h
    exact (hχ x).ne' (t.cut.zero _ (not_lt.mp h))
  have h3 := (hE q' x).2
  rw [div_lt_iff₀ hT] at h2
  linarith

/-- The empty family of observation laws. -/
@[expose] def noNoise (R n : ℕ) : Empty → Kernel (Config (Site R R) n) (Sph n) :=
  fun y => nomatch y

/-- The stages without observations. -/
theorem noise_end [LinearOrder (Bond R)]
    {d : StepData (Site R R) Empty (Site R R) (Bond R) n}
    {U a₂ cut} (hd : TerminalStep d t U a₂ cut)
    (hg : CutoffGuards (R := R) (n := n) t) (hn : 0 < n) (b : ℝ)
    (V : Config (Site R R) n → ℝ) :
    Noise d (noNoise R n) (fieldSupport t b V) := by
  have := isProbabilityMeasure_sphUnif hn
  obtain ⟨-, -, hchart, -, -, -, hfine, -⟩ := hd
  have hV : ∀ V W : Config Empty n, V = W := fun V W => Subsingleton.elim _ _
  let V₀ : Config Empty n := fun y => nomatch y
  have hpi : ∀ q, Measure.pi (fun y => noNoise R n y q) = Measure.dirac V₀ :=
    fun q => Measure.pi_of_empty _ V₀
  refine ⟨(fun y => nomatch y), (fun y => nomatch y), fun q hq => ?_, fun q hq => ?_, ?_⟩
  · have hq' := fieldSupport_subset_chart hg hq
    have hprod : productUnif Empty n = Measure.dirac V₀ := by
      unfold productUnif
      exact Measure.pi_of_empty _ V₀
    rw [hpi q]
    unfold Cal.noiseLaw
    rw [hprod, dirac_withDensity]
    have hc : (q, V₀) ∈ d.chart := by
      rw [hchart]; exact hq'
    simp only [ite_eq_left hc, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    unfold SigmaModel.normalize
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  · refine ae_of_all _ fun W => ?_
    have hmaps : Set.MapsTo (fun q' : Config (Site R R) n => (q', W))
        {q' | 0 < compactWeight t b V q'} {r | 0 < d.inWeight r} := by
      intro q' hq'
      obtain ⟨hc, hχ⟩ := chi_pos_of_weight hq'
      have hmem : (q', W) ∈ d.chart := by
        rw [hchart]; exact hc
      change 0 < d.inWeight (q', W)
      unfold StepData.inWeight
      rw [ite_eq_left hmem]
      refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun z _ => ?_)
      cases z with
      | inl x => rw [hfine x _ hmem]; exact hχ x
      | inr y => exact nomatch y
    exact map_mem_closure (f := fun q' : Config (Site R R) n => (q', W))
      (continuous_id.prodMk continuous_const) hq hmaps
  · intro f hf
    have hf' : ∀ r : State (Site R R) Empty n, f (r.1, V₀) = f r :=
      fun r => congrArg f (Prod.ext rfl (hV _ _))
    have : ∀ q : Config (Site R R) n,
        ∫⁻ W, f (q, W) ∂Measure.pi (fun y => noNoise R n y q) = f (q, V₀) := by
      intro q
      rw [hpi q]
      exact lintegral_dirac' _ (hf.comp measurable_prodMk_left)
    simp_rw [this]
    rw [lintegral_map (f := fun q => f (q, V₀)) (hf.comp measurable_prodMk_right)
      measurable_fst]
    exact lintegral_congr fun r => (hf' r).symm

noncomputable section Observation

variable (g : Grid)

/-- The density of the observation at one coarse site. -/
@[expose] def siteWeight (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y) (q : Config g.X n)
    (v : Sph n) : ℝ :=
  Real.exp (-b * (‖(v : Amb n) - hat (g.mean φ q y)‖ ^ 2 / 2 +
      t.ζ * t.B (t.h * t.δ) ‖(v : Amb n) - hat (g.mean φ q y)‖)) *
    t.noiseCut.f ‖(v : Amb n) - hat (g.mean φ q y)‖

theorem noiseWeight_eq_prod (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (q : Config g.X n)
    (V : Config g.Y n) : g.noiseWeight φ t b q V = ∏ y, siteWeight g φ t b y q (V y) := by
  unfold Grid.noiseWeight Grid.Wzero Grid.Nzero siteWeight Grid.noiseChord
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum]

theorem siteWeight_nonneg (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y) (q : Config g.X n)
    (v : Sph n) : 0 ≤ siteWeight g φ t b y q v :=
  mul_nonneg (Real.exp_pos _).le (t.noiseCut.bounds _).1

theorem siteWeight_le_one (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ} (hb : 0 ≤ b) (y : g.Y)
    (q : Config g.X n) (v : Sph n) : siteWeight g φ t b y q v ≤ 1 := by
  have hζ : 0 ≤ t.ζ := ht.2.2.1.le
  have hs : 0 < t.h * t.δ := mul_pos ht.1 ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold siteWeight
  refine (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb) ?_)) (t.noiseCut.bounds _).2 (t.noiseCut.bounds _).1
    zero_le_one).trans_eq (one_mul 1)
  exact add_nonneg (by positivity) (mul_nonneg hζ (penalty_nonneg t hs))

theorem continuous_mean (φ : ℝ → ℝ) (y : g.Y) :
    Continuous (fun q : Config g.X n => g.mean φ q y) := by
  unfold Grid.mean
  refine continuous_finsetSum _ fun x _ => ?_
  have h : Continuous (fun q : Config g.X n => (q x : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply x)
  exact h.const_smul (g.Q φ y x)

theorem measurable_siteWeight (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y) :
    Measurable (fun p : Config g.X n × Sph n => siteWeight g φ t b y p.1 p.2) := by
  have hm : Measurable (fun p : Config g.X n × Sph n => g.mean φ p.1 y) :=
    ((continuous_mean g φ y).comp continuous_fst).measurable
  have hc : Measurable (fun p : Config g.X n × Sph n =>
      ‖(p.2 : Amb n) - hat (g.mean φ p.1 y)‖) := by
    unfold hat
    exact ((continuous_subtype_val.comp continuous_snd).measurable.sub
      (hm.norm.inv.smul hm)).norm
  unfold siteWeight
  refine (Real.measurable_exp.comp (measurable_const.mul
    (((hc.pow_const 2).div_const 2).add (measurable_const.mul
      ((penalty_smooth t _).continuous.measurable.comp hc))))).mul ?_
  exact t.noiseCut.smooth.continuous.measurable.comp hc

/-- The unnormalized law of one observation. -/
@[expose] def siteMeasure (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y) (q : Config g.X n) :
    Measure (Sph n) :=
  (sphUnif n).withDensity fun v => ENNReal.ofReal (siteWeight g φ t b y q v)

theorem measurable_siteMeasure (hn : 0 < n) (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y) :
    Measurable (siteMeasure (n := n) g φ t b y) := by
  have := isProbabilityMeasure_sphUnif hn
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  unfold siteMeasure
  simp_rw [withDensity_apply _ hs]
  exact (measurable_siteWeight g φ t b y).ennreal_ofReal.lintegral_prod_right'

open scoped Classical in
/-- The law of one observation, with the uniform law where the density vanishes. -/
noncomputable def siteKernel (hn : 0 < n) (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y) :
    Kernel (Config g.X n) (Sph n) where
  toFun q := if siteMeasure g φ t b y q Set.univ = 0 then sphUnif n
    else SigmaModel.normalize (siteMeasure g φ t b y q)
  measurable' := by
    have hm := measurable_siteMeasure (n := n) g hn φ t b y
    have hu : Measurable (fun q => siteMeasure (n := n) g φ t b y q Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp hm
    refine Measurable.ite (hu (measurableSet_singleton 0)) measurable_const ?_
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    change Measurable fun q => (siteMeasure g φ t b y q Set.univ)⁻¹ * siteMeasure g φ t b y q s
    exact hu.inv.mul ((Measure.measurable_coe hs).comp hm)

theorem siteKernel_of_ne (hn : 0 < n) (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y)
    (q : Config g.X n) (h0 : siteMeasure g φ t b y q Set.univ ≠ 0) :
    siteKernel g hn φ t b y q = SigmaModel.normalize (siteMeasure g φ t b y q) :=
  ite_eq_right h0

theorem siteKernel_congr (hn : 0 < n) (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (y : g.Y)
    {q q' : Config g.X n} (hq : ∀ x, g.index x = y → q x = q' x) :
    siteKernel g hn φ t b y q = siteKernel g hn φ t b y q' := by
  have hm : g.mean φ q y = g.mean φ q' y := by
    unfold Grid.mean
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : g.index x = y
    · rw [hq x hx]
    · have : g.Q φ y x = 0 := by
        unfold Grid.Q Grid.raw
        rw [ite_eq_right hx, zero_div]
      rw [this, zero_smul, zero_smul]
  have h : siteMeasure g φ t b y q = siteMeasure g φ t b y q' := by
    unfold siteMeasure siteWeight
    rw [hm]
  change (if _ then _ else _) = (if _ then _ else _)
  rw [h]

theorem isMarkov_siteKernel (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) {b : ℝ} (hb : 0 ≤ b)
    (y : g.Y) : IsMarkovKernel (siteKernel (n := n) g hn φ t b y) := by
  classical
  have := isProbabilityMeasure_sphUnif hn
  refine ⟨fun q => ⟨?_⟩⟩
  change (if siteMeasure g φ t b y q Set.univ = 0 then sphUnif n
    else SigmaModel.normalize (siteMeasure g φ t b y q)) Set.univ = 1
  split
  · exact measure_univ
  · rename_i h0
    have htop : siteMeasure g φ t b y q Set.univ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      unfold siteMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine (lintegral_mono fun v => ?_).trans (lintegral_one.trans measure_univ).le
      exact ENNReal.ofReal_le_one.mpr (siteWeight_le_one g φ ht hb y q v)
    unfold SigmaModel.normalize
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]

/-- A unit mean leaves positive mass: the density is positive next to it. -/
theorem siteMeasure_ne_zero (hn : 0 < n) (φ : ℝ → ℝ) (ht : t.Valid) (b : ℝ) (y : g.Y)
    (q : Config g.X n) (hm : g.mean φ q y ≠ 0) : siteMeasure g φ t b y q Set.univ ≠ 0 := by
  have hopen : (sphUnif n).IsOpenPosMeasure := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Amb n) := inferInstance
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have hν : 0 < t.ν₀ := ht.2.2.2.2.2.2.1
  have hu : hat (g.mean φ q y) ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [mem_sphere_zero_iff_norm]
    unfold hat
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  let u : Sph n := ⟨_, hu⟩
  let O : Set (Sph n) := {v | ‖(v : Amb n) - hat (g.mean φ q y)‖ < t.ν₀}
  have hO : IsOpen O :=
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  have huO : u ∈ O := by
    change ‖hat (g.mean φ q y) - hat (g.mean φ q y)‖ < t.ν₀
    rwa [sub_self, norm_zero]
  have hpos : ∀ v ∈ O, ENNReal.ofReal (siteWeight g φ t b y q v) ≠ 0 := by
    intro v hv
    refine (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) ?_)).ne'
    rw [t.noiseCut.one _ hv.le]
    exact one_pos
  intro h0
  have hzero : siteMeasure g φ t b y q O = 0 := measure_mono_null (Set.subset_univ _) h0
  unfold siteMeasure at hzero
  rw [withDensity_apply _ hO.measurableSet, setLIntegral_eq_zero_iff' hO.measurableSet] at hzero
  · exact hO.measure_ne_zero (sphUnif n) ⟨u, huO⟩
      (measure_mono_null (fun v hv => show v ∈ {v | ¬ (v ∈ O →
        ENNReal.ofReal (siteWeight g φ t b y q v) = 0)} from
          fun h => hpos v hv (h hv)) (ae_iff.mp hzero))
  · exact ((measurable_siteWeight g φ t b y).comp
      measurable_prodMk_left).ennreal_ofReal.aemeasurable

end Observation

end SigmaModel.CalRestrictedCoupling
