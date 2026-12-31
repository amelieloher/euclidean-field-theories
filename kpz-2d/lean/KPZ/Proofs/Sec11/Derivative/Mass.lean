module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
public import KPZ.Statements.Sec11.Derivative
import KPZ.Proofs.Closed.FoundationsFlowDerivative
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity

/-! # The starting mass of an observing disk

The numerator and denominator are positive, and the
normalized mass of the periodic disk agrees with its torus projection.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

variable {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw) (d : DerivativeDisk)

private noncomputable def diskSet : Set Plane :=
  {z | ∃ x ∈ Metric.ball d.center d.radius, z - S.toKernelScale.radius η • x ∈ lattice S.side}

private theorem diskSet_eq :
    diskSet S d = ⋃ (m : Fin 2 → ℤ),
      (fun z : Plane => z - S.side.toReal • (WithLp.toLp 2 fun i => (m i : ℝ) : Plane)) ⁻¹'
        ((fun x : Plane => S.toKernelScale.radius η • x) '' Metric.ball d.center d.radius) := by
  ext z
  simp only [diskSet, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image]
  constructor
  · rintro ⟨x, hx, m, hm⟩
    exact ⟨m, x, hx, by change S.side.toReal • _ = _ at hm; rw [hm]; abel⟩
  · rintro ⟨m, x, hx, hm⟩
    exact ⟨x, hx, m, by change S.radius η • x = _ at hm; rw [hm]; abel⟩

private theorem diskSet_open (hr : 0 < S.toKernelScale.radius η) : IsOpen (diskSet S d) := by
  rw [diskSet_eq]
  refine isOpen_iUnion fun m => IsOpen.preimage (continuous_id.sub continuous_const) ?_
  exact (isOpenMap_smul₀ hr.ne' _) Metric.isOpen_ball

private theorem lattice_add {a b : Plane} (ha : a ∈ lattice S.side) (hb : b ∈ lattice S.side) :
    a + b ∈ lattice S.side := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  refine ⟨m + n, ?_⟩
  ext i
  simp only [Pi.add_apply, Int.cast_add, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
  ring

private theorem diskSet_preimage : torusRep S.side ⁻¹' diskSet S d = diskSet S d := by
  ext z
  have hz := WeightAux.torusRep_sub_mem S.side z
  constructor
  · rintro ⟨x, hx, hm⟩
    refine ⟨x, hx, ?_⟩
    convert lattice_add S hm (WeightAux.neg_mem_lattice hz) using 1
    abel
  · rintro ⟨x, hx, hm⟩
    refine ⟨x, hx, ?_⟩
    convert lattice_add S hm hz using 1
    abel

private noncomputable def density (ω : S.toKernelScale.Ω) (x : Plane) : ℝ≥0∞ :=
  let a := S.T * d.times.1.1
  let b := S.T * d.times.1.2
  let y := S.toKernelScale.radius η • d.endpoint
  transitionKernel η S.d S.v S.ξ (Icc a b) a (b + 1) x y ω *
    ENNReal.ofReal (Real.exp (S.H a ω x))

private theorem density_measurable (hT : 0 < S.T) :
    Measurable fun p : S.toKernelScale.Ω × Plane => density S d p.1 p.2 := by
  have hab := mul_lt_mul_of_pos_left d.times.2 hT
  have hab' : S.T * d.times.1.1 < S.T * d.times.1.2 + 1 := by linarith
  have h := (Foundations.measurability η S.d S.v S.side S.window.d_pos S.window.v_pos.le
    (LimitHeights.cutoff_le_side S) _ S.P S.ξ S.white.toIsWhiteNoise _ _ hab').2 (Icc (S.T *
      d.times.1.1) (S.T * d.times.1.2)) measurableSet_Icc
  let a := S.T * d.times.1.1
  let b := S.T * d.times.1.2
  let y := S.toKernelScale.radius η • d.endpoint
  have hmap : Measurable fun p : S.toKernelScale.Ω × Plane => ((p.2, y), p.1) :=
    (measurable_snd.prodMk measurable_const).prodMk measurable_fst
  have hK : Measurable fun p : (Plane × Plane) × S.toKernelScale.Ω =>
      transitionKernel η S.d S.v S.ξ (Icc a b) a (b + 1) p.1.1 p.1.2 p.2 := h.2.1
  have hh : Measurable fun p : S.toKernelScale.Ω × Plane => (S.H a p.1, p.2) :=
    ((S.stationary.measurable a).comp measurable_fst).prodMk measurable_snd
  have he : Measurable fun p : Height × Plane => p.1 p.2 :=
    continuous_eval.measurable
  exact (hK.comp hmap).mul
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (he.comp hh)))

private theorem diskMass_eq (hr : 0 < S.toKernelScale.radius η) (ω : S.toKernelScale.Ω) :
    derivativeStartLaw S d ω (diskSet S d) =
      (∫⁻ x, density S d ω x)⁻¹ * ∫⁻ x in diskSet S d, density S d ω x := by
  change Measure.map (torusRep S.side) (((volume.withDensity (density S d ω)) univ)⁻¹ •
    volume.withDensity (density S d ω)) (diskSet S d) = _
  rw [Measure.map_apply (Maps.measurable_torusRep _) (diskSet_open S d hr).measurableSet,
    diskSet_preimage, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, withDensity_apply _ (diskSet_open S d hr).measurableSet]

/-- The guarded prelimit observation is a measurable real random variable. -/
public theorem measurable_guarded_diskCost :
    Measurable fun ω : S.toKernelScale.Ω =>
      if 2 ≤ S.T * (d.times.1.2 - d.times.1.1) then derivativeDiskCost S d ω else 0 := by
  split_ifs with h
  · have hT : 0 < S.T := pos_of_mul_pos_left (by linarith) (sub_nonneg.mpr d.times.2.le)
    change Measurable fun ω =>
      -Real.log ((derivativeStartLaw S d ω (diskSet S d)).toReal) / S.toKernelScale.size η S.T
    simp_rw [diskMass_eq S d (LimitHeights.radius_pos S hT)]
    apply Measurable.div_const
    refine (Real.measurable_log.comp (ENNReal.measurable_toReal.comp ?_)).neg
    exact (density_measurable S d hT).lintegral_prod_right'.inv.mul
      (density_measurable S d hT).lintegral_prod_right'
  · exact measurable_const

private theorem density_pos (hT : 0 < S.T) (ω : S.toKernelScale.Ω) (x : Plane) :
    0 < density S d ω x := by
  let a := S.T * d.times.1.1
  let b := S.T * d.times.1.2
  let y := S.toKernelScale.radius η • d.endpoint
  have hab : a < b := mul_lt_mul_of_pos_left d.times.2 hT
  have htime : 0 < b + 1 - a := by linarith
  let f := fun X => ENNReal.ofReal
    (weight η S.d S.v S.ξ (Icc a b ∩ Icc a (b + 1)) X ω)
  have hl : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight_path η S.window.d_pos S.window.v_pos.le
      hl S.white.toIsWhiteNoise.measurable_uncurry (measurableSet_Icc.inter measurableSet_Icc)
      ((Metric.isBounded_Icc a b).subset inter_subset_left) ω)
  have hs : Function.support f = univ :=
    eq_univ_of_forall fun X => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hi : 0 < ∫⁻ X, f X ∂bridge a (b + 1) x y := by
    rw [lintegral_pos_iff_support hf, hs, measure_univ]
    exact one_pos
  change 0 < ENNReal.ofReal (heatKernel (b + 1 - a) (y - x)) *
    (∫⁻ X, f X ∂bridge a (b + 1) x y) * ENNReal.ofReal (Real.exp (S.H a ω x))
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (Foundations.HeightHeat.kernel_pos htime _)).ne' hi.ne')
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

private theorem ae_normalization (hT : 0 < S.T) :
    ∀ᵐ ω ∂S.toKernelScale.P,
      (∫⁻ x, density S d ω x) < ⊤ ∧ IsProbabilityMeasure
        ((∫⁻ x, density S d ω x)⁻¹ • (volume.withDensity (density S d ω))) := by
  let a := S.T * d.times.1.1
  let b := S.T * d.times.1.2
  let y := S.toKernelScale.radius η • d.endpoint
  have hab : a < b := mul_lt_mul_of_pos_left d.times.2 hT
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  have hna : -(n : ℝ) ≤ a := by linarith
  have hper : ∀ᵐ ω ∂S.toKernelScale.P, IsPeriodic S.side (S.H a ω) :=
    (S.stationary.solves n).periodic.mono fun _ h => h a hna
  have hD := Foundations.flowDerivative η S.d S.v S.side S.window.d_pos S.window.v_pos.le
    (LimitHeights.cutoff_le_side S) S.side_lt _ S.P S.ξ S.white a b 1 hab one_pos y
  filter_upwards [hD, hper] with ω hω hp
  exact ⟨(hω (S.H a ω) hp).2.1, (hω (S.H a ω) hp).2.2.1⟩

private theorem law_eq (ω : S.toKernelScale.Ω) :
    derivativeStartLaw S d ω = Measure.map (torusRep S.side)
      ((∫⁻ x, density S d ω x)⁻¹ • volume.withDensity (density S d ω)) := by
  change Measure.map (torusRep S.side) (((volume.withDensity (density S d ω)) univ)⁻¹ •
    volume.withDensity (density S d ω)) = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private theorem lintegral_pos_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : Measurable f) (hpos : ∀ x, 0 < f x) (hμ : 0 < μ univ) :
    0 < ∫⁻ x, f x ∂μ := by
  have hs : Function.support f = univ := eq_univ_of_forall fun x => (hpos x).ne'
  rwa [lintegral_pos_iff_support hf, hs]

private theorem diskSet_nonempty : (diskSet S d).Nonempty :=
  ⟨S.toKernelScale.radius η • d.center, d.center, Metric.mem_ball_self d.radius_pos,
    by simpa only [sub_self] using WeightAux.zero_mem_lattice S.side⟩

private theorem density_measurable_at (hT : 0 < S.T) (ω : S.toKernelScale.Ω) :
    Measurable (density S d ω) :=
  Measurable.of_uncurry_left (f := density S d) (density_measurable S d hT)

private theorem disk_restrict_pos (hT : 0 < S.T) :
    0 < (volume.restrict (diskSet S d)) univ := by
  rw [Measure.restrict_apply_univ]
  exact (diskSet_open S d (LimitHeights.radius_pos S hT)).measure_pos volume (diskSet_nonempty S d)

private theorem diskMass_positive (hT : 0 < S.T) (ω : S.toKernelScale.Ω)
    (hfin : (∫⁻ x, density S d ω x) < ⊤) :
    0 < derivativeStartLaw S d ω (diskSet S d) := by
  have hdisk : 0 < ∫⁻ x in diskSet S d, density S d ω x :=
    lintegral_pos_of_pos (density_measurable_at S d hT ω) (density_pos S d hT ω)
      (disk_restrict_pos S d hT)
  have hInv : 0 < (∫⁻ x, density S d ω x)⁻¹ := ENNReal.inv_pos.mpr hfin.ne
  rw [diskMass_eq S d (LimitHeights.radius_pos S hT)]
  exact ENNReal.mul_pos hInv.ne' hdisk.ne'

/-- The derivative is a probability law with positive mass on every observing disk. -/
public theorem ae_diskMass (hT : 0 < S.T) :
    ∀ᵐ ω ∂S.toKernelScale.P,
      let law := derivativeStartLaw S d ω
      let U := {z | ∃ x ∈ Metric.ball d.center d.radius,
        z - S.toKernelScale.radius η • x ∈ lattice S.side}
      IsProbabilityMeasure law ∧ 0 < law U ∧ law U ≤ 1 := by
  filter_upwards [ae_normalization S d hT] with ω hω
  have hp : IsProbabilityMeasure (derivativeStartLaw S d ω) := by
    rw [law_eq S d]
    exact (Measure.isProbabilityMeasure_map_iff
      (Maps.measurable_torusRep S.side).aemeasurable).2 hω.2
  change IsProbabilityMeasure (derivativeStartLaw S d ω) ∧
    0 < derivativeStartLaw S d ω (diskSet S d) ∧ derivativeStartLaw S d ω (diskSet S d) ≤ 1
  exact ⟨hp, diskMass_positive S d hT ω hω.1, prob_le_one⟩

end KPZ.DerivativeProof
