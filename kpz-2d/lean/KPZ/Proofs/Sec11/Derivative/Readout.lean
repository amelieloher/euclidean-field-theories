module

public import KPZ.Proofs.Sec11.Derivative.StartMass
public import KPZ.Proofs.Sec11.Derivative.DiskGeometry
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Common.Lattice

/-! # The initial disk mass read from the planar path measure -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

private theorem periodicDisk_preimage (l : ℝ≥0∞) (R : ℝ) (x : Plane) (r : ℝ) :
    torusRep l ⁻¹' periodicDisk l R x r = periodicDisk l R x r := by
  ext z
  have hw := WeightAux.torusRep_sub_mem l z
  constructor
  · rintro ⟨v, hv, hdist⟩
    refine ⟨v + -(torusRep l z - z), KPZ.add_mem_lattice hv (WeightAux.neg_mem_lattice hw), ?_⟩
    have he : z - (R • x + (v + -(torusRep l z - z))) = torusRep l z - (R • x + v) := by abel
    simpa only [dist_eq_norm, he] using hdist
  · rintro ⟨v, hv, hdist⟩
    refine ⟨v + (torusRep l z - z), KPZ.add_mem_lattice hv hw, ?_⟩
    have he : torusRep l z - (R • x + (v + (torusRep l z - z))) = z - (R • x + v) := by abel
    simpa only [dist_eq_norm, he] using hdist

private theorem initialMass_start_indicator {η : Mollifier} {d v : ℝ}
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (I : Set ℝ) (s u : ℝ) (y : Plane) (H : Ω → Height) (U : Set Plane) (hU : MeasurableSet U) (ω : Ω) :
    initialMass η d v ξ I s u y H ({X | X s ∈ U}.indicator 1) ω =
      ∫⁻ x in U, transitionKernel η d v ξ I s u x y ω * ENNReal.ofReal (Real.exp (H ω x)) := by
  classical
  rw [← lintegral_indicator hU]
  refine lintegral_congr fun x => ?_
  have hb : ∀ᵐ X ∂bridge s u x y, X s = x := by
    have hm : Measurable (bridgePath s u x y) := (Foundations.Measurability.measurable_bridgePath s u).comp
      (measurable_prodMk_left (x := (x, y)))
    rw [bridge, ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval s) measurable_const)]
    filter_upwards [Foundations.split_bridge_endpoints] with B hB
    simp [bridgePath, hB.1]
  by_cases hx : x ∈ U
  · simp only [indicator_of_mem hx, transitionKernel]
    congr 2
    refine lintegral_congr_ae (hb.mono fun X hX => ?_)
    have hmem : X ∈ {X | X s ∈ U} := by simpa only [mem_ofPred_eq, hX] using hx
    simp only [indicator_of_mem hmem, Pi.one_apply, one_mul]
  · simp only [indicator_of_notMem hx]
    change _ * (∫⁻ X, _ ∂bridge s u x y) * _ = 0
    have he : (∫⁻ X, {X | X s ∈ U}.indicator (1 : Path → ℝ≥0∞) X *
        ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) ∂bridge s u x y) = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr_ae (hb.mono fun X hX => ?_)
      have hmem : X ∉ {X | X s ∈ U} := by simpa only [mem_ofPred_eq, hX] using hx
      simp only [indicator_of_notMem hmem, zero_mul]
    rw [he, mul_zero, zero_mul]

private theorem initialMass_center {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (I : Set ℝ) (s u : ℝ) (y : Plane) (H : Ω → Height) (G : Path → ℝ≥0∞) (ω : Ω) :
    initialMass η d v ξ I s u y (fun ω' => center l (H ω')) G ω =
      ENNReal.ofReal (Real.exp (-cellMean l (H ω))) * initialMass η d v ξ I s u y H G ω := by
  unfold initialMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have he : center l (H ω) x = H ω x + (-cellMean l (H ω)) := sub_eq_add_neg _ _
  rw [he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

/-- The mass of a disk under the torus derivative law is the ratio of
the corresponding periodic path mass to the total path mass. -/
public theorem derivativeStartLaw_mass_eq {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk) (ω : S.Ω) :
    let a := S.T * d.times.1.1
    let b := S.T * d.times.1.2
    let R := S.toKernelScale.radius η
    let y := R • d.endpoint
    let U := periodicDisk S.side R d.center d.radius
    let H := fun ω' => center S.side (S.H a ω')
    derivativeStartLaw S d ω U =
      initialMass η S.d S.v S.ξ (Icc a b) a (b + 1) y H ({X | X a ∈ U}.indicator 1) ω /
        initialMass η S.d S.v S.ξ (Icc a b) a (b + 1) y H 1 ω := by
  let a := S.T * d.times.1.1
  let b := S.T * d.times.1.2
  let R := S.toKernelScale.radius η
  let y := R • d.endpoint
  let U := periodicDisk S.side R d.center d.radius
  let H := S.H a
  let D (x : Plane) := transitionKernel η S.d S.v S.ξ (Icc a b) a (b + 1) x y ω *
    ENNReal.ofReal (Real.exp (H ω x))
  let m := ∫⁻ x, D x
  let n := ∫⁻ x in U, D x
  have hU : MeasurableSet U := (periodicDisk_open _ _ _ _).measurableSet
  have hm : initialMass η S.d S.v S.ξ (Icc a b) a (b + 1) y H 1 ω = m := by
    simp only [initialMass, m, D, transitionKernel, Pi.one_apply, one_mul]
  have hn : initialMass η S.d S.v S.ξ (Icc a b) a (b + 1) y H ({X | X a ∈ U}.indicator 1) ω = n :=
    initialMass_start_indicator _ _ _ _ _ _ hU _
  have hread : derivativeStartLaw S d ω U = n / m := by
    change Measure.map (torusRep S.side) (((volume.withDensity D) univ)⁻¹ •
      volume.withDensity D) U = _
    rw [Measure.map_apply (Maps.measurable_torusRep _) hU, periodicDisk_preimage,
      Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, withDensity_apply _ hU, div_eq_mul_inv]
    exact mul_comm _ _
  change derivativeStartLaw S d ω U =
    initialMass η S.d S.v S.ξ (Icc a b) a (b + 1) y (fun ω' => center S.side (H ω'))
      ({X | X a ∈ U}.indicator 1) ω /
      initialMass η S.d S.v S.ξ (Icc a b) a (b + 1) y (fun ω' => center S.side (H ω')) 1 ω
  rw [initialMass_center, initialMass_center, hn, hm,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top, hread]

end KPZ.DerivativeProof
