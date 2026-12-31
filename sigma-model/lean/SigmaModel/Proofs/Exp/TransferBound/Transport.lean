module

public import SigmaModel.Proofs.Exp.TransferBound.Chart
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import SigmaModel.Proofs.Exp.TransferBound.Jacobian
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Ambient coordinates holding physical spins fixed (DensityTransferBound, L1507–L1514)

The tangent coordinate changes charts on the held sites. An independent radial coordinate
is carried identically, so the transformation is nonsingular in the ambient field.
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates ContinuousLinearMap MeasureTheory Set
noncomputable section

variable {n : ℕ}

theorem tangL_idem (T : Sph n) (v : Amb n) :
    tangL (T : Amb n) (tangL (T : Amb n) v) = tangL (T : Amb n) v :=
  tang_eq_self T ⟨_, tang_mem T v⟩

theorem tangL_radial (T : Sph n) (v : Amb n) :
    tangL (T : Amb n) (radialMap (T : Amb n) v) = 0 := by
  change tangL (T : Amb n) (inner ℝ (T : Amb n) v • (T : Amb n)) = 0
  rw [map_smul]
  have h : tangL (T : Amb n) (T : Amb n) = 0 := by
    simp [tangL, norm_eq_of_mem_sphere T]
  rw [h, smul_zero]

theorem radial_tangL (T : Sph n) (v : Amb n) :
    radialMap (T : Amb n) (tangL (T : Amb n) v) = 0 := by
  change inner ℝ (T : Amb n) (tang (T : Amb n) v) • (T : Amb n) = 0
  rw [spin_inner_tangent T ⟨_, tang_mem T v⟩, zero_smul]

private theorem radial_idem (T : Sph n) (v : Amb n) :
    radialMap (T : Amb n) (radialMap (T : Amb n) v) = radialMap (T : Amb n) v := by
  change inner ℝ (T : Amb n) (inner ℝ (T : Amb n) v • (T : Amb n)) • (T : Amb n) = _
  simp [radialMap, inner_smul_right, norm_eq_of_mem_sphere T]

theorem tangL_add_radial (T : Sph n) (v : Amb n) :
    tangL (T : Amb n) v + radialMap (T : Amb n) v = v := by
  change v - inner ℝ (T : Amb n) v • (T : Amb n) +
    inner ℝ (T : Amb n) v • (T : Amb n) = v
  exact sub_add_cancel _ _

theorem chartSpin_congr_proj (T : Sph n) {v w : Amb n}
    (h : tangL (T : Amb n) v = tangL (T : Amb n) w) :
    chartSpin T v = chartSpin T w := by
  change tang (T : Amb n) v = tang (T : Amb n) w at h
  apply Subtype.ext
  by_cases hv : ‖tang (T : Amb n) v‖ ≤ 1
  · have hw : ‖tang (T : Amb n) w‖ ≤ 1 := h ▸ hv
    rw [chartSpin, dite_eq_left hv, chartSpin, dite_eq_left hw]
    change √(1 - ‖tang (T : Amb n) v‖ ^ 2) • (T : Amb n) + tang (T : Amb n) v = _
    rw [h]
  · have hw : ¬ ‖tang (T : Amb n) w‖ ≤ 1 := h ▸ hv
    rw [chartSpin, dite_eq_right hv, chartSpin, dite_eq_right hw]

private theorem chartSpin_proj (T : Sph n) {v : Amb n} (h : ‖tangL (T : Amb n) v‖ ≤ 1) :
    tangL (T : Amb n) (chartSpin T v : Amb n) = tangL (T : Amb n) v := by
  change ‖tang (T : Amb n) v‖ ≤ 1 at h
  rw [chartSpin, dite_eq_left h]
  change tangL (T : Amb n)
    (√(1 - ‖tang (T : Amb n) v‖ ^ 2) • (T : Amb n) + tangL (T : Amb n) v) = _
  rw [map_add, map_smul, tangL_idem]
  have hg : tangL (T : Amb n) (T : Amb n) = 0 := by
    simp [tangL, norm_eq_of_mem_sphere T]
  simp [hg]

/-- The change of ambient integration coordinate at a held site. -/
@[expose] def heldCoordinate (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) : Amb n :=
  tangL (T : Amb n) (R.symm (chartSpin T v : Amb n)) + radialMap (T : Amb n) v

theorem heldCoordinate_radial (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) :
    radialMap (T : Amb n) (heldCoordinate T R v) = radialMap (T : Amb n) v := by
  rw [heldCoordinate, map_add, radial_tangL, zero_add, radial_idem]

theorem heldCoordinate_spin (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n)
    (h : 0 ≤ inner ℝ (T : Amb n) (R.symm (chartSpin T v : Amb n))) :
    R (chartSpin T (heldCoordinate T R v) : Amb n) = (chartSpin T v : Amb n) := by
  let q : Sph n := ⟨R.symm (chartSpin T v : Amb n), by simp⟩
  have he : chartSpin T (heldCoordinate T R v) = q := by
    rw [← chartSpin_tang T q h]
    apply chartSpin_congr_proj
    rw [heldCoordinate, map_add, tangL_radial, add_zero, tangL_idem]
  rw [he]
  exact R.apply_symm_apply _

theorem heldCoordinate_injective (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) {v w : Amb n}
    (hv : ‖tangL (T : Amb n) v‖ ≤ 1) (hw : ‖tangL (T : Amb n) w‖ ≤ 1)
    (hv' : 0 ≤ inner ℝ (T : Amb n) (R.symm (chartSpin T v : Amb n)))
    (hw' : 0 ≤ inner ℝ (T : Amb n) (R.symm (chartSpin T w : Amb n)))
    (he : heldCoordinate T R v = heldCoordinate T R w) : v = w := by
  have hrad := congrArg (radialMap (T : Amb n)) he
  rw [heldCoordinate_radial, heldCoordinate_radial] at hrad
  have hs : chartSpin T v = chartSpin T w := by
    apply Subtype.ext
    rw [← heldCoordinate_spin T R v hv', ← heldCoordinate_spin T R w hw', he]
  have htan := congrArg (fun q : Sph n => tangL (T : Amb n) (q : Amb n)) hs
  rw [chartSpin_proj T hv, chartSpin_proj T hw] at htan
  rw [← tangL_add_radial T v, ← tangL_add_radial T w, htan, hrad]

theorem heldCoordinate_preimage (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (w : Amb n)
    (hw : ‖tangL (T : Amb n) w‖ ≤ 1)
    (h : 0 ≤ inner ℝ (T : Amb n) (R (chartSpin T w : Amb n))) :
    ∃ v, heldCoordinate T R v = w ∧
      tangL (T : Amb n) v = tangL (T : Amb n) (R (chartSpin T w : Amb n)) := by
  let q : Sph n := ⟨R (chartSpin T w : Amb n), by simp⟩
  let v := tangL (T : Amb n) (q : Amb n) + radialMap (T : Amb n) w
  have hv : tangL (T : Amb n) v = tangL (T : Amb n) (q : Amb n) := by
    rw [map_add, tangL_idem, tangL_radial, add_zero]
  have hspin : chartSpin T v = q := by
    rw [← chartSpin_tang T q h]
    exact chartSpin_congr_proj T hv
  refine ⟨v, ?_, hv⟩
  rw [heldCoordinate, hspin]
  change tangL (T : Amb n) (R.symm (R (chartSpin T w : Amb n))) +
    radialMap (T : Amb n) v = w
  rw [R.symm_apply_apply, chartSpin_proj T hw]
  change tangL (T : Amb n) w + radialMap (T : Amb n)
    (tangL (T : Amb n) (q : Amb n) + radialMap (T : Amb n) w) = w
  rw [map_add, radial_tangL, zero_add, radial_idem]
  exact tangL_add_radial T w


private theorem chartSpin_hasFDerivAt (T : Sph n) {v : Amb n}
    (hv : ‖tangL (T : Amb n) v‖ < 1) :
    HasFDerivAt (fun w => (chartSpin T w : Amb n))
      (graphDifferential (T : Amb n) (tangL (T : Amb n) v)) v := by
  let P := tangL (T : Amb n)
  let w := P v
  let h := √(1 - ‖w‖ ^ 2)
  have hp : 0 < 1 - ‖w‖ ^ 2 := by
    have hh : ‖w‖ < 1 := hv
    nlinarith [norm_nonneg w]
  have hh : 0 < h := Real.sqrt_pos.mpr hp
  have hd := ((P.hasFDerivAt (x := v)).norm_sq.const_sub (1 : ℝ)).sqrt hp.ne'
  have hd' : HasFDerivAt (fun z => √(1 - ‖P z‖ ^ 2))
      ((-h⁻¹ : ℝ) • innerSL ℝ w) v := by
    refine hd.congr_fderiv ?_
    ext1 z
    have hi : inner ℝ w (P z) = inner ℝ w z :=
      inner_tang T ⟨w, tang_mem T v⟩ z
    simp only [one_div, neg_apply, smul_apply, comp_apply, innerSL_apply_apply]
    simp only [smul_eq_mul]
    change (2 * h)⁻¹ * -(2 • inner ℝ w (P z)) = -h⁻¹ * inner ℝ w z
    rw [hi]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  have hgraph := (hd'.smul (hasFDerivAt_const (T : Amb n) v)).add
    (P.hasFDerivAt (x := v))
  have hderiv : HasFDerivAt
      (fun z => √(1 - ‖P z‖ ^ 2) • (T : Amb n) + P z)
      (graphDifferential (T : Amb n) w) v := by
    refine hgraph.congr_fderiv ?_
    ext1 z
    simp only [graphDifferential, add_apply, sub_apply, smulRight_apply,
      smul_zero, zero_add, innerSL_apply_apply, h, smul_smul, neg_smul, neg_apply,
      smul_apply, smul_eq_mul]
    rw [mul_comm ((√(1 - ‖w‖ ^ 2))⁻¹) (inner ℝ w z)]
    change -((inner ℝ w z * (√(1 - ‖w‖ ^ 2))⁻¹) • (T : Amb n)) + P z =
      P z - (inner ℝ w z * (√(1 - ‖w‖ ^ 2))⁻¹) • (T : Amb n)
    abel
  apply hderiv.congr_of_eventuallyEq
  have he : ∀ᶠ z in nhds v, ‖P z‖ < 1 :=
    P.continuous.continuousAt.norm (Iio_mem_nhds hv)
  filter_upwards [he] with z hz
  change ‖tang (T : Amb n) z‖ < 1 at hz
  rw [chartSpin, dite_eq_left hz.le]
  rfl

theorem heldCoordinate_hasFDerivAt (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    {v : Amb n} (hv : ‖tangL (T : Amb n) v‖ < 1) :
    HasFDerivAt (heldCoordinate T R)
      (holdDifferential R.symm.toContinuousLinearEquiv.toContinuousLinearMap
        (T : Amb n) (tangL (T : Amb n) v)) v := by
  let L := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (tangL (T : Amb n)).hasFDerivAt.comp v
    (L.hasFDerivAt.comp v (chartSpin_hasFDerivAt T hv))
  unfold heldCoordinate holdDifferential
  exact h.add (radialMap (T : Amb n)).hasFDerivAt

variable {ι : Type} [Fintype ι]

/-- The common cylinder on which the held charts are principal. -/
@[expose] def transportDomain (T : ι → Sph n) (S : Finset ι) : Set (ι → Amb n) :=
  {v | ∀ i ∈ S, ‖tangL (T i : Amb n) (v i)‖ < 1 / 2}

omit [Fintype ι] in
theorem transportDomain_open (T : ι → Sph n) (S : Finset ι) :
    IsOpen (transportDomain T S) := by
  have he : transportDomain T S =
      ⋂ i ∈ S, {v : ι → Amb n | ‖tangL (T i : Amb n) (v i)‖ < 1 / 2} := by
    ext v
    simp [transportDomain]
  rw [he]
  refine isOpen_biInter_finset fun i _ => ?_
  exact isOpen_lt ((tangL (T i : Amb n)).continuous.comp (continuous_apply i)).norm continuous_const

open Classical in
/-- The full-field coordinate transport holds the physical spins at the selected sites. -/
@[expose] def transportField (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) : ι → Amb n :=
  fun i => if i ∈ S then heldCoordinate (T i) (R i) (v i) else v i

open Classical in
theorem transportField_hasFDerivAt (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) {v : ι → Amb n} (hv : v ∈ transportDomain T S) :
    HasFDerivAt (transportField T S R)
      (pi fun i => (if i ∈ S then
        holdDifferential (R i).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (T i : Amb n) (tangL (T i : Amb n) (v i)) else 1).comp (proj i)) v := by
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [transportField, hi, ite_true]
    exact (heldCoordinate_hasFDerivAt (T i) (R i) ((hv i hi).trans (by norm_num))).comp v
      (proj i : (ι → Amb n) →L[ℝ] Amb n).hasFDerivAt
  · simp only [transportField, hi, ite_false]
    exact (ContinuousLinearMap.proj i : (ι → Amb n) →L[ℝ] Amb n).hasFDerivAt

open Classical in
omit [Fintype ι] in
theorem transportField_injOn (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR : ∀ i ∈ S, ∀ v, ‖tangL (T i : Amb n) v‖ < 1 / 2 →
      0 ≤ inner ℝ (T i : Amb n) ((R i).symm (chartSpin (T i) v : Amb n))) :
    InjOn (transportField T S R) (transportDomain T S) := by
  intro v hv w hw he
  funext i
  have h := congrFun he i
  by_cases hi : i ∈ S
  · simp only [transportField, hi, ite_true] at h
    exact heldCoordinate_injective (T i) (R i) ((hv i hi).le.trans (by norm_num))
      ((hw i hi).le.trans (by norm_num)) (hR i hi _ (hv i hi)) (hR i hi _ (hw i hi)) h
  · simpa only [transportField, hi, ite_false] using h

open Classical in
omit [Fintype ι] in
theorem transportField_coverage (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (w : ι → Amb n)
    (hw : ∀ i ∈ S, ‖tangL (T i : Amb n) (w i)‖ ≤ 1 ∧
      0 ≤ inner ℝ (T i : Amb n) (R i (chartSpin (T i) (w i) : Amb n)) ∧
      ‖tangL (T i : Amb n) (R i (chartSpin (T i) (w i) : Amb n))‖ < 1 / 2) :
    w ∈ transportField T S R '' transportDomain T S := by
  have he (i : S) := heldCoordinate_preimage (T i) (R i) (w i)
    (hw i i.property).1 (hw i i.property).2.1
  choose a ha₁ ha₂ using he
  let v : ι → Amb n := fun i => if hi : i ∈ S then a ⟨i, hi⟩ else w i
  refine ⟨v, ?_, ?_⟩
  · intro i hi
    rw [show v i = a ⟨i,hi⟩ by simp [v, hi], ha₂ ⟨i,hi⟩]
    exact (hw i hi).2.2
  · funext i
    by_cases hi : i ∈ S
    · simp only [transportField, hi, ite_true, v, dite_eq_left hi]
      exact ha₁ ⟨i, hi⟩
    · simp [transportField, hi, v]

/-- Change variables on the common cylinder. -/
theorem transportField_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR : ∀ i ∈ S, ∀ v, ‖tangL (T i : Amb n) v‖ < 1 / 2 →
      0 ≤ inner ℝ (T i : Amb n) ((R i).symm (chartSpin (T i) v : Amb n)))
    (f : (ι → Amb n) → W)
    (hf : Function.support f ⊆ transportField T S R '' transportDomain T S) :
    (∫ w, f w) = ∫ v in transportDomain T S,
      |(fderiv ℝ (transportField T S R) v).det| • f (transportField T S R v) := by
  have hdiff (v) (hv : v ∈ transportDomain T S) :
      HasFDerivWithinAt (transportField T S R) (fderiv ℝ (transportField T S R) v)
        (transportDomain T S) v := by
    have hd := transportField_hasFDerivAt T S R hv
    rw [hd.fderiv]
    exact hd.hasFDerivWithinAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := transportField T S R ''
    transportDomain T S) (fun x hx => by
      by_contra hn
      exact hx (hf hn))]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume
    (transportDomain_open T S).measurableSet hdiff (transportField_injOn T S R hR) f


/-- A product of fixed-dimensional determinants is the mixed-chart Jacobian. -/
theorem transportField_abs_det (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) (hv : v ∈ transportDomain T S) :
    |(fderiv ℝ (transportField T S R) v).det| =
      ∏ i ∈ S, |(holdDifferential (R i).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (T i : Amb n) (tangL (T i : Amb n) (v i))).det| := by
  classical
  rw [(transportField_hasFDerivAt T S R hv).fderiv, ContinuousLinearMap.det_pi,
    Finset.abs_prod]
  have hs : (Finset.univ.filter fun i => i ∈ S) = S := by ext i; simp
  conv_rhs => rw [← hs, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
  · simp [hi, ContinuousLinearMap.det]


/-- A principal graph-chart spin is close to its pole in proportion to its tangent coordinate. -/
theorem chartSpin_chord_le (T : Sph n) {v : Amb n} (hv : ‖tangL (T : Amb n) v‖ ≤ 1) :
    ‖(chartSpin T v : Amb n) - (T : Amb n)‖ ≤ 2 * ‖tangL (T : Amb n) v‖ := by
  have ht : ‖(T : Amb n)‖ = 1 := by simp
  have hv' : ‖tang (T : Amb n) v‖ ≤ 1 := hv
  let a := ‖tang (T : Amb n) v‖
  have ha : 0 ≤ a := norm_nonneg _
  have ha₁ : a ≤ 1 := hv'
  have hh : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hroot : 1 - a ^ 2 ≤ √(1 - a ^ 2) := by
    have h : √(1 - a ^ 2) ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith⟩
    nlinarith [Real.sq_sqrt hh, Real.sqrt_nonneg (1 - a ^ 2)]
  have hinner := inner_eq_one_sub_chord T (chartSpin T v)
  have hr : inner ℝ (T : Amb n) (chartSpin T v : Amb n) = √(1 - a ^ 2) := by
    rw [chartSpin, dite_eq_left hv']
    change inner ℝ (T : Amb n) (√(1 - a ^ 2) • (T : Amb n) + tang (T : Amb n) v) = _
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ht,
      show inner ℝ (T : Amb n) (tang (T : Amb n) v) = 0 from spin_inner_tangent T ⟨_, tang_mem T v⟩]
    ring
  rw [hr] at hinner
  change ‖(chartSpin T v : Amb n) - (T : Amb n)‖ ≤ 2 * a
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * a)).mp
  nlinarith only [hinner, hroot, sq_nonneg a]

theorem heldCoordinate_refl (T : Sph n) {v : Amb n} (hv : ‖tangL (T : Amb n) v‖ ≤ 1) :
    heldCoordinate T (LinearIsometryEquiv.refl ℝ (Amb n)) v = v := by
  change tangL (T : Amb n) (chartSpin T v : Amb n) + radialMap (T : Amb n) v = v
  rw [chartSpin_proj T hv]
  exact tangL_add_radial T v

omit [Fintype ι] in
/-- The radial part of the full-field transport is unchanged at every site. -/
theorem transportField_radial (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) (i : ι) :
    radialMap (T i : Amb n) (transportField T S R v i) = radialMap (T i : Amb n) (v i) := by
  classical
  by_cases hi : i ∈ S
  · simp only [transportField, hi, ite_true, heldCoordinate_radial]
  · simp [transportField, hi]


/-- Apply an ambient isometry to a spin. -/
@[expose] def rotatedSphere (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Sph n) : Sph n :=
  ⟨R q, by rw [Metric.mem_sphere, dist_zero_right, R.norm_map]; simp⟩

theorem tang_norm_le (T : Sph n) (v : Amb n) : ‖tangL (T : Amb n) v‖ ≤ ‖v‖ := by
  have h := (ObsJets.tangentPart (n := n) T).le_opNorm v
  rw [ObsJets.tangentPart_apply] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (ObsJets.tangentPart_norm T))

omit [Fintype ι] in
theorem transport_good (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (h : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8) :
    ∀ i ∈ S, ∀ v, ‖tangL (T i : Amb n) v‖ < 1 / 2 →
      0 ≤ inner ℝ (T i : Amb n) ((R i).symm (chartSpin (T i) v : Amb n)) := by
  intro i hi v hv
  let q := rotatedSphere (R i).symm (chartSpin (T i) v)
  change 0 ≤ inner ℝ (T i : Amb n) (q : Amb n)
  rw [inner_eq_one_sub_chord]
  have he : ‖(q : Amb n) - T i‖ =
      ‖(chartSpin (T i) v : Amb n) - R i (T i : Amb n)‖ := by
    rw [← (R i).norm_map, map_sub]
    change ‖R i ((R i).symm (chartSpin (T i) v : Amb n)) - R i (T i : Amb n)‖ = _
    rw [(R i).apply_symm_apply]
  have ht := (norm_sub_le_norm_sub_add_norm_sub (chartSpin (T i) v : Amb n)
    (T i : Amb n) (R i (T i : Amb n)))
  rw [norm_sub_rev (T i : Amb n)] at ht
  have hchart := chartSpin_chord_le (T i) (hv.le.trans (by norm_num))
  have hdist : ‖(q : Amb n) - T i‖ ≤ 9 / 8 := by linarith [he, ht, hchart, hv, h i hi]
  nlinarith [norm_nonneg ((q : Amb n) - T i)]

omit [Fintype ι] in
theorem transport_coverage_cap (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (w : ι → Amb n)
    (hR : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8)
    (hcap : ∀ i ∈ S, ‖R i (chartSpin (T i) (w i) : Amb n) - R i (T i : Amb n)‖ ≤ 1 / 8) :
    w ∈ transportField T S R '' transportDomain T S := by
  apply transportField_coverage
  intro i hi
  have h := hcap i hi
  rw [← map_sub, (R i).norm_map] at h
  have hw : ‖tangL (T i : Amb n) (w i)‖ ≤ 1 := by
    by_contra hn
    change ¬ ‖tang (T i : Amb n) (w i)‖ ≤ 1 at hn
    rw [chartSpin, dite_eq_right hn] at h
    change ‖-(T i : Amb n) - T i‖ ≤ _ at h
    rw [show -(T i : Amb n) - T i = (-2 : ℝ) • (T i : Amb n) by
      rw [show (-2 : ℝ) = -(1 : ℝ) + -(1 : ℝ) by ring, add_smul,
        neg_one_smul, sub_eq_add_neg],
      norm_smul, norm_eq_of_mem_sphere (T i)] at h
    norm_num at h
  let q := rotatedSphere (R i) (chartSpin (T i) (w i))
  have hq : ‖(q : Amb n) - T i‖ ≤ 1 / 4 := by
    have hb := norm_sub_le_norm_sub_add_norm_sub (q : Amb n) (R i (T i : Amb n)) (T i : Amb n)
    have hc : ‖(q : Amb n) - R i (T i : Amb n)‖ ≤ 1 / 8 := hcap i hi
    exact hb.trans (by linarith [hc, hR i hi])
  have hinner : 0 ≤ inner ℝ (T i : Amb n) (q : Amb n) := by
    rw [inner_eq_one_sub_chord]
    nlinarith [norm_nonneg ((q : Amb n) - T i)]
  have hp : ‖tangL (T i : Amb n) (q : Amb n)‖ < 1 / 2 := by
    have hz : tangL (T i : Amb n) (T i : Amb n) = 0 := by
      simp [tangL, norm_eq_of_mem_sphere (T i)]
    have he : tangL (T i : Amb n) (q : Amb n) =
        tangL (T i : Amb n) ((q : Amb n) - T i) := by rw [map_sub, hz, sub_zero]
    rw [he]
    exact ((tang_norm_le (T i) _).trans hq).trans_lt (by norm_num)
  exact ⟨hw, hinner, hp⟩

/-- The graph branch is smooth on the open tangent ball. -/
theorem chartSpin_smooth_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Sph n) {v : E → Amb n} {x : E} {r : WithTop ℕ∞}
    (hv : ContDiffAt ℝ r v x) (h : ‖tangL (T : Amb n) (v x)‖ < 1) :
    ContDiffAt ℝ r (fun z => (chartSpin T (v z) : Amb n)) x := by
  let P := tangL (T : Amb n)
  have hP : ContDiffAt ℝ r (fun z => P (v z)) x := P.contDiff.contDiffAt.comp x hv
  have hp : 0 < 1 - ‖P (v x)‖ ^ 2 := by
    change ‖P (v x)‖ < 1 at h
    nlinarith [norm_nonneg (P (v x))]
  have hnorm : ContDiffAt ℝ r (fun z => ‖P (v z)‖ ^ 2) x :=
    hP.norm_sq ℝ
  have hgraph := (((contDiffAt_const.sub hnorm).sqrt hp.ne').smul
    (contDiffAt_const (c := (T : Amb n)))).add hP
  apply hgraph.congr_of_eventuallyEq
  have he : ∀ᶠ z in nhds x, ‖P (v z)‖ < 1 := hP.continuousAt.norm (Iio_mem_nhds h)
  filter_upwards [he] with z hz
  change ‖tang (T : Amb n) (v z)‖ < 1 at hz
  rw [chartSpin, dite_eq_left hz.le]
  rfl

theorem transportField_smooth_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ι → Sph n) (S : Finset ι) (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    {v : E → ι → Amb n} {x : E} {r : WithTop ℕ∞}
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x)
    (hV : ContDiffAt ℝ r v x) (hv : v x ∈ transportDomain T S) :
    ContDiffAt ℝ r (fun z => transportField T S (R z) (v z)) x := by
  classical
  rw [contDiffAt_pi] at hV ⊢
  intro i
  by_cases hi : i ∈ S
  · simp only [transportField, hi, ite_true, heldCoordinate]
    have h := (hR i).clm_apply (chartSpin_smooth_along (T i) (hV i)
      ((hv i hi).trans (by norm_num)))
    exact ((tangL (T i : Amb n)).contDiff.contDiffAt.comp x h).add
      ((radialMap (T i : Amb n)).contDiff.contDiffAt.comp x (hV i))
  · simp only [transportField, hi, ite_false]
    exact hV i

open Classical in
/-- Only the held tangent coordinates affect the nonlinear part of the transport. -/
@[expose] def heldProj (T : ι → Sph n) (S : Finset ι) (v : ι → Amb n) : ι → Amb n :=
  fun i => if i ∈ S then tangL (T i : Amb n) (v i) else 0

theorem heldProj_bound (T : ι → Sph n) (S : Finset ι) (v : ι → Amb n)
    (hv : v ∈ transportDomain T S) : ‖heldProj T S v‖ ≤ 1 / 2 := by
  classical
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  intro i
  by_cases hi : i ∈ S
  · simpa only [heldProj, hi, ite_true] using (hv i hi).le
  · simp [heldProj, hi]

omit [Fintype ι] in
theorem transport_correction (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) :
    transportField T S R v - v =
      transportField T S R (heldProj T S v) - heldProj T S v := by
  classical
  funext i
  by_cases hi : i ∈ S
  · simp only [transportField, hi, ite_true, heldProj, Pi.sub_apply, heldCoordinate,
      radial_tangL]
    have he : chartSpin (T i) (tangL (T i : Amb n) (v i)) = chartSpin (T i) (v i) :=
      chartSpin_congr_proj _ (tangL_idem _ _)
    rw [he, add_zero]
    have h := tangL_add_radial (T i) (v i)
    calc
      _ = tangL (T i : Amb n) ((R i).symm (chartSpin (T i) (v i))) +
          (radialMap (T i : Amb n) (v i) - v i) := by abel
      _ = _ := by
        have hh : radialMap (T i : Amb n) (v i) - v i = -tangL (T i : Amb n) (v i) :=
          eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, add_comm, h, sub_self])
        rw [hh, sub_eq_add_neg]
  · simp [transportField, hi, heldProj]

end

end SigmaModel.DensityTransferBound
