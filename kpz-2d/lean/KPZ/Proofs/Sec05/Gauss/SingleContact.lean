module

public import KPZ.Proofs.Sec05.Gauss.ContactAssembly
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
One-contact divergence bound. This controls the weighted mass perturbation
by the same integration by parts used for two contacts.
-/

open Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace KPZ

private noncomputable def gauss_single_field (ε : ℝ) (z : Plane) : Plane :=
  gaussContactCutoff ε z • z

private theorem gauss_single_field_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (gauss_single_field ε) :=
  (gauss_contactCutoff_smooth hε).smul contDiff_id

private theorem gauss_single_field_norm {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖gauss_single_field ε z‖ ≤ 1 := by
  rw [gauss_single_field, norm_smul, Real.norm_of_nonneg (gauss_contactCutoff_nonneg hε z),
    gaussContactCutoff, div_mul_eq_mul_div]
  refine (div_le_one₀ (Real.sqrt_pos.2 (by positivity) : 0 < gaussContactRadius ε z)).2 ?_
  exact (mul_le_of_le_one_left (norm_nonneg z) gaussContactBump.le_one).trans
    ((Real.sqrt_sq (norm_nonneg z)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))))

private theorem gauss_single_field_zero (ε : ℝ) (z : Plane) (hz : 3 / 4 ≤ ‖z‖) :
    gauss_single_field ε z = 0 := by
  rw [gauss_single_field, gauss_contactCutoff_zero ε hz, zero_smul]

private theorem gauss_single_field_divergence :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ z : Plane,
      gaussContactCutoff ε z - C ≤ gaussDivergence (gauss_single_field ε) z := by
  let f := fderiv ℝ (gaussContactBump : Plane → ℝ)
  have hc : HasCompactSupport f := gaussContactBump.hasCompactSupport.fderiv ℝ
  have hn : Continuous (fun z => ‖f z‖) :=
    ((gaussContactBump.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
  obtain ⟨C, hC⟩ := ((show IsCompact (tsupport f) from hc).image hn).bddAbove
  let K := max 0 C
  have hK : 0 ≤ K := le_max_left _ _
  have hB (z : Plane) : ‖f z‖ ≤ K := by
    by_cases hz : z ∈ tsupport f
    · exact (hC ⟨z, hz, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact hK
  refine ⟨K, hK, ?_⟩
  intro ε hε z
  let r := gaussContactRadius ε z
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr₂ : r ^ 2 = ‖z‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have he : HasFDerivAt (gaussContactRadius ε) (r⁻¹ • innerSL ℝ z) z := by
    have H := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε ^ 2)).sqrt
      (by positivity : ‖z‖ ^ 2 + ε ^ 2 ≠ 0)
    convert H using 1
    · rfl
    · change _ = (1 / (2 * r)) • ((2 : ℕ) • innerSL ℝ z)
      rw [two_nsmul, ← two_smul ℝ, smul_smul]
      congr 1
      field_simp
  have hβ : Differentiable ℝ (gaussContactBump : Plane → ℝ) :=
    (gaussContactBump.contDiff (n := 1)).differentiable one_ne_zero
  have hder := (hβ z).hasFDerivAt.mul ((hasDerivAt_inv hr.ne').comp_hasFDerivAt z he)
  have hder' : HasFDerivAt (gaussContactCutoff ε)
      (gaussContactBump z • ((-(r ^ 2)⁻¹) • (r⁻¹ • innerSL ℝ z)) +
        r⁻¹ • f z) z := by
    convert hder using 1
    · exact funext fun w => div_eq_mul_inv _ _
    · rfl
  have hId : DifferentiableAt ℝ (fun x : Plane => x) z := differentiableAt_id
  unfold gauss_single_field
  rw [gauss_divergence_smul hId hder'.differentiableAt, hder'.fderiv]
  have htr : gaussDivergence (fun x : Plane => x) z = 2 := by
    unfold gaussDivergence
    change LinearMap.trace ℝ Plane (fderiv ℝ id z).toLinearMap = 2
    rw [fderiv_id, show (ContinuousLinearMap.id ℝ Plane).toLinearMap = LinearMap.id from rfl,
      LinearMap.trace_id]
    norm_num [Plane]
  rw [htr]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hrat : ‖z‖ ^ 2 / r ^ 3 ≤ 1 / r := by
    have H := div_le_div_of_nonneg_right (show ‖z‖ ^ 2 ≤ r ^ 2 by
      rw [hr₂]; exact le_add_of_nonneg_right (sq_nonneg _)) (pow_nonneg hr.le 3)
    exact H.trans_eq (by field_simp)
  have hβ₀ : 0 ≤ gaussContactBump z := gaussContactBump.nonneg
  have H := mul_le_mul_of_nonneg_left hrat hβ₀
  rw [← div_eq_mul_one_div] at H
  have hneg : -K ≤ r⁻¹ * f z z := by
    have hh := (neg_le_abs (f z z)).trans ((Real.norm_eq_abs _).ge.trans ((f z).le_opNorm z))
    have hrz : ‖z‖ ≤ r :=
      (Real.sqrt_sq (norm_nonneg z)).symm.trans_le (Real.sqrt_le_sqrt
        (le_add_of_nonneg_right (sq_nonneg ε)))
    have hh' := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul (hB z) hrz (norm_nonneg z) hK)) (inv_nonneg.mpr hr.le)
    rw [← mul_assoc, mul_comm r⁻¹ K, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at hh'
    linarith only [hh']
  change gaussContactBump z / r - K ≤ gaussContactBump z / r * 2 +
    (gaussContactBump z * (-(r ^ 2)⁻¹ * (r⁻¹ * ‖z‖ ^ 2)) + r⁻¹ * f z z)
  have hrpow : -(r ^ 2)⁻¹ * (r⁻¹ * ‖z‖ ^ 2) = -(‖z‖ ^ 2 / r ^ 3) := by
    field_simp [hr.ne']
  rw [hrpow]
  linarith only [H, hneg]

private noncomputable def periodicSingleField (l : ℝ≥0∞) (ε : ℝ) (z : Plane) : Plane :=
  ∑' β : lattice l, gauss_single_field ε (z - β)

private theorem periodicSingleField_properties {l : ℝ≥0∞}
    (hl : 2 ≤ l.toReal) {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C)
    (hdiv : ∀ z, gaussContactCutoff ε z - C ≤ gaussDivergence (gauss_single_field ε) z) :
    ContDiff ℝ ∞ (periodicSingleField l ε) ∧ ∀ z : Plane,
      ‖periodicSingleField l ε z‖ ≤ 1 ∧
        gaussPeriodicContactWeight l ε z - C ≤ gaussDivergence (periodicSingleField l ε) z := by
  classical
  have H (z : Plane) :
      ContDiffAt ℝ ∞ (periodicSingleField l ε) z ∧ ‖periodicSingleField l ε z‖ ≤ 1 ∧
        gaussPeriodicContactWeight l ε z - C ≤ gaussDivergence (periodicSingleField l ε) z := by
    rcases gauss_lattice_local_translates hl z with ⟨β, hβ⟩ | hZ
    · have he : periodicSingleField l ε =ᶠ[𝓝 z] fun y => gauss_single_field ε (y - β) :=
        hβ.mono (fun _ hy => tsum_eq_single β fun γ hγ => gauss_single_field_zero ε _ (hy _ hγ))
      have ht := (gauss_periodize_eq_single hβ (fun _ => gauss_contactCutoff_zero ε)).eq_of_nhds
      have hs : ContDiff ℝ ∞ (fun y : Plane => gauss_single_field ε (y - β)) :=
        (gauss_single_field_smooth hε).comp (contDiff_id.sub contDiff_const)
      refine ⟨hs.contDiffAt.congr_of_eventuallyEq he, ?_, ?_⟩
      · rw [he.eq_of_nhds]
        exact gauss_single_field_norm hε _
      · change periodize l (gaussContactCutoff ε) z - C ≤ gaussDivergence (periodicSingleField l ε) z
        rw [ht, gaussDivergence, he.fderiv_eq]
        have hd := ((gauss_single_field_smooth hε).differentiable (by simp) (z - β)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const (β : Plane))
        have hf : fderiv ℝ (fun y => gauss_single_field ε (y - β)) z =
            (fderiv ℝ (gauss_single_field ε) (z - β)).comp (ContinuousLinearMap.id ℝ Plane) := hd.fderiv
        rw [hf, ContinuousLinearMap.comp_id]
        exact hdiv _
    · have he : periodicSingleField l ε =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hZ] with y hy
        have hzero (γ : lattice l) : gauss_single_field ε (y - γ) = 0 :=
          gauss_single_field_zero ε _ (hy γ)
        simp only [periodicSingleField, hzero, tsum_zero]
      have ht := (gauss_periodize_eq_zero hZ (fun _ => gauss_contactCutoff_zero ε)).eq_of_nhds
      refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_, ?_⟩
      · rw [he.eq_of_nhds, norm_zero]
        exact zero_le_one
      · change periodize l (gaussContactCutoff ε) z - C ≤ gaussDivergence (periodicSingleField l ε) z
        rw [ht, zero_sub, gaussDivergence, he.fderiv_eq, fderiv_const_apply]
        change -C ≤ LinearMap.trace ℝ Plane 0
        rw [map_zero]
        exact neg_nonpos.mpr hC
  exact ⟨contDiff_iff_contDiffAt.2 (fun z => (H z).1), fun z => (H z).2⟩

/-- One lifted periodic field per contact. -/
public theorem gauss_single_contact_field (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l.toReal → ∀ {ε : ℝ}, 0 < ε →
      ∀ c : GaussPair n → Plane, ∀ e : GaussPair n, ∃ B : GaussianConfigSpace n → GaussianConfigSpace n,
        ContDiff ℝ ∞ B ∧ ∀ x : GaussianConfigSpace n,
          ‖B x‖ ≤ 1 ∧ gaussPairWeight l ε c e x - C ≤ gaussDivergence B x := by
  classical
  obtain ⟨C, hC, hC'⟩ := gauss_single_field_divergence
  refine ⟨C, hC, ?_⟩
  intro l hl ε hε c e
  let D := gaussPairDisplacement e.1.1 e.1.2
  let L : Plane →L[ℝ] GaussianConfigSpace n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Plane)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) e.1.1)
  have hL (z : Plane) : L z = PiLp.single 2 e.1.1 z := rfl
  have hDL : Function.RightInverse L D := by
    intro z
    rw [hL]
    change gaussPairDisplacement e.1.1 e.1.2 (PiLp.single 2 e.1.1 z) = z
    simp only [gaussPairDisplacement_apply, PiLp.single_eq_same,
      PiLp.single_eq_of_ne 2 (ne_of_gt e.2), sub_zero]
  obtain ⟨hS, hs⟩ := periodicSingleField_properties hl hε hC (hC' ε hε)
  let B (y : GaussianConfigSpace n) := L (periodicSingleField l ε (D y - c e))
  refine ⟨B, L.contDiff.comp (hS.comp (D.contDiff.sub contDiff_const)), fun x => ?_⟩
  constructor
  · rw [show B x = L (periodicSingleField l ε (D x - c e)) from rfl, hL, PiLp.norm_single]
    exact (hs _).1
  · unfold B
    rw [gauss_divergence_lift D L hDL _ _ _ (hS.differentiable (by simp) _)]
    exact (hs _).2

end KPZ
