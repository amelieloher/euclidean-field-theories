module

public import KPZ.Defs.Mollifier
import KPZ.Proofs.Sanity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Periodization of the profile kernel

Local finiteness of the translates and the fundamental cell in the spatial covariance
calculation of Section 8.2.
-/

public section

open MeasureTheory Filter Set Metric Module
open scoped ENNReal Pointwise Topology Convolution

namespace KPZ.Foundations.Profile

private noncomputable def latticeBasis (a : ℝ) (ha : a ≠ 0) : Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (ι := Fin 2) ℝ).toBasis.isUnitSMul fun _ => ha.isUnit

private theorem latticeBasis_repr (a : ℝ) (ha : a ≠ 0) (x : Plane) (i : Fin 2) :
    (latticeBasis a ha).repr x i = a⁻¹ * x i := by
  simp [latticeBasis, Basis.repr_isUnitSMul, Units.smul_def]

private theorem lattice_eq_span (l : ℝ≥0∞) (ha : l.toReal ≠ 0) :
    lattice l = (Submodule.span ℤ (Set.range (latticeBasis l.toReal ha)) : Set Plane) := by
  ext x
  rw [SetLike.mem_coe, Basis.mem_span_iff_repr_mem]
  constructor
  · rintro ⟨m, rfl⟩ i
    refine ⟨m i, ?_⟩
    rw [latticeBasis_repr]
    change (m i : ℝ) = l.toReal⁻¹ * (l.toReal * (m i : ℝ))
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · intro hx
    choose m hm using hx
    refine ⟨m, ?_⟩
    ext i
    have hi := hm i
    rw [latticeBasis_repr] at hi
    change l.toReal * (m i : ℝ) = x i
    change (m i : ℝ) = l.toReal⁻¹ * x i at hi
    rw [hi, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private theorem finite_lattice_in_ball (l : ℝ≥0∞) (ha : l.toReal ≠ 0) (R : ℝ) :
    ({β : lattice l | ‖(β : Plane)‖ ≤ R} : Set (lattice l)).Finite := by
  have h := ZSpan.setFinite_inter (latticeBasis l.toReal ha)
    (s := closedBall (0 : Plane) R) (isBounded_closedBall (x := (0 : Plane)) (r := R))
  rw [← lattice_eq_span l ha] at h
  convert h.preimage Subtype.val_injective.injOn using 1
  ext β
  simp [Metric.mem_closedBall, dist_zero_right]

theorem periodize_eq_sum_on_ball {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {f : Plane → ℝ}
    {R S : ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ B : Finset (lattice l), ∀ x, ‖x‖ ≤ S →
      ∀ β ∉ B, f (x - β) = 0 := by
  classical
  let hB := finite_lattice_in_ball l hl (R + S)
  refine ⟨hB.toFinset, fun x hx β hβ => hf _ ?_⟩
  have hβ' : R + S < ‖(β : Plane)‖ := by
    simpa [hB, not_le] using hβ
  have ht := norm_sub_le x (x - (β : Plane))
  rw [sub_sub_cancel] at ht
  linarith

theorem contDiff_periodize {l : ℝ≥0∞} (hl : 0 < l) {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (periodize l f) := by
  by_cases htop : l = ⊤
  · simpa only [htop, periodize_top] using hf
  have hl' : l.toReal ≠ 0 := (ENNReal.toReal_pos hl.ne' htop).ne'
  apply contDiff_iff_contDiffAt.2
  intro x
  obtain ⟨B, hB⟩ := periodize_eq_sum_on_ball hl' (S := ‖x‖ + 1) hR
  apply (ContDiff.sum fun β (_ : β ∈ B) =>
    hf.comp (contDiff_id.sub (contDiff_const (c := (β : Plane))))).contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  refine tsum_eq_sum (hB y ?_)
  have htri := norm_add_le (y - x) x
  rw [sub_add_cancel] at htri
  rw [Metric.mem_ball, dist_eq_norm] at hy
  linarith

theorem contDiff_rescale (η : Mollifier) (d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rescale d η) :=
  contDiff_const.mul (η.contDiff.comp (contDiff_const_smul d⁻¹))

theorem rescale_vanishes (η : Mollifier) {d : ℝ} (hd : 0 < d) {x : Plane}
    (hx : d / 8 < ‖x‖) : rescale d η x = 0 := by
  have hh : d⁻¹ • x ∉ Function.support η := by
    intro hm
    have h := η.support_subset hm
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul,
      div_le_iff₀ hd] at h
    linarith
  rw [rescale, Function.notMem_support.mp hh, mul_zero]

private noncomputable def centeredCell (l : ℝ≥0∞) (ha : l.toReal ≠ 0) : Set Plane :=
  (fun x : Plane => WithLp.toLp 2 (fun _ : Fin 2 => l.toReal / 2) + x) ⁻¹'
    ZSpan.fundamentalDomain (latticeBasis l.toReal ha)

private theorem centeredCell_fundamental (l : ℝ≥0∞) (ha : l.toReal ≠ 0) :
    IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))) (centeredCell l ha) volume := by
  let c : Plane := WithLp.toLp 2 (fun _ : Fin 2 => l.toReal / 2)
  exact (ZSpan.isAddFundamentalDomain (latticeBasis l.toReal ha) volume).preimage_of_equiv
    (measurePreserving_add_left volume c).quasiMeasurePreserving Function.bijective_id
    (fun g x => by
      change c + ((g : Plane) + x) = (g : Plane) + (c + x)
      abel)

private theorem cell_ae_centeredCell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l ≠ ⊤) :
    cell l =ᵐ[(volume : Measure Plane)] centeredCell l (ENNReal.toReal_pos hl.ne' hlt).ne' := by
  have ha := ENNReal.toReal_pos hl.ne' hlt
  filter_upwards [ae_all_iff.2 (fun i => KPZ.ae_coord_ne i (-(l.toReal / 2)))] with x hx
  apply propext
  change x ∈ cell l ↔ x ∈ centeredCell l ha.ne'
  rw [KPZ.cell_mem_iff hlt ha]
  simp only [centeredCell, Set.mem_preimage, ZSpan.mem_fundamentalDomain, latticeBasis_repr,
    Set.mem_Ico]
  apply forall_congr'
  intro i
  change |x i| < l.toReal / 2 ↔
    0 ≤ l.toReal⁻¹ * (l.toReal / 2 + x i) ∧ l.toReal⁻¹ * (l.toReal / 2 + x i) < 1
  rw [abs_lt, ← div_eq_inv_mul, le_div_iff₀ ha, div_lt_iff₀ ha, zero_mul, one_mul]
  constructor
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h
    refine ⟨lt_of_le_of_ne (by linarith [h.1]) (Ne.symm (hx i)), ?_⟩
    linarith [h.2]

private theorem periodize_eq_tsum_span {l : ℝ≥0∞} (ha : l.toReal ≠ 0)
    (f : Plane → ℝ) (x : Plane) :
    periodize l f x = ∑' β : Submodule.span ℤ (Set.range (latticeBasis l.toReal ha)),
      f (x - β) := by
  unfold periodize
  let e := Set.equivOfEq (lattice_eq_span l ha)
  exact e.tsum_eq fun β => f (x - (β : Plane))

private theorem periodize_sub_lattice {l : ℝ≥0∞} (ha : l.toReal ≠ 0) (f : Plane → ℝ)
    (x : Plane) (γ : Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))) :
    periodize l f (x - γ) = periodize l f x := by
  simp only [periodize_eq_tsum_span ha]
  simp only [sub_sub]
  exact (Equiv.addLeft γ).tsum_eq (fun β => f (x - (β : Plane)))

private theorem support_sub_left {f : Plane → ℝ} {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) (a : Plane) :
    HasCompactSupport (fun y => f (a - y)) := by
  apply HasCompactSupport.intro' (isCompact_closedBall a R) isClosed_closedBall
  intro y hy
  apply hR
  simpa only [Metric.mem_closedBall, dist_comm y a, dist_eq_norm, not_le] using hy

theorem integrableOn_cell_prod {l : ℝ≥0∞} (hl : 0 < l) {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0)
    (a b : Plane) : IntegrableOn (fun y => periodize l f (a - y) * periodize l f (b - y))
      (cell l) := by
  have hc := (contDiff_periodize hl hf hR).continuous
  have hcont : Continuous fun y => periodize l f (a - y) * periodize l f (b - y) :=
    (hc.comp (continuous_const.sub continuous_id)).mul (hc.comp (continuous_const.sub continuous_id))
  by_cases hlt : l = ⊤
  · rw [hlt, cell_top, periodize_top]
    have hcont' := (hf.continuous.comp (continuous_const.sub continuous_id :
      Continuous fun y : Plane => a - y)).mul (hf.continuous.comp
        (continuous_const.sub continuous_id : Continuous fun y : Plane => b - y))
    exact (hcont'.integrable_of_hasCompactSupport ((support_sub_left hR a).mul_right
      (f' := fun y => f (b - y)))).integrableOn
  · apply (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) l.toReal)).mono_set
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using KPZ.norm_le_of_mem_cell hl hlt x hx

private theorem integral_periodize_mul {l : ℝ≥0∞} (ha : l.toReal ≠ 0)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    {R S : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) {K : Set Plane}
    (hK : ∀ y ∈ K, ‖y‖ ≤ S) (hKm : MeasurableSet K) (a : Plane) :
    ∫ y in K, periodize l f (a - y) * g y =
      ∑' β : lattice l, ∫ y in K, f (a - y - β) * g y := by
  classical
  obtain ⟨B, hB⟩ := periodize_eq_sum_on_ball ha (S := ‖a‖ + S) hR
  have htail (y : Plane) (hy : y ∈ K) (β : lattice l) (hβ : β ∉ B) :
      f (a - y - β) = 0 :=
    hB _ ((norm_sub_le a y).trans (add_le_add_right (hK y hy) _)) β hβ
  rw [tsum_eq_sum (s := B), ← integral_finsetSum]
  · apply setIntegral_congr_fun hKm
    intro y hy
    dsimp only
    rw [periodize, tsum_eq_sum (htail y hy), Finset.sum_mul]
  · intro β _
    apply (Continuous.continuousOn ((hf.comp
      ((continuous_const.sub continuous_id).sub continuous_const)).mul hg)
        |>.integrableOn_compact (isCompact_closedBall (0 : Plane) S)).mono_set
    intro y hy
    simpa only [Metric.mem_closedBall, dist_zero_right] using hK y hy
  · intro β hβ
    calc
      ∫ y in K, f (a - y - (β : Plane)) * g y = ∫ _ : Plane in K, (0 : ℝ) := by
        apply setIntegral_congr_fun hKm
        intro y hy
        dsimp only
        rw [htail y hy β hβ, zero_mul]
      _ = 0 := integral_zero _ _

private theorem integral_unfold_first {l : ℝ≥0∞} (hl : 0 < l) (hlt : l ≠ ⊤)
    {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) (a b : Plane) :
    ∫ y in cell l, periodize l f (a - y) * periodize l f (b - y) =
      ∫ y, f (a - y) * periodize l f (b - y) := by
  let ha := (ENNReal.toReal_pos hl.ne' hlt).ne'
  let H (y : Plane) := f (a - y) * periodize l f (b - y)
  have hc : Continuous (fun y : Plane => periodize l f (b - y)) :=
    (contDiff_periodize hl hf hR).continuous.comp (continuous_const.sub continuous_id)
  have hHcont : Continuous H :=
    (hf.continuous.comp (continuous_const.sub continuous_id)).mul hc
  have hH : Integrable H := hHcont.integrable_of_hasCompactSupport
    ((support_sub_left hR a).mul_right (f' := fun y => periodize l f (b - y)))
  let L := Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))
  let : VAddInvariantMeasure L Plane volume := ⟨fun g _ hs =>
    (measurePreserving_add_left volume (g : Plane)).measure_preimage hs.nullMeasurableSet⟩
  change _ = ∫ y, H y
  rw [integral_periodize_mul ha hf.continuous hc hR (KPZ.norm_le_of_mem_cell hl hlt)
    (KPZ.Maps.measurableSet_cell l),
    (centeredCell_fundamental l ha).integral_eq_tsum'' H hH]
  let e : lattice l ≃ L := Set.equivOfEq (lattice_eq_span l ha)
  rw [← e.tsum_eq (fun β : L => ∫ y in centeredCell l ha, H (β +ᵥ y))]
  refine tsum_congr fun β => ?_
  have hβ : ((e β : Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))) : Plane) = β :=
    rfl
  change _ = ∫ y in centeredCell l ha, H ((e β : _) +ᵥ y)
  rw [← Measure.restrict_congr_set (cell_ae_centeredCell hl hlt)]
  apply setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l)
  intro y _
  change f (a - y - (β : Plane)) * periodize l f (b - y) =
    f (a - ((e β : _) + y)) * periodize l f (b - ((e β : _) + y))
  rw [add_comm ((e β : _) : Plane) y, ← sub_sub, ← sub_sub, periodize_sub_lattice ha, hβ]

private theorem integral_unfold_second {l : ℝ≥0∞} (ha : l.toReal ≠ 0)
    {f : Plane → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) (a b : Plane) :
    ∫ y, f (a - y) * periodize l f (b - y) =
      ∑' β : lattice l, ∫ y, f (a - y) * f (b - y - β) := by
  let K := closedBall a R
  have hK (y : Plane) (hy : y ∈ K) : ‖y‖ ≤ ‖a‖ + R := by
    have := norm_add_le a (y - a)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add_right (by simpa only [K, Metric.mem_closedBall, dist_eq_norm]
      using hy) _)
  have hz (y : Plane) (hy : y ∉ K) : f (a - y) = 0 := by
    exact hR _ (by simpa only [K, Metric.mem_closedBall, dist_comm y a, dist_eq_norm,
      not_le] using hy)
  calc
    _ = ∫ y in K, periodize l f (b - y) * f (a - y) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => mul_eq_zero_of_right _ (hz y hy))]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    _ = ∑' β : lattice l, ∫ y in K, f (b - y - β) * f (a - y) :=
      integral_periodize_mul ha hf (hf.comp (continuous_const.sub continuous_id)) hR hK
        isClosed_closedBall.measurableSet b
    _ = _ := by
      refine tsum_congr fun β => ?_
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => mul_eq_zero_of_right _ (hz y hy))]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

private theorem integral_rescale_prod (η : Mollifier) {d : ℝ} (hd : 0 < d) (a x : Plane) :
    ∫ y, rescale d η (a - y) * rescale d η (a - y - x) = rescale d η.autocorr x := by
  let f (z : Plane) := η z * η (z - d⁻¹ • x)
  let g (u : Plane) := rescale d η u * rescale d η (u - x)
  have he : MeasurePreserving (fun y : Plane => a - y) volume volume :=
    Measure.measurePreserving_sub_left volume a
  have ha : MeasurableEmbedding (fun y : Plane => a - y) :=
    (Homeomorph.subLeft a).measurableEmbedding
  change (∫ y, g (a - y)) = _
  rw [he.integral_comp ha g]
  have hg (u : Plane) : g u = (d ^ 2)⁻¹ * (d ^ 2)⁻¹ * f (d⁻¹ • u) := by
    simp only [f, g, rescale, smul_sub]
    ring
  simp_rw [hg, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR := inv_nonneg.mpr hd.le)]
  rw [finrank_euclideanSpace_fin]
  simp only [rescale, Mollifier.autocorr, convolution_lsmul, neg_sub, smul_eq_mul,
    inv_pow, inv_inv]
  change (d ^ 2)⁻¹ * (d ^ 2)⁻¹ * (d ^ 2 * ∫ z, f z) = (d ^ 2)⁻¹ * ∫ z, f z
  field_simp [hd.ne']

theorem integral_cell_rescale (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 0 < l) (v : ℝ) (a b : Plane) :
    (∫ y in cell l, periodize l (rescale d η) (a - y) *
      periodize l (rescale d η) (b - y)) * v =
      periodize l (pairPotential η d v) (a - b) := by
  by_cases hlt : l = ⊤
  · rw [hlt, cell_top, Measure.restrict_univ, periodize_top, periodize_top, pairPotential]
    have he (y : Plane) : b - y = a - y - (a - b) := by abel
    simp_rw [he, integral_rescale_prod η hd, mul_comm _ v]
  · have ha := (ENNReal.toReal_pos hl.ne' hlt).ne'
    rw [integral_unfold_first hl hlt (contDiff_rescale η d) (fun _ => rescale_vanishes η hd),
      integral_unfold_second ha (contDiff_rescale η d).continuous (fun _ => rescale_vanishes η hd)]
    simp only [periodize, pairPotential, ← tsum_mul_right]
    let L := Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))
    let e : lattice l ≃ L := Set.equivOfEq (lattice_eq_span l ha)
    let neg : lattice l ≃ lattice l := e.trans ((Equiv.neg L).trans e.symm)
    conv_rhs => rw [← neg.tsum_eq]
    refine tsum_congr fun β => ?_
    have hn : ((neg β : lattice l) : Plane) = -(β : Plane) := rfl
    rw [hn, sub_neg_eq_add]
    have he (y : Plane) : b - y - (β : Plane) = a - y - (a - b + (β : Plane)) := by abel
    simp_rw [he, integral_rescale_prod η hd, mul_comm _ v]

end KPZ.Foundations.Profile
