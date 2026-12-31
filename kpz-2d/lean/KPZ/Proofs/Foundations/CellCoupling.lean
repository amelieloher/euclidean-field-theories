module

public import KPZ.Statements.Foundations.CellCoupling
import KPZ.Proofs.Foundations.Maps.RegularStability
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Coupling the plane and torus noises

As in Section 10.2, the torus noise evaluates the planar noise on
tests extended by zero from the centered cell. On paths confined to the disk
of radius `l/4`, the path profiles agree under this extension.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private abbrev slab (l : ℝ≥0∞) : Set (ℝ × Plane) := univ ×ˢ cell l

private theorem slab_measurable (l : ℝ≥0∞) : MeasurableSet (slab l) :=
  MeasurableSet.univ.prod (KPZ.Maps.measurableSet_cell l)

private theorem slab_restrict (l : ℝ≥0∞) :
    (spaceTimeMeasure ⊤).restrict (slab l) = spaceTimeMeasure l := by
  simp [spaceTimeMeasure, cell_top]

private theorem extend_memLp {l : ℝ≥0∞} (f : NoiseSpace l) :
    MemLp ((slab l).indicator (⇑f)) 2 (spaceTimeMeasure ⊤) := by
  rw [memLp_indicator_iff_restrict (slab_measurable l), slab_restrict]
  exact Lp.memLp f

private def extendTest {l : ℝ≥0∞} (f : NoiseSpace l) : NoiseSpace ⊤ :=
  (extend_memLp f).toLp _

private theorem extendTest_ae {l : ℝ≥0∞} (f : NoiseSpace l) :
    ⇑(extendTest f) =ᵐ[spaceTimeMeasure ⊤] (slab l).indicator (⇑f) :=
  (extend_memLp f).coeFn_toLp

private theorem indicator_congr {l : ℝ≥0∞} {f g : ℝ × Plane → ℝ}
    (h : f =ᵐ[spaceTimeMeasure l] g) :
    (slab l).indicator f =ᵐ[spaceTimeMeasure ⊤] (slab l).indicator g :=
  (ae_eq_restrict_iff_indicator_ae_eq (slab_measurable l)).mp (slab_restrict l ▸ h)

private def extendIsometry (l : ℝ≥0∞) : NoiseSpace l →ₗᵢ[ℝ] NoiseSpace ⊤ where
  toFun := extendTest
  map_add' f g := by
    apply Lp.ext
    filter_upwards [extendTest_ae (f + g), indicator_congr (Lp.coeFn_add f g),
      extendTest_ae f, extendTest_ae g, Lp.coeFn_add (extendTest f) (extendTest g)] with p ha hb hf hg hc
    rw [ha, hb, hc, Pi.add_apply, hf, hg]
    change (slab l).indicator (fun q => f q + g q) p =
      (slab l).indicator (⇑f) p + (slab l).indicator (⇑g) p
    rw [Set.indicator_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [extendTest_ae (c • f), indicator_congr (Lp.coeFn_smul c f),
      extendTest_ae f, Lp.coeFn_smul c (extendTest f)] with p ha hb hf hc
    change extendTest (c • f) p = (c • extendTest f : NoiseSpace ⊤) p
    rw [ha, hb, hc, Pi.smul_apply, hf]
    by_cases hp : p ∈ slab l
    · simp only [Set.indicator_of_mem hp, Pi.smul_apply]
    · simp only [Set.indicator_of_notMem hp, smul_zero]
  norm_map' f := by
    change ‖extendTest f‖ = ‖f‖
    simp only [Lp.norm_def, eLpNorm_congr_ae (extendTest_ae f),
      eLpNorm_indicator_eq_eLpNorm_restrict (slab_measurable l), slab_restrict]

private theorem coord_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem cell_coords {l : ℝ≥0∞} (hl : 0 < l.toReal) (hlt : l ≠ ⊤) {z : Plane} :
    z ∈ cell l ↔ ∀ i, |z i| < l.toReal / 2 := by
  change (∀ i, ENNReal.ofReal (2 * |z i|) < l) ↔ _
  rw [← ENNReal.ofReal_toReal hlt]
  simp only [ENNReal.toReal_ofReal hl.le]
  refine forall_congr' fun i => ?_
  rw [ENNReal.ofReal_lt_ofReal_iff hl]
  constructor <;> intro h <;> linarith

private theorem rescale_off_cell {l : ℝ≥0∞} (hl : 0 < l.toReal) (hlt : l ≠ ⊤)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hdl : d ≤ l.toReal)
    {x z : Plane} (hx : ‖x‖ ≤ l.toReal / 4) (hz : z ∉ cell l) :
    rescale d η (x - z) = 0 := by
  classical
  rw [cell_coords hl hlt, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  apply Profile.rescale_vanishes η hd
  have ha := abs_sub_le (z i) (x i) 0
  rw [sub_zero, sub_zero, abs_sub_comm (z i) (x i)] at ha
  have hb := coord_le_norm (x - z) i
  change |x i - z i| ≤ ‖x - z‖ at hb
  linarith [not_lt.mp hi, coord_le_norm x i]

private theorem periodize_on_cell {l : ℝ≥0∞} (hl : 0 < l.toReal) (hlt : l ≠ ⊤)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hdl : d ≤ l.toReal)
    {x z : Plane} (hx : ‖x‖ ≤ l.toReal / 4) (hz : z ∈ cell l) :
    periodize l (rescale d η) (x - z) = rescale d η (x - z) := by
  classical
  let β₀ : lattice l := ⟨0, zero_mem_lattice l⟩
  unfold periodize
  rw [tsum_eq_single β₀]
  · change rescale d η (x - z - 0) = rescale d η (x - z)
    rw [sub_zero]
  · rintro ⟨β, ⟨m, rfl⟩⟩ hβ
    have hm : ∃ i, m i ≠ 0 := by
      by_contra! h
      apply hβ
      apply Subtype.ext
      ext i
      change l.toReal * (m i : ℝ) = 0
      simp only [h i, Int.cast_zero, mul_zero]
    obtain ⟨i, hi⟩ := hm
    let b : Plane := l.toReal • WithLp.toLp 2 (fun j => (m j : ℝ))
    change rescale d η (x - z - b) = 0
    apply Profile.rescale_vanishes η hd
    have hm' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    have hb : l.toReal ≤ |b i| := by
      change l.toReal ≤ |l.toReal * (m i : ℝ)|
      rw [abs_mul, abs_of_pos hl]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm' hl.le
    have ha := abs_sub_le (b i) (x i - z i) 0
    rw [sub_zero, sub_zero, abs_sub_comm (b i) (x i - z i)] at ha
    have hc := coord_le_norm (x - z - b) i
    change |x i - z i - b i| ≤ ‖x - z - b‖ at hc
    linarith [abs_sub (x i) (z i), coord_le_norm x i, (cell_coords hl hlt).mp hz i]

private theorem profiles_match {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : d ≤ l.toReal)
    {J : Set ℝ} (hJ : MeasurableSet J) (hfin : volume J < ⊤)
    {X : Path} (hX : ∀ r ∈ J, X r ∈ Metric.closedBall (0 : Plane) (l.toReal / 4)) :
    extendIsometry l (pathProfile η d v l J X) = pathProfile η d v ⊤ J X := by
  classical
  have hl' := ENNReal.toReal_pos hl.ne' hlt.ne
  have hprofile :
      (slab l).indicator (pathProfileFun η d v l J X) = pathProfileFun η d v ⊤ J X := by
    funext p
    obtain ⟨r, z⟩ := p
    have hz : (r, z) ∈ slab l ↔ z ∈ cell l := by simp
    by_cases hr : r ∈ J
    · have hx : ‖X r‖ ≤ l.toReal / 4 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hX r hr
      by_cases hc : z ∈ cell l
      · simp only [Set.indicator_of_mem (hz.mpr hc), pathProfileFun, periodize_top,
          periodize_on_cell hl' hlt.ne η hd hdl hx hc]
      · simp only [Set.indicator_of_notMem (mt hz.mp hc), pathProfileFun, periodize_top,
          rescale_off_cell hl' hlt.ne η hd hdl hx hc, mul_zero]
    · by_cases hc : z ∈ cell l
      · simp only [Set.indicator_of_mem (hz.mpr hc), pathProfileFun,
          Set.indicator_of_notMem hr, mul_zero, zero_mul]
      · simp only [Set.indicator_of_notMem (mt hz.mp hc), pathProfileFun,
          Set.indicator_of_notMem hr, mul_zero, zero_mul]
  apply Lp.ext
  exact (extendTest_ae _).trans
    ((indicator_congr (Profile.ae_profile_eq η hd hv hl hJ hfin X)).trans
      ((Filter.EventuallyEq.of_eq hprofile).trans
        (Profile.ae_profile_eq η hd hv (by simp : (0 : ℝ≥0∞) < ⊤) hJ hfin X).symm))

/-- The two coupled noises give the same mass to paths confined to the central disk. -/
public theorem cellCoupling : CellCoupling.Stmt := by
  classical
  intro η l hl hlt
  obtain ⟨Ω, m, P, ξ, hP, hξ⟩ := whiteNoiseExists ⊤ (by simp)
  let _ : MeasurableSpace Ω := m
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨ζ, hζ, _⟩ := regularVersion ⊤ Ω P ξ hξ
  let U := extendIsometry l
  let ζl : NoiseSpace l → Ω → ℝ := fun f => ζ (U f)
  refine ⟨Ω, m, P, ζl, ζ, hP, (regularStability ⊤ Ω P ζ hζ).1 l U, hζ, ?_⟩
  intro d v hd hv hdl s t _ I hI x y
  have hIm : MeasurableSet I := by
    obtain ⟨K, hK, rfl⟩ := hI
    exact MeasurableSet.sUnion K.finite_toSet.countable (fun J hJ => (hK J hJ).1.measurableSet)
  have hfin : volume (I ∩ Icc s t) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only [restrictedMass]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro X
  by_cases hX : X ∈ {Y : Path | ∀ r ∈ I ∩ Icc s t, Y r ∈ Metric.closedBall (0 : Plane) (l.toReal / 4)}
  · have he := profiles_match hl hlt η hd hv ((ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hdl)
      (hIm.inter measurableSet_Icc) hfin hX
    simp only [Set.indicator_of_mem hX, weight, ζl, U, he]
  · simp only [Set.indicator_of_notMem hX]

end KPZ.Foundations
