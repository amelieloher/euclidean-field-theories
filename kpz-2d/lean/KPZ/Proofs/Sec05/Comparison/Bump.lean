module

public import KPZ.Statements.Sec05.Comparison
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Common.CellDecomposition

/-!
# Localized tests from a smooth averaging kernel

Averaging over the centers of scaled translates of a bump gives the same
scale budget as the mesh of the paper's argument.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace KPZ.Comparison

private noncomputable def baseBump : ContDiffBump (0 : Plane) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def scaledBump (r : ℝ) (x : Plane) : ℝ :=
  baseBump (r⁻¹ • x)

/-- A periodized translate kernel of width r. -/
public noncomputable def localBump (l : ℝ≥0∞) (r : ℝ) : Plane → ℝ :=
  periodize l (scaledBump r)

private theorem scaledBump_support {r : ℝ} (hr : 0 < r) {x : Plane} (hx : r ≤ ‖x‖) :
    scaledBump r x = 0 := by
  apply baseBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
  change 1 ≤ ‖x‖ / r
  exact one_le_div₀ hr |>.2 hx

private theorem scaledBump_smooth (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledBump r) :=
  baseBump.contDiff.comp (contDiff_const_smul _)

public theorem localBump_smooth {l : ℝ≥0∞} (hl : 0 < l) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (localBump l r) :=
  Foundations.Profile.contDiff_periodize hl (scaledBump_smooth _) fun _ hx =>
    scaledBump_support hr hx.le

public theorem localBump_periodic (l : ℝ≥0∞) (r : ℝ) (x : Plane) {β : Plane}
    (hβ : β ∈ lattice l) : localBump l r (x + β) = localBump l r x :=
  WeightAux.periodize_add_lattice l _ x hβ

public theorem localBump_lift {l : ℝ≥0∞} {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : localBump l r x ≠ 0) : ∃ β ∈ lattice l, ‖x - β‖ < r := by
  by_contra! h
  have H (β : lattice l) : scaledBump r (x - β) = 0 := scaledBump_support hr (h β β.2)
  exact hx (by simp only [localBump, periodize, H, tsum_zero])

private theorem localBump_eq_on_short {l : ℝ≥0∞} {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : ‖x‖ + r < l.toReal) : localBump l r x = scaledBump r x :=
  ContactSquare.periodize_eq_of_short_support (fun _ hz => scaledBump_support hr hz.le) hx

public theorem localBump_range {l : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (hrl : 2 * r < l.toReal) (x : Plane) :
    0 ≤ localBump l r x ∧ localBump l r x ≤ 1 := by
  refine ⟨tsum_nonneg fun _ => baseBump.nonneg, ?_⟩
  by_cases hx : localBump l r x = 0
  · rw [hx]
    exact zero_le_one
  obtain ⟨β, hβ, hb⟩ := localBump_lift hr hx
  have he := localBump_periodic l r x (WeightAux.neg_mem_lattice hβ)
  rw [← sub_eq_add_neg, localBump_eq_on_short hr (by linarith)] at he
  rw [← he]
  exact baseBump.le_one

private theorem baseBump_derivativeBound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Plane, ‖fderiv ℝ (baseBump : Plane → ℝ) x‖ ≤ B := by
  have hC := (baseBump.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · exact (hB _ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · have he : (baseBump : Plane → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds (lt_of_not_ge hx))] with y hy
      exact baseBump.zero_of_le_dist (by change 1 ≤ dist y 0; rw [dist_zero_right]; exact hy.le)
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _

private theorem scaledBump_derivative {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (h : ∀ x : Plane, ‖fderiv ℝ (baseBump : Plane → ℝ) x‖ ≤ B) (x : Plane) :
    ‖fderiv ℝ (scaledBump r) x‖ ≤ B / r := by
  let L : Plane →L[ℝ] Plane := r⁻¹ • ContinuousLinearMap.id ℝ Plane
  have hbase := ((baseBump.contDiff (n := 1)).differentiable one_ne_zero (L x)).hasFDerivAt
  have hder := (hbase.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ (scaledBump r) x = _ at hder
  rw [hder]
  calc
    _ ≤ ‖fderiv ℝ (baseBump : Plane → ℝ) (L x)‖ * ‖L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * r⁻¹ := by
      have hL : ‖L‖ ≤ r⁻¹ := by
        dsimp only [L]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
      exact mul_le_mul (h _) hL (norm_nonneg _) hB
    _ = _ := (div_eq_mul_inv _ _).symm

/-- Derivatives of the local bump retain the planar inverse-width bound. -/
public theorem localBump_derivativeBound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℝ≥0∞} {r : ℝ}, 0 < r → 4 * r < l.toReal →
      ∀ x, ‖fderiv ℝ (localBump l r) x‖ ≤ B / r := by
  obtain ⟨B,hB,h⟩ := baseBump_derivativeBound
  refine ⟨B,hB,?_⟩
  intro l r hr hrl x
  by_cases hx : torusNorm l x < 2 * r
  · obtain ⟨β, hβ, hb⟩ := (infDist_lt_iff ⟨0, WeightAux.zero_mem_lattice l⟩).mp hx
    rw [dist_eq_norm] at hb
    let y := x - β
    have hy : ‖y‖ + r < l.toReal := by dsimp [y]; linarith
    have he : localBump l r =ᶠ[𝓝 y] scaledBump r := by
      filter_upwards [(continuous_norm.add continuous_const).continuousAt.eventually (Iio_mem_nhds hy)]
        with z hz
      exact localBump_eq_on_short hr hz
    have ht : (fun z => localBump l r (z + β)) = localBump l r :=
      funext fun z => localBump_periodic l r z hβ
    have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := localBump l r) β (x := y)
    rw [ht, sub_add_cancel] at hd
    rw [← hd, he.fderiv_eq]
    exact scaledBump_derivative hr hB h y
  · have hfar : r < torusNorm l x := (lt_two_mul_self hr).trans_le (le_of_not_gt hx)
    have he : localBump l r =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(continuous_infDist_pt (s := lattice l)).continuousAt.eventually (Ioi_mem_nhds hfar)]
        with z hz
      exact ContactSquare.periodize_vanishes_of_torusNorm
        (fun _ ht => scaledBump_support hr ht.le) hz
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity

/-- The factor relating the mass of the local bump to the square of its width. -/
public noncomputable def bumpMass : ℝ := ∫ x : Plane, scaledBump 1 x

public theorem bumpMass_pos : 0 < bumpMass := by
  unfold bumpMass
  simp only [scaledBump, inv_one, one_smul]
  exact baseBump.integral_pos

private theorem lintegral_scaledBump {r : ℝ} (hr : 0 < r) :
    (∫⁻ y : Plane, ENNReal.ofReal (scaledBump r y)) = ENNReal.ofReal (r ^ 2 * bumpMass) := by
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hmass : (∫ y : Plane, scaledBump r y) = r ^ 2 * bumpMass := by
    unfold scaledBump bumpMass
    simp only [scaledBump, inv_one, one_smul]
    rw [Measure.integral_comp_smul volume (baseBump : Plane → ℝ) r⁻¹, hdim, inv_pow, inv_inv,
      abs_of_nonneg (sq_nonneg r), smul_eq_mul]
  have hi (y : Plane) : 0 ≤ scaledBump r y := baseBump.nonneg
  have hi' : Integrable (scaledBump r) volume := by
    apply (scaledBump_smooth r).continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) r)
    intro x hx
    by_contra! h
    exact hx (scaledBump_support hr (lt_of_not_ge (fun hn => h (mem_closedBall_zero_iff.mpr hn))).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hi), hmass]

/-- Every translate has mass r² times the planar normalization. -/
public theorem localBump_lintegral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r : ℝ} (hr : 0 < r) (x : Plane) :
    (∫⁻ y in cell l, ENNReal.ofReal (localBump l r (x - y))) =
      ENNReal.ofReal (r ^ 2 * bumpMass) := by
  have hL := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  let f := scaledBump r
  have hf : Measurable f := (scaledBump_smooth r).continuous.measurable
  have hs (z : Plane) : Summable (fun β : lattice l => f (z - β)) := by
    obtain ⟨B,hB⟩ := Foundations.Profile.periodize_eq_sum_on_ball hL (S := ‖z‖)
      (fun y hy => scaledBump_support hr (le_of_lt (b := ‖y‖) hy))
    exact summable_of_ne_finset_zero fun β hb => hB z le_rfl β hb
  calc
    _ = ∫⁻ y in cell l, ∑' β : lattice l, ENNReal.ofReal (f (x - (y + β))) := by
      apply lintegral_congr
      intro y
      unfold localBump periodize
      rw [ENNReal.ofReal_tsum_of_nonneg (f := fun β : lattice l => f ((x-y) - β)) (fun _ => baseBump.nonneg) (hs _)]
      apply tsum_congr
      intro β
      congr 2
      abel
    _ = ∫⁻ y, ENNReal.ofReal (f (x - y)) :=
      KPZ.lintegral_cell_tsum_translate hl (hf.comp (measurable_const.sub
        measurable_id)).ennreal_ofReal
    _ = _ := by
      let F : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (f z)
      have hm : Measurable F := hf.ennreal_ofReal
      have h := (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      change (∫⁻ y, F (x + -y)) = _
      have he := h.lintegral_comp hm
      simp only [Function.comp_def] at he
      rw [he]
      exact lintegral_scaledBump hr

end KPZ.Comparison
