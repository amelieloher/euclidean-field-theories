module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.ZeroSourceForm.Grid
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The second-order midpoint estimate for a function supported in a unit ball
(paper line 3423). -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ZeroSourceForm

private theorem taylor_bound {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t, ‖iteratedFDeriv ℝ 2 f t‖ ≤ M) (c y : Space) :
    ‖f y - f c - fderiv ℝ f c (y - c)‖ ≤ M * ‖y - c‖ ^ 2 := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc := hf.differentiable (by norm_num)
  have hL (u : Space) : ‖fderiv ℝ f u - fderiv ℝ f c‖ ≤ M * ‖u - c‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => ?_)
      (Set.mem_univ c) (Set.mem_univ u)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb z
  let G : Space → ℝ := fun z => f z - f c - fderiv ℝ f c (z - c)
  have hG (z : Space) : HasFDerivAt G (fderiv ℝ f z - fderiv ℝ f c) z := by
    have h := (fderiv ℝ f c).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
    have hh := ((hc z).hasFDerivAt.sub_const (f c)).sub h
    simp only [ContinuousLinearMap.comp_id] at hh
    convert hh using 1
    rfl
  have hh : ‖G y - G c‖ ≤ (M * ‖y - c‖) * ‖y - c‖ := by
    refine (convex_closedBall c ‖y - c‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hG z).differentiableAt) (fun z hz => ?_) ?_ ?_
    · rw [(hG z).fderiv]
      exact (hL z).trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hM)
    · exact Metric.mem_closedBall_self (norm_nonneg _)
    · simp [Metric.mem_closedBall, dist_eq_norm]
  simpa [G, pow_two, mul_assoc] using hh

private theorem symmetric_bound {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t, ‖iteratedFDeriv ℝ 2 f t‖ ≤ M) (c y : Space) :
    ‖f c - (f y + f (c + (c - y))) / 2‖ ≤ M * ‖y - c‖ ^ 2 := by
  have h1 := taylor_bound hf hM hb c y
  have h2 := taylor_bound hf hM hb c (c + (c - y))
  have hr : c + (c - y) - c = -(y - c) := by abel
  rw [hr, map_neg, norm_neg] at h2
  rw [Real.norm_eq_abs] at h1 h2 ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).2, (abs_le.mp h2).2],
    by linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]⟩

private theorem finite_near {R : ℝ} (hR : 0 < R) (b : Space) :
    {x : Site | ‖scaledSite R x - b‖ ≤ 3}.Finite := by
  let L : ℤ := ⌈R * (3 + ‖b‖)⌉
  refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-L) L)).subset ?_
  intro x hx k
  have hx' : ‖scaledSite R x‖ ≤ 3 + ‖b‖ := calc
    _ = ‖(scaledSite R x - b) + b‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hx _)
  have hc := (PiLp.norm_apply_le (scaledSite R x) k).trans hx'
  change ‖R⁻¹ * (x k : ℝ)‖ ≤ _ at hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)] at hc
  have h : |(x k : ℝ)| ≤ R * (3 + ‖b‖) := by rwa [inv_mul_le_iff₀ hR] at hc
  have h' := abs_le.mp (h.trans (Int.le_ceil (R * (3 + ‖b‖))))
  exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

private theorem local_midpoint {R : ℝ} (hR : 0 < R) {f : Space → ℝ}
    (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t, ‖iteratedFDeriv ℝ 2 f t‖ ≤ M) (x : Site) :
    ‖R ^ (-3 : ℝ) * f (scaledSite R x) - ∫ y in gridCell R x, f y‖ ≤
      (M * (2 / R)^2) * R ^ (-3 : ℝ) := by
  let c := scaledSite R x
  let S := gridCell R x
  have hv : volume S = ENNReal.ofReal (R ^ (-3 : ℝ)) := gridCell_volume hR x
  have hvr : (volume : Measure Space).real S = R ^ (-3 : ℝ) := by
    rw [Measure.real, hv, ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hS : S ⊆ Metric.closedBall c (2 / R) := fun y hy => by
    simpa [Metric.mem_closedBall, dist_eq_norm] using gridCell_dist hR x hy
  have hi {g : Space → ℝ} (hg : Continuous g) : IntegrableOn g S :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hS
  have hfi := hi hf.continuous
  have hfr : IntegrableOn (fun y => f (c + (c - y))) S := hi (by fun_prop)
  have hconst : IntegrableOn (fun _ : Space => f c) S := hi continuous_const
  have hsym : (∫ y in S, f (c + (c - y))) = ∫ y in S, f y :=
    gridCell_integral_reflect R x f
  have he : (∫ y in S, f c - (f y + f (c + (c - y))) / 2) =
      R ^ (-3 : ℝ) * f c - ∫ y in S, f y := by
    have hsum : IntegrableOn (fun y => (f y + f (c + (c - y))) / 2) S := (hfi.add hfr).div_const 2
    rw [integral_sub hconst hsum, integral_div, integral_add hfi hfr, hsym,
      integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, ← Measure.real_def, hvr]
    ring
  rw [← he]
  have hvfin : volume S < ⊤ := by rw [hv]; exact ENNReal.ofReal_lt_top
  rw [← hvr]
  refine norm_setIntegral_le_of_norm_le_const hvfin fun y hy => ?_
  exact (symmetric_bound hf hM hb c y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (gridCell_dist hR x hy) 2) hM)

/-- For a function supported in any unit ball the uniform second derivative bound
gives the second-order midpoint rule on the entire scaled lattice. -/
theorem midpoint_bound {R : ℝ} (hR : 1 ≤ R) {f : Space → ℝ} (b : Space)
    (hf : ContDiff ℝ 2 f) (hs : ∀ y, 1 < ‖y - b‖ → f y = 0)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) :
    ‖R ^ (-3 : ℝ) * ∑' x : Site, f (scaledSite R x) - ∫ y, f y‖ ≤
      (4 * M * (volume : Measure Space).real (Metric.closedBall 0 5)) * R ^ (-2 : ℝ) := by
  classical
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let s := (finite_near hR0 b).toFinset
  let U := ⋃ x ∈ s, gridCell R x
  have hb2 : 2 / R ≤ 2 := (div_le_iff₀ hR0).mpr (by linarith)
  have hmem (x : Site) : x ∈ s ↔ ‖scaledSite R x - b‖ ≤ 3 := Set.Finite.mem_toFinset _
  have hx0 (x : Site) (hx : x ∉ s) : f (scaledSite R x) = 0 :=
    hs _ (by have := not_le.mp (fun h => hx ((hmem x).mpr h)); linarith)
  have hU : U ⊆ Metric.closedBall b 5 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := gridCell_dist hR0 x hy
    have h2 := (hmem x).mp hx
    calc
      ‖y - b‖ = ‖(y - scaledSite R x) + (scaledSite R x - b)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hz (y : Space) (hy : y ∉ U) : f y = 0 := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (show y ∈ ⋃ x : Site, gridCell R x by rw [gridCell_cover hR0]; trivial)
    have hxs : x ∉ s := fun hs => hy (Set.mem_iUnion₂.mpr ⟨x, hs, hx⟩)
    have h1 := not_le.mp (fun h => hxs ((hmem x).mpr h))
    have h2 := gridCell_dist hR0 x hx
    refine hs y ?_
    have ht : ‖scaledSite R x - b‖ ≤ ‖y - scaledSite R x‖ + ‖y - b‖ := by
      calc
        _ = ‖(scaledSite R x - y) + (y - b)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := by rw [norm_sub_rev y (scaledSite R x)]; exact norm_add_le _ _
    linarith
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall b 1) fun y hy => by
      by_contra hn
      exact hy (hs y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn))
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hdis : Set.PairwiseDisjoint (↑s : Set Site) (gridCell R) :=
    fun _ _ _ _ h => gridCell_disjoint hR0 h
  have hmeasure : (volume : Measure Space) U =
      ∑ x ∈ s, ENNReal.ofReal (R ^ (-3 : ℝ)) := by
    rw [measure_biUnion_finset hdis (fun x _ => gridCell_measurable R x)]
    exact sum_congr rfl fun x _ => gridCell_volume hR0 x
  have hvol : ∑ x ∈ s, R ^ (-3 : ℝ) ≤ (volume : Measure Space).real (Metric.closedBall 0 5) := by
    have h := measure_mono hU (μ := (volume : Measure Space))
    rw [hmeasure, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg hR0.le _),
      Measure.addHaar_closedBall_center (volume : Measure Space) b] at h
    have ht := ENNReal.toReal_mono (measure_closedBall_lt_top (μ := (volume : Measure Space)) (x := 0) (r := 5)).ne h
    rwa [ENNReal.toReal_ofReal (sum_nonneg fun _ _ => Real.rpow_nonneg hR0.le _)] at ht
  have hi : ∫ y, f y = ∑ x ∈ s, ∫ y in gridCell R x, f y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_biUnion_finset s
      (fun x _ => gridCell_measurable R x) hdis (fun _ _ => hfi.integrableOn)]
  rw [tsum_eq_sum hx0, hi, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ s, ‖R ^ (-3 : ℝ) * f (scaledSite R x) - ∫ y in gridCell R x, f y‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, (M * (2 / R)^2) * R ^ (-3 : ℝ) :=
      sum_le_sum fun x _ => local_midpoint hR0 hf hM hb x
    _ = (M * (2 / R)^2) * ∑ x ∈ s, R ^ (-3 : ℝ) := by rw [mul_sum]
    _ ≤ (M * (2 / R)^2) * (volume : Measure Space).real (Metric.closedBall 0 5) :=
      mul_le_mul_of_nonneg_left hvol (mul_nonneg hM (sq_nonneg _))
    _ = _ := by rw [Real.rpow_neg hR0.le, Real.rpow_ofNat]; ring

end Phi44Eps.Proofs.ZeroSourceForm
