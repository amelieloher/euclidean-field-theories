module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.Mollifier

/-! # Covariance order for periodic and planar path profiles

The common diagonal and entrywise order are the two properties used in
the interpolation in the proof of Lemma 10.1.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.PeriodicComparison

private theorem pairPotential_le_periodize (η : Mollifier) {l : ℝ≥0∞}
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤) (x : Plane) :
    pairPotential η d v x ≤ periodize l (pairPotential η d v) x := by
  classical
  have hl' : l.toReal ≠ 0 := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  obtain ⟨B, hB⟩ := Foundations.Profile.periodize_eq_sum_on_ball hl' (S := ‖x‖)
    (f := pairPotential η d v) (R := d / 4) (fun z hz => by
      rw [pairPotential, resolvent_rescale_autocorr_vanishes η hd hz, mul_zero])
  let z : lattice l := ⟨0, zero_mem_lattice l⟩
  have hnonneg (b : lattice l) : 0 ≤ pairPotential η d v (x - b) :=
    mul_nonneg hv (resolvent_rescale_autocorr_nonneg η _)
  rw [periodize, tsum_eq_sum (hB x le_rfl)]
  by_cases hz : z ∈ B
  · have hp := Finset.single_le_sum (f := fun b : lattice l => pairPotential η d v (x - b))
      (fun i _ => hnonneg i) hz
    simpa only [z, sub_zero] using hp
  · have hzero := hB x le_rfl z hz
    simp only [z, sub_zero] at hzero
    rw [hzero]
    exact Finset.sum_nonneg fun i _ => hnonneg i

public theorem planar_inner_profile_le_periodic (η : Mollifier) {l : ℝ≥0∞}
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJf : volume J < ⊤) (X Y : Path) :
    ⟪pathProfile η d v ⊤ J X, pathProfile η d v ⊤ J Y⟫_ℝ ≤
      ⟪pathProfile η d v l J X, pathProfile η d v l J Y⟫_ℝ := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : IsFiniteMeasure (volume.restrict J) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hi {k : ℝ≥0∞} (hk : 0 < k) (hdk : ENNReal.ofReal d ≤ k) :
      IntegrableOn (fun r => periodize k (pairPotential η d v) (X r - Y r)) J := by
    have hc := (moments_continuous_periodized_pairPotential (v := v) η hd hk).comp
      (X.continuous.sub Y.continuous)
    refine (integrable_const (pairPotential η d v 0)).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ fun r => by
      obtain ⟨hn, hb⟩ := moments_periodized_pairPotential_bounds η hd hv hk hdk (X r - Y r)
      rw [Real.norm_of_nonneg hn]
      exact hb
  rw [Foundations.Profile.inner_profile η hd hv ENNReal.zero_lt_top hJ hJf hJ hJf,
    Foundations.Profile.inner_profile η hd hv hl hJ hJf hJ hJf, Set.inter_self]
  refine integral_mono (hi ENNReal.zero_lt_top le_top) (hi hl hdl) fun r => ?_
  rw [periodize_top]
  exact pairPotential_le_periodize η hd hv hl hlt _

public theorem pathProfile_norm_sq_eq (η : Mollifier) {l : ℝ≥0∞}
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJf : volume J < ⊤) (X : Path) :
    ‖pathProfile η d v l J X‖ ^ 2 = (volume J).toReal * pairPotential η d v 0 := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  rw [← real_inner_self_eq_norm_sq,
    Foundations.Profile.inner_profile η hd hv hl hJ hJf hJ hJf, Set.inter_self]
  simp only [sub_self, periodize_pairPotential_zero η v hd hdl, integral_const, smul_eq_mul,
    measureReal_def, Measure.restrict_apply_univ]

end KPZ.PeriodicComparison
