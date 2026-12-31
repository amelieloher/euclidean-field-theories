module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.MeanValue
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Common.Cell

/-!
# Variance bounds for the difference between two path profiles

The variance of the difference of the Wiener integrals in Section 8.2
is bounded by the time integral of the squared separation of their paths.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

private theorem mollifier_lipschitz (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : Plane,
      ‖periodize l (rescale d η) x - periodize l (rescale d η) y‖ ≤ B * ‖x - y‖ := by
  let f := periodize l (rescale d η)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := Profile.contDiff_periodize hl (Profile.contDiff_rescale η d)
    (fun _ => Profile.rescale_vanishes η hd)
  have hfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Plane) l.toReal).image hfc).isBounded.exists_norm_le
  have hb (x : Plane) : ‖fderiv ℝ f x‖ ≤ B := by
    have hx : torusRep l x ∈ closedBall (0 : Plane) l.toReal :=
      mem_closedBall_zero_iff.mpr (Tools.norm_torusRep_le hl hlt x)
    have hshift : (fun y => f (y + (torusRep l x - x))) = f :=
      funext fun y => WeightAux.periodize_add_lattice l (rescale d η) y (WeightAux.torusRep_sub_mem l x)
    have hder := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (torusRep l x - x)
    rw [hshift, add_sub_cancel] at hder
    rw [hder]
    exact hB _ (mem_image_of_mem _ hx)
  refine ⟨B, (norm_nonneg _).trans (hb 0), fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => hb z) convex_univ (mem_univ y) (mem_univ x)

/-- Difference of two tests in the noise Hilbert space, with a constant uniform in the paths. -/
public theorem flowWeak_profile_diff_bound (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s t : ℝ) (X Y : Path),
      ‖pathProfile η d v l (Icc s t) X - pathProfile η d v l (Icc s t) Y‖ ^ 2 ≤
        B * ∫ q in Icc s t, ‖X q - Y q‖ ^ 2 := by
  obtain ⟨M, hM, hLip⟩ := mollifier_lipschitz η hd hl hlt
  let μ : Measure Plane := volume.restrict (cell l)
  have hfin : volume (cell l) < ⊤ := (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt
    measure_closedBall_lt_top
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hfin⟩
  refine ⟨v * M ^ 2 * μ.real univ, by positivity, fun s t X Y => ?_⟩
  let I := Icc s t
  let A := pathProfile η d v l I X
  let D := pathProfile η d v l I X - pathProfile η d v l I Y
  let g (p : ℝ × Plane) :=
    (pathProfileFun η d v l I X p - pathProfileFun η d v l I Y p) ^ 2
  have hae : (fun p => ⟪D p, D p⟫_ℝ) =ᵐ[spaceTimeMeasure l] g := by
    filter_upwards [Lp.coeFn_sub A (pathProfile η d v l I Y),
      Profile.ae_profile_eq η hd hv hl (I := I) measurableSet_Icc isCompact_Icc.measure_lt_top X,
      Profile.ae_profile_eq η hd hv hl (I := I) measurableSet_Icc isCompact_Icc.measure_lt_top Y] with p hD hX hY
    simp only [D, A, hD, Pi.sub_apply, hX, hY, g, RCLike.inner_apply, conj_trivial, pow_two]
  have hg := (L2.integrable_inner D D).congr hae
  rw [KPZ.spaceTimeMeasure_eq] at hg
  change ‖D‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hae, KPZ.spaceTimeMeasure_eq,
    integral_prod g hg]
  let F (q : ℝ) := I.indicator (fun q => v * M ^ 2 * ‖X q - Y q‖ ^ 2) q
  have hg_bound (q : ℝ) (z : Plane) : g (q, z) ≤ F q := by
    by_cases hq : q ∈ I
    · simp only [g, pathProfileFun, indicator_of_mem hq, Pi.one_apply, one_pow, mul_one, F, ← mul_sub,
        mul_pow, Real.sq_sqrt hv]
      rw [mul_assoc v]
      apply mul_le_mul_of_nonneg_left _ hv
      have h := hLip (X q - z) (Y q - z)
      rw [sub_sub_sub_cancel_right] at h
      rw [Real.norm_eq_abs] at h
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs, mul_pow] using hs
    · simp only [g, pathProfileFun, indicator_of_notMem hq, mul_zero, zero_mul,
        sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), F, le_rfl]
  have hFi : Integrable F := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact ContinuousOn.integrableOn_compact isCompact_Icc
      (continuous_const.mul ((X.continuous.sub Y.continuous).norm.pow 2)).continuousOn
  have hle : (∫ q, ∫ z, g (q, z) ∂μ) ≤ ∫ q, μ.real univ * F q := by
    apply integral_mono_ae hg.integral_prod_left (hFi.const_mul _)
    filter_upwards [hg.prod_right_ae] with q hq
    simpa only [integral_const, smul_eq_mul] using
      integral_mono hq (integrable_const (F q)) (hg_bound q)
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_indicator measurableSet_Icc, integral_const_mul]
  ring

/-- Uniform variance for a single profile, including the normalization of the periodized
covariance at zero in Section 8.2. -/
public theorem flowWeak_profile_norm_sq (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s ≤ t)
    (X : Path) :
    ‖pathProfile η d v l (Icc s t) X‖ ^ 2 = (t - s) * pairPotential η d v 0 := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  rw [← real_inner_self_eq_norm_sq,
    Profile.inner_profile η hd hv hl measurableSet_Icc isCompact_Icc.measure_lt_top
      measurableSet_Icc isCompact_Icc.measure_lt_top, inter_self]
  simp only [sub_self, periodize_pairPotential_zero η v hd hdl, setIntegral_const,
    measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul]

end KPZ.Foundations
