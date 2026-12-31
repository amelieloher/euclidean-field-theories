module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.Foundations.FerroContinuity.Law
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.GrowingSource.Lattice
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Main
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean of the free state: continuity in boxes, and the derivative in the source

Means of local functions in a box are continuous in the interaction and in the source. The derivative of the mean of the free state in the source is `∑_y G(h)(z,y) v(y)`, also for a source `v` with infinite support, if
`∑_y G(0)(z,y)|v(y)|` converges: the formula in boxes is integrated, and it passes to the limit (`paper/phi44eps.tex`, lines 915–921, 1058–1060).
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PathPosed

open GrowingSource

/-! ### Boxes -/

section Box

variable {g : ℝ≥0∞} {b : ℝ}

private theorem isLocal_comp_extendZero {F : Field → ℝ} (hF : IsLocal F) (Λ : Finset Site) : IsLocal fun φ : Λ → ℝ => F (extendZero Λ φ) := by
  classical
  obtain ⟨hc, s, C, -, hC, hb⟩ := hF
  refine ⟨hc.comp (continuous_extendZero Λ), univ, C, fun φ φ' h => by rw [funext fun x => h x (mem_univ x)], hC, fun φ => (hb _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC)) hC
  calc ∑ x ∈ s, |extendZero Λ φ x| ≤ ∑ x ∈ s ∪ Λ, |extendZero Λ φ x| := sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _
    _ = ∑ x ∈ Λ, |extendZero Λ φ x| := (sum_subset subset_union_right fun x _ hx => by simp [extendZero, hx]).symm
    _ = ∑ x : Λ, |φ x| := by
      rw [← sum_coe_sort Λ]
      exact sum_congr rfl fun x _ => by simp [extendZero]

/-- The means of local functions in a box are continuous in the interaction and in the source. -/
theorem tendsto_integral_boxLaw (hgb : IsFerroParam g b) {ι : Type} {l : Filter ι} {Js : ι → Site → ℝ} {J : Site → ℝ} {hs : ι → Field} {h : Field}
    (hJ : ∀ x, Tendsto (fun i => Js i x) l (𝓝 (J x))) (hh : ∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x))) (Λ : Finset Site) {F : Field → ℝ} (hF : IsLocal F) :
    Tendsto (fun i => ∫ φ, F φ ∂boxLaw g b (Js i) Λ (hs i)) l (𝓝 (∫ φ, F φ ∂boxLaw g b J Λ h)) := by
  have hF' := isLocal_comp_extendZero hF Λ
  simp only [FreeState.integral_boxLaw g b _ Λ _ hF.continuous.measurable]
  exact (ferroLawContinuous Λ ι l (fun _ => g) (fun _ => b) (fun i => kernelMatrix (Js i) Λ) (fun i x => hs i x) g b (kernelMatrix J Λ) (fun x => h x)
    (.of_forall fun _ => hgb) hgb tendsto_const_nhds (fun x y _ => hJ _) (fun x => hh x) (fun _ x => hJ _) (fun hg x => by simpa [hg] using tendsto_const_nhds)
    _ hF'.continuous hF'.expBounded).2.2

theorem fieldCov_eq {μ : Measure Field} (hμ : HasExpMoments μ) (z y : Site) : fieldCov μ z y = ∫ φ, φ z * φ y ∂μ - (∫ φ, φ z ∂μ) * ∫ φ, φ y ∂μ := by
  have := hμ.1
  exact covariance_eq_sub ((isLocal_apply z).memLp hμ) ((isLocal_apply y).memLp hμ)

private theorem tendsto_fieldCov_boxLaw (hgb : IsFerroParam g b) {ι : Type} {l : Filter ι} {Js : ι → Site → ℝ} {J : Site → ℝ} {hs : ι → Field} {h : Field}
    (hJ : ∀ x, Tendsto (fun i => Js i x) l (𝓝 (J x))) (hh : ∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x))) (Λ : Finset Site) (z y : Site) :
    Tendsto (fun i => fieldCov (boxLaw g b (Js i) Λ (hs i)) z y) l (𝓝 (fieldCov (boxLaw g b J Λ h) z y)) := by
  simp only [fieldCov_eq (Sources.hasExpMoments_boxLaw hgb.1 b _ Λ _)]
  exact (tendsto_integral_boxLaw hgb hJ hh Λ ((isLocal_apply z).mul (isLocal_apply y))).sub
    ((tendsto_integral_boxLaw hgb hJ hh Λ (isLocal_apply z)).mul (tendsto_integral_boxLaw hgb hJ hh Λ (isLocal_apply y)))

/-- The derivative of the mean in a box in the source. -/
private theorem hasDerivAt_boxMean (hgb : IsFerroParam g b) (J : Site → ℝ) (Λ : Finset Site) (h v : Field) (z : Site) (t : ℝ) :
    HasDerivAt (fun t : ℝ => fieldMean (boxLaw g b J Λ (h + t • v)) z) (∑ y ∈ Λ, fieldCov (boxLaw g b J Λ (h + t • v)) z y * v y) t := by
  have hF := isLocal_comp_extendZero (isLocal_apply z) Λ
  have key := hasDerivAt_integral_field hgb (kernelMatrix J Λ) (fun x => (h + t • v) x) (fun x => v x) hF.continuous hF.expBounded
  have hs : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have key' := HasDerivAt.scomp_of_eq t key hs (sub_self t).symm
  rw [one_smul] at key'
  refine (key'.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · have hμ := Sources.hasExpMoments_boxLaw hgb.1 b J Λ (h + t • v)
    have := hμ.1
    have h1 : cov[fun φ : Λ → ℝ => extendZero Λ φ z, linearSum univ fun x : Λ => v x; ferroLaw g b (kernelMatrix J Λ) fun x => (h + t • v) x] =
        cov[fun φ : Field => φ z, linearSum Λ v; boxLaw g b J Λ (h + t • v)] := by
      rw [boxLaw, covariance_map_fun (measurable_pi_apply z).aestronglyMeasurable (isLocal_linearSum Λ v).continuous.measurable.aestronglyMeasurable
        (measurable_extendZero Λ).aemeasurable]
      congr 1
      funext φ
      rw [linearSum, linearSum, ← sum_coe_sort Λ]
      exact sum_congr rfl fun x _ => by simp [extendZero]
    rw [h1]
    have h2 : linearSum Λ v = fun φ : Field => ∑ y ∈ Λ, v y * φ y := rfl
    rw [h2, covariance_fun_sum_right' (fun y _ => ((isLocal_apply y).memLp hμ).const_mul (v y)) ((isLocal_apply z).memLp hμ)]
    exact sum_congr rfl fun y _ => by rw [covariance_const_mul_right, mul_comm]; rfl
  · have e : (fun x : Λ => (h + t • v) x) + (s - t) • (fun x : Λ => v x) = fun x : Λ => (h + s • v) x := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have e' := FreeState.integral_boxLaw g b J Λ (h + s • v) (measurable_pi_apply z)
    rw [finiteLaw, ← e] at e'
    exact e'

end Box

/-! ### The free state at a fixed length -/

section FreeState

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

theorem fieldMean_zero (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (z : Site) : fieldMean (freeState g b J 0) z = 0 := by
  have h := spinFlip.2 g b J hgb hJ
  have h1 : fieldMean (freeState g b J 0) z = ∫ φ, (-φ) z ∂freeState g b J 0 := by
    conv_lhs => rw [← h]
    exact integral_map measurable_neg.aemeasurable (measurable_pi_apply z).aestronglyMeasurable
  have h2 : ∫ φ : Field, (-φ) z ∂freeState g b J 0 = -fieldMean (freeState g b J 0) z := by simp only [Pi.neg_apply, integral_neg, fieldMean]
  linarith

private theorem tendsto_boxCov (hgb : IsFerroParam g b) {h : Field} (H : FreeStateExists g b J h) (z y : Site) :
    Tendsto (fun n => fieldCov (boxLaw g b J (box n) h) z y) atTop (𝓝 (fieldCov (freeState g b J h) z y)) :=
  (isLocal_apply z).tendsto_covariance (isLocal_apply y) (fun n => Sources.hasExpMoments_boxLaw hgb.1 b J (box n) h) (Sources.hasExpMoments_freeState H) H.2

private theorem continuous_boxCov (hgb : IsFerroParam g b) (J : Site → ℝ) (Λ : Finset Site) (h v : Field) (z y : Site) :
    Continuous fun t : ℝ => fieldCov (boxLaw g b J Λ (h + t • v)) z y := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hh (x : Site) : Tendsto (fun s : ℝ => (h + s • v) x) (𝓝 t) (𝓝 ((h + t • v) x)) :=
    (continuous_const.add (continuous_id.mul continuous_const) : Continuous fun s : ℝ => h x + s * v x).tendsto t
  exact tendsto_fieldCov_boxLaw hgb (Js := fun _ => J) (fun x => tendsto_const_nhds) hh Λ z y

/-- **The derivative of the mean of the free state in the source.** The formula in boxes is integrated, and it passes to the limit. -/
theorem hasDerivAt_freeMean (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h v : Field} (H : ∀ t : ℝ, FreeStateExists g b J (h + t • v)) (z : Site)
    (hs : Summable fun y => pairMoment (freeState g b J 0) z y * |v y|) (hc : ∀ y, Continuous fun t : ℝ => fieldCov (freeState g b J (h + t • v)) z y) :
    HasDerivAt (fun t : ℝ => fieldMean (freeState g b J (h + t • v)) z) (∑' y, fieldCov (freeState g b J h) z y * v y) 0 := by
  classical
  let c : ℝ → ℝ := fun t => ∑' y, fieldCov (freeState g b J (h + t • v)) z y * v y
  have hdom {μ : Measure Field} {y : Site} (h0 : 0 ≤ fieldCov μ z y ∧ fieldCov μ z y ≤ pairMoment (freeState g b J 0) z y) :
      ‖fieldCov μ z y * v y‖ ≤ pairMoment (freeState g b J 0) z y * |v y| := by
    rw [norm_mul, Real.norm_of_nonneg h0.1]
    exact mul_le_mul_of_nonneg_right h0.2 (abs_nonneg _)
  have hG0 (y : Site) : 0 ≤ pairMoment (freeState g b J 0) z y := Sources.pairMoment_freeState_nonneg hgb hJ z y
  have hcc : Continuous c := continuous_tsum (fun y => (hc y).mul_const _) hs fun y t => hdom (freeState_covarianceDominated hgb hJ (H t) z y)
  -- the formula in boxes
  let cn : ℕ → ℝ → ℝ := fun n t => ∑ y ∈ box n, fieldCov (boxLaw g b J (box n) (h + t • v)) z y * v y
  have hz : ∀ᶠ n : ℕ in atTop, z ∈ box n := (FreeState.tendsto_box.eventually_ge_atTop {z}).mono fun _ hn => hn (mem_singleton_self z)
  have hcn (n : ℕ) : Continuous (cn n) := continuous_finsetSum _ fun y _ => (continuous_boxCov hgb J (box n) h v z y).mul_const _
  have hbox (n : ℕ) (hn : z ∈ box n) (t : ℝ) (y : Site) :
      ‖if y ∈ box n then fieldCov (boxLaw g b J (box n) (h + t • v)) z y * v y else 0‖ ≤ pairMoment (freeState g b J 0) z y * |v y| := by
    split_ifs with hy
    · exact hdom (fieldCov_boxLaw_mem hgb hJ _ hn hy)
    · rw [norm_zero]
      exact mul_nonneg (hG0 y) (abs_nonneg _)
  have hcn' (n : ℕ) (t : ℝ) : cn n t = ∑' y, if y ∈ box n then fieldCov (boxLaw g b J (box n) (h + t • v)) z y * v y else 0 := by
    rw [tsum_eq_sum (s := box n) fun y hy => by simp [hy]]
    exact sum_congr rfl fun y hy => by simp [hy]
  have hlim (t : ℝ) : Tendsto (fun n => cn n t) atTop (𝓝 (c t)) := by
    simp only [hcn']
    refine tendsto_tsum_of_dominated_convergence hs (fun y => ?_) (hz.mono fun n hn y => hbox n hn t y)
    refine ((tendsto_boxCov hgb (H t) z y).mul_const (v y)).congr' ?_
    filter_upwards [FreeState.tendsto_box.eventually_ge_atTop {y}] with n hn
    simp [hn (mem_singleton_self y)]
  have hint (t : ℝ) : fieldMean (freeState g b J (h + t • v)) z - fieldMean (freeState g b J (h + (0 : ℝ) • v)) z = ∫ s in (0 : ℝ)..t, c s := by
    have h1 (n : ℕ) : fieldMean (boxLaw g b J (box n) (h + t • v)) z - fieldMean (boxLaw g b J (box n) (h + (0 : ℝ) • v)) z = ∫ s in (0 : ℝ)..t, cn n s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_boxMean hgb J (box n) h v z s) ((hcn n).intervalIntegrable _ _)).symm
    have h2 := ((isLocal_apply z).tendsto_integral (H t).2).sub ((isLocal_apply z).tendsto_integral (H 0).2)
    refine tendsto_nhds_unique h2 ((Tendsto.congr fun n => (h1 n).symm) ?_)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' y, pairMoment (freeState g b J 0) z y * |v y|)
      (.of_forall fun n => (hcn n).aestronglyMeasurable) (hz.mono fun n hn => .of_forall fun s _ => ?_) intervalIntegrable_const (.of_forall fun s _ => hlim s)
    rw [hcn']
    exact tsum_of_norm_bounded hs.hasSum fun y => hbox n hn s y
  have hd : HasDerivAt (fun t : ℝ => fieldMean (freeState g b J (h + (0 : ℝ) • v)) z + ∫ s in (0 : ℝ)..t, c s) (c 0) 0 :=
    (intervalIntegral.integral_hasDerivAt_right (hcc.intervalIntegrable _ _) (hcc.stronglyMeasurableAtFilter _ _) hcc.continuousAt).const_add _
  have he : c 0 = ∑' y, fieldCov (freeState g b J h) z y * v y := by simp only [c, zero_smul, add_zero]
  rw [← he]
  exact hd.congr_of_eventuallyEq (.of_forall fun t => by linarith [hint t])

end FreeState

end Phi44Eps.Proofs.PathPosed
