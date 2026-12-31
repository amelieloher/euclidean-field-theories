module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsGibbsLawTiltGradient
import Phi44.Proofs.S8b.Exports.PosteriorMarginal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability of the spin link

The one-site bound makes the link diagonal (paper line 3861).
The tilted-expectation gradient identity at the same line makes
localized spatial averages of each diagonal entry measurable in
the observed field. Shrinking the averaging support recovers the
entry by its continuity in the spin field.
-/

open Filter MeasureTheory Finset ProbabilityTheory
open scoped Topology ContDiff Matrix

namespace Phi44.Proofs.RevDom

private theorem product_bump_primitive {X : Type*} [Fintype X] [DecidableEq X]
    (x : X → ℝ) (i : X) (r : ℝ) (hr : 0 < r) :
    ∃ F : (X → ℝ) → ℝ, HasExpGradient F ∧
      (∀ z, 0 ≤ sitePartial i F z ∧ sitePartial i F z ≤ 1) ∧
      sitePartial i F x = 1 ∧
      Continuous (sitePartial i F) ∧
      ∀ z, r ≤ dist z x → sitePartial i F z = 0 := by
  let ψ (j : X) : ContDiffBump (x j) := ⟨r / 2, r, by positivity, by linarith⟩
  let P (t : ℝ) := ∫ q in 0..t, ψ i q
  have hP (t : ℝ) : HasDerivAt P (ψ i t) t := by
    have hc := (ψ i).continuous
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hPbound (t : ℝ) : ‖P t‖ ≤ ∫ q, ‖ψ i q‖ := by
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_le_integral ((ψ i).continuous.integrable_of_hasCompactSupport
      (ψ i).hasCompactSupport).norm (Eventually.of_forall fun _ => norm_nonneg _)
  let A (j : X) : ℝ → ℝ := if j = i then P else ψ j
  have hA (j : X) : Differentiable ℝ (A j) := by
    by_cases h : j = i
    · rw [show A j = P from ite_eq_left h]
      exact fun t => (hP t).differentiableAt
    · rw [show A j = (ψ j : ℝ → ℝ) from ite_eq_right h]
      exact ((ψ j).contDiff (n := 1)).differentiable (by simp)
  let F (z : X → ℝ) := ∏ j, A j (z j)
  have hdiff (j : X) : Differentiable ℝ (fun z : X → ℝ => A j (z j)) :=
    (hA j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) j).differentiable
  have hPartial (j : X) (z : X → ℝ) :
      sitePartial j F z = (∏ k ∈ univ.erase j, A k (z k)) * deriv (A j) (z j) := by
    change fderiv ℝ (fun z : X → ℝ => ∏ k ∈ univ, A k (z k)) z (Pi.single j 1) = _
    rw [fderiv_finsetProd (fun k _ => hdiff k z), _root_.sum_apply]
    have he (k : X) :
        fderiv ℝ (fun a : X → ℝ => A k (a k)) z (Pi.single j 1) =
          deriv (A k) (z k) * (Pi.single j 1 : X → ℝ) k :=
      congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L (Pi.single j 1))
        (((hA k (z k)).hasDerivAt.comp_hasFDerivAt z
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) k).hasFDerivAt).fderiv)
    simp only [smul_apply, smul_eq_mul, he, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  have hPartialI (z : X → ℝ) : sitePartial i F z = ∏ j, ψ j (z j) := by
    rw [hPartial, show A i = P from ite_eq_left rfl, (hP _).deriv,
      ← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    exact prod_congr rfl fun j hj => congrFun (show A j = (ψ j : ℝ → ℝ) from ite_eq_right (ne_of_mem_erase hj)) _
  have hnormA (j : X) : ∃ C : ℝ, ∀ t, ‖A j t‖ ≤ C := by
    by_cases h : j = i
    · exact ⟨_, fun t => by simpa only [A, ite_eq_left h] using hPbound t⟩
    · refine ⟨1, fun t => ?_⟩
      rw [show A j = (ψ j : ℝ → ℝ) from ite_eq_right h, Real.norm_of_nonneg (ψ j).nonneg]
      exact (ψ j).le_one
  have hnormD (j : X) : ∃ C : ℝ, ∀ t, ‖deriv (A j) t‖ ≤ C := by
    by_cases h : j = i
    · refine ⟨1, fun t => ?_⟩
      rw [show A j = P from ite_eq_left h, (hP t).deriv, Real.norm_of_nonneg (ψ i).nonneg]
      exact (ψ i).le_one
    · have hcont : Continuous (deriv (ψ j : ℝ → ℝ)) :=
        ((ψ j).contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one
      obtain ⟨C, hC⟩ := (ψ j).hasCompactSupport.deriv.exists_bound_of_continuous hcont
      exact ⟨C, fun t => by simpa only [A, ite_eq_right h] using hC t⟩
  choose B hB using hnormA
  choose D hD using hnormD
  have hB0 (j : X) := (norm_nonneg _).trans (hB j 0)
  let C := ∑ j : X, (∏ k ∈ univ.erase j, B k) * D j
  have hdiffF : Differentiable ℝ F := fun z =>
    (HasFDerivAt.finsetProd (u := univ) (fun j _ => (hdiff j z).hasFDerivAt)).differentiableAt
  refine ⟨F, ⟨hdiffF, C, 0, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [zero_mul, Real.exp_zero, mul_one]
    change ‖fderiv ℝ (fun z : X → ℝ => ∏ k ∈ univ, A k (z k)) z‖ ≤ C
    rw [fderiv_finsetProd (fun k _ => hdiff k z)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have hd :
        ‖fderiv ℝ (fun z : X → ℝ => A j (z j)) z‖ ≤ D j := by
      let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) j
      have he := ((hA j (z j)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt).fderiv
      have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
        rw [one_mul]
        exact norm_le_pi_norm z j
      change ‖fderiv ℝ (A j ∘ L) z‖ ≤ D j
      rw [he, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hL).trans (hD j (z j))
    rw [norm_smul, norm_prod]
    exact mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hB k _))
      hd (norm_nonneg _) (prod_nonneg fun k _ => hB0 k)
  · intro z
    rw [hPartialI]
    refine ⟨prod_nonneg fun j _ => (ψ j).nonneg, ?_⟩
    calc
      _ ≤ ∏ _j : X, (1 : ℝ) := prod_le_prod₀ (fun j _ => (ψ j).nonneg) (fun j _ => (ψ j).le_one)
      _ = 1 := prod_const_one
  · rw [hPartialI]
    exact prod_eq_one fun j _ => (ψ j).one_of_mem_closedBall (Metric.mem_closedBall_self (ψ j).rIn_pos.le)
  · rw [show sitePartial i F = _ from funext hPartialI]
    exact continuous_finsetProd _ fun j _ => (ψ j).continuous.comp (continuous_apply j)
  · intro z hz
    rw [hPartialI]
    obtain ⟨j, hj⟩ : ∃ j, r ≤ dist (z j) (x j) := by
      by_contra! h
      exact (not_lt_of_ge hz) ((dist_pi_lt_iff hr).mpr h)
    exact prod_eq_zero (mem_univ j) ((ψ j).zero_of_le_dist hj)

private theorem measurable_of_local_average {X Y : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] {μ : Y → Measure X} (hm : Measurable μ)
    (J : Y → X → ℝ) (hJ : ∀ y, Continuous (J y))
    (hprob : ∀ y, IsProbabilityMeasure (μ y)) (hpos : ∀ y, (μ y).IsOpenPosMeasure)
    {B : ℝ} (hb : ∀ y z, ‖J y z‖ ≤ B)
    (x : X) (w : ℕ → X → ℝ) (hw : ∀ n, Continuous (w n))
    (hwB : ∀ n z, 0 ≤ w n z ∧ w n z ≤ 1)
    (hwx : ∀ n, w n x = 1)
    (hwSupport : ∀ (n : ℕ) z, (1 / (n + 1 : ℝ)) ≤ dist z x → w n z = 0)
    (ha : ∀ n, Measurable (fun y => ∫ z, J y z * w n z ∂μ y)) :
    Measurable (fun y => J y x) := by
  let κ : Kernel Y X := ⟨μ, hm⟩
  let : IsMarkovKernel κ := ⟨hprob⟩
  let m (n : ℕ) (y : Y) := ∫ z, w n z ∂μ y
  let a (n : ℕ) (y : Y) := (∫ z, J y z * w n z ∂μ y) / m n y
  refine measurable_of_tendsto_metrizable
    (f := a) (fun n => (ha n).div ((hw n).measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable) ?_
  rw [tendsto_pi_nhds]
  intro y
  let := hprob y
  let := hpos y
  have hwi (n : ℕ) : Integrable (w n) (μ y) := by
    refine (integrable_const (1 : ℝ)).mono' (hw n).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hwB n z).1]; exact (hwB n z).2
  have hmpos (n : ℕ) : 0 < m n y := by
    change 0 < ∫ z, w n z ∂μ y
    rw [integral_pos_iff_support_of_nonneg (fun z => (hwB n z).1) (hwi n)]
    exact ((hw n).isOpen_support.measure_pos (μ y)) ⟨x, by simp [Function.mem_support, hwx n]⟩
  have hJi (n : ℕ) : Integrable (fun z => J y z * w n z) (μ y) := by
    refine (integrable_const B).mono' ((hJ y).mul (hw n)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_of_nonneg (hwB n z).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hwB n z).2).trans (hb y z)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp ((hJ y).continuousAt (x := x)) (ε / 2) (by positivity)
  have hrad : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hrad.eventually (Iio_mem_nhds hδ)] with n hn
  have he : ∫ z, (J y z - J y x) * w n z ∂μ y =
      (∫ z, J y z * w n z ∂μ y) - J y x * m n y := by
    simp_rw [sub_mul]
    rw [integral_sub (hJi n) ((hwi n).const_mul _), integral_const_mul]
  have hL : ‖∫ z, (J y z - J y x) * w n z ∂μ y‖ ≤ (ε / 2) * m n y := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hwi n).const_mul _) (Eventually.of_forall fun z => ?_)
    change ‖(J y z - J y x) * w n z‖ ≤ (ε / 2) * w n z
    by_cases hz : (1 / (n + 1 : ℝ)) ≤ dist z x
    · rw [hwSupport n z hz, mul_zero, mul_zero, norm_zero]
    · rw [norm_mul, Real.norm_of_nonneg (hwB n z).1, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hclose (lt_of_not_ge hz |>.trans hn)).le (hwB n z).1
  have hm₀ := hmpos n
  change dist ((∫ z, J y z * w n z ∂μ y) / m n y) (J y x) < ε
  rw [dist_eq_norm, div_sub' hm₀.ne', mul_comm (m n y) (J y x), norm_div, Real.norm_of_nonneg hm₀.le, ← he]
  exact ((div_le_iff₀ hm₀).mpr hL).trans_lt (by linarith)

private theorem spin_tilt {L : ℕ} [NeZero L] (mass g : ℝ) (z : TorusField L) :
    tiltedPotential (spinPotential L mass g 0) ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) z =
      spinPotential L mass g z := by
  classical
  funext x
  simp only [tiltedPotential, spinPotential, Pi.zero_apply, mul_zero, sub_zero, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [ite_mul, zero_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hsum : (∑ k, if j = k then x j * 64 * z k else 0) = x j * 64 * z j := by
    rw [sum_eq_single j (fun k _ hk => ite_eq_right hk.symm)
      (fun hj => (hj (mem_univ j)).elim), ite_eq_left rfl]
  rw [hsum]
  ring

/-- The diagonal spin bound and the gradient identity make the full spin link jointly measurable. -/
public theorem spin_link_data {L : ℕ} [NeZero L] {mass g : ℝ}
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hReg : SpinPotential.Regular.Stmt)
    (hg : 0 < g) (hc : 0 < 64 + mass)
    (J : TorusField L → TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ)
    (hJ : IsSpinLink L mass g J) :
    (∀ z x i j, |J z x i j| ≤ 64 / (64 + mass)) ∧
    ∀ i j, Measurable (fun p : TorusField L × TorusField L => J p.1 p.2 i j) := by
  classical
  let c := 64 + mass
  let V (z : TorusField L) (i : TorusSite L) (t : ℝ) :=
    (32 + mass / 2) * t ^ 2 + g / 4 * t ^ 4 - 64 * t * z i
  have hSiteAt (z : TorusField L) :=
    hSite (TorusSite L) (V z) c 64 hc (by norm_num)
      (hReg L mass g hg z).1 (hReg L mass g hg z).2
  have hb (z : TorusField L) := (hSiteAt z).2 (J z) (hJ z)
  have hbound (z x : TorusField L) (i j : TorusSite L) : |J z x i j| ≤ 64 / c := by
    by_cases h : i = j
    · subst j
      rw [abs_of_nonneg ((hb z).1 x i).1]
      exact ((hb z).1 x i).2
    · rw [(hb z).2 x i j h, abs_zero]
      exact div_nonneg (by norm_num) hc.le
  refine ⟨hbound, fun i j => ?_⟩
  by_cases hij : i = j
  swap
  · simpa only [(fun p : TorusField L × TorusField L => (hb p.1).2 p.2 i j hij)] using
      (measurable_const : Measurable (fun _ : TorusField L × TorusField L => (0 : ℝ)))
  subst j
  let μ := spinConditionalLaw L mass g
  have hm : Measurable μ := exports_spinConditionalLaw_measurable mass g
  have hT (z : TorusField L) :
      IsTransferMatrix (tiltedPotential (spinPotential L mass g 0)
        ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) z)
        ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) (J z) := by
    rw [spin_tilt]
    exact hJ z
  have hgrad (F : TorusField L → ℝ) (hF : HasExpGradient F) :=
    gibbsLawTiltGradient (TorusSite L) (TorusSite L) (spinPotential L mass g 0)
      _ c hc (hReg L mass g hg 0).1 (hReg L mass g hg 0).2 J hT F hF
  have hρ (z : TorusField L) : HasGibbsDensity (spinPotential L mass g z) := (hSiteAt z).1
  have hpos (z : TorusField L) : (μ z).IsOpenPosMeasure := by
    constructor
    intro U hU hne
    rw [show μ z = volume.tilted (fun x => -spinPotential L mass g z x) from rfl,
      tilted_apply' _ _ hU.measurableSet,
      ← lintegral_indicator hU.measurableSet, ← pos_iff_ne_zero, lintegral_pos_iff_support]
    · have hS : Function.support (U.indicator (fun x =>
          ENNReal.ofReal (Real.exp (-spinPotential L mass g z x) /
            ∫ t, Real.exp (-spinPotential L mass g z t)))) = U := by
        ext t
        by_cases ht : t ∈ U <;> simp [Function.mem_support, ht,
          div_pos (Real.exp_pos _) (hρ z).2]
      rw [hS]
      exact hU.measure_pos volume hne
    · unfold spinPotential
      apply Measurable.indicator _ hU.measurableSet
      fun_prop
  suffices hh : ∀ x : TorusField L, Measurable (fun z => J z x i i) by
    exact (measurable_uncurry_of_continuous_of_measurable
      (u := fun x z => J z x i i) (fun z => ((hJ z).contDiff i i).continuous) hh).comp measurable_swap
  intro x
  have hex (n : ℕ) := product_bump_primitive x i (1 / (n + 1 : ℝ)) (by positivity)
  choose F hF hwB hwx hw hwS using hex
  refine measurable_of_local_average hm (fun z x => J z x i i)
    (fun z => ((hJ z).contDiff i i).continuous) (fun z => (hρ z).isProbabilityMeasure) hpos
    (fun z x => by rw [Real.norm_eq_abs]; exact hbound z x i i)
    x (fun n => sitePartial i (F n)) hw hwB hwx hwS (fun n => ?_)
  have h := hgrad (F n) (hF n)
  simp_rw [spin_tilt] at h
  have hs : Measurable (sitePartial i (fun z => ∫ x, F n x ∂μ z)) :=
    measurable_fderiv_apply_const ℝ _ _
  convert hs using 1
  funext z
  symm
  refine ((h.2.2.2 z i).2).trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
  exact Finset.sum_eq_single i (fun j _ hj => by
    change J z t j i * sitePartial j (F n) t = 0
    rw [(hb z).2 t j i hj, zero_mul]) (fun hi => (hi (mem_univ i)).elim)

end Phi44.Proofs.RevDom
