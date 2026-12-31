module

public import Phi44.Proofs.S1314.LocalApprox.CoupledWalk
public import Phi44.Proofs.S1314.LocalApprox.TunedPotentials
import Phi44.Proofs.S1314.LocalApprox.SpinComparison
import Phi44.Proofs.P1.DynExist.PairEstimate
import Phi44.Proofs.P1.Walk.Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.FlowContinuity

/-!
Comparison of the finite-time Laplace integrals of the torus and box walk
means in Theorem D, Step 3 (paper lines 4983–4985).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

variable {L ρ : ℕ} [NeZero L]

private theorem continuous_torusWalkAverage_time_local (hwalk : WalkBounds.Stmt)
    (m g : ℝ) (hg : 0 ≤ g) (a : TorusE L) :
    Continuous (fun t : ℝ => torusWalkAverage m g hg t.toNNReal a) := by
  let W := Wiener.wienerMeasure (TorusSite L)
  refine continuous_iff_continuousAt.2 fun t => ?_
  let T := (t.toNNReal : ℝ) + 1
  refine tendsto_integral_filter_of_dominated_convergence (μ := W) (fun _ => Real.exp (|m| * T))
    (Eventually.of_forall fun s => ((measurable_torusWalkMass_uncurry m g hg s.toNNReal).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · have hh : ∀ᶠ s in 𝓝 t, (s.toNNReal : ℝ) < T :=
      (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt
        (Iio_mem_nhds (lt_add_one _))
    filter_upwards [hh] with s hst
    exact ae_of_all _ fun w => by
      have h := torusWalkMass_nonneg_le hwalk m g hg a w s.toNNReal
      rw [Real.norm_of_nonneg h.1]
      exact h.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst.le (abs_nonneg _)))
  · exact ae_of_all _ fun w => by
      let F (A : TorusE L →L[ℝ] TorusE L) := spinSum (A torusOriginDir)
      have hF : Continuous F := (spinSum (L := L)).continuous.comp
        (continuous_id.clm_apply continuous_const)
      exact (hF.comp ((semigroupFDeriv_flow_continuous_time (torusPot L m g) (contDiff_torusPot m g)
        (-m) (torusPot_hess m g hg) (Real.sqrt 2 • w) a).comp continuous_real_toNNReal)).tendsto t

/-- An (L^2) error uniform over the finite time interval controls the
difference of the two truncated integrals. -/
public theorem cutoff_laplace_error (hwalk : WalkBounds.Stmt)
    (mb m g : ℝ) (hg : 0 < g) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) {d : ℝ≥0∞}
    (hB : ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      eLpNorm (fun a => torusWalkAverage m g hg.le t a -
        boxWalkAverage ρ mb g hg.le
          ((Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w))
          (coupledBoxInitial a) t) 2 (HelfferSjostrand.gibbs (torusPot L m g)) ≤ d) :
    let μ := HelfferSjostrand.gibbs (torusPot L m g)
    let ν := (Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w)
    eLpNorm (fun a => (s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) *
      torusWalkAverage m g hg.le t.toNNReal a) -
        boxApproximation (m := mb) (g := g) (hg := hg.le) ν s T
          (fun y => a (toTorusSite L y))) 2 μ ≤ ENNReal.ofReal s * (ENNReal.ofReal T * d) := by
  let μ := HelfferSjostrand.gibbs (torusPot L m g)
  let W := Wiener.wienerMeasure (TorusSite L)
  let ν := (Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure
    ((Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w)))
  let U (t : ℝ) (a : TorusE L) := torusWalkAverage m g hg.le t.toNNReal a
  let V (t : ℝ) (a : TorusE L) := boxWalkAverage ρ mb g hg.le ν (coupledBoxInitial a) t
  let F (t : ℝ) (a : TorusE L) := Real.exp (-s * t) * (U t a - V t a)
  have hcU (a : TorusE L) : Continuous (fun t => U t a) :=
    continuous_torusWalkAverage_time_local hwalk m g hg.le a
  have hcV (a : TorusE L) : Continuous (fun t => V t a) :=
    continuous_boxWalkAverage_time hwalk ν (coupledBoxInitial a)
  have hc (a : TorusE L) : Continuous (fun t => F t a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ((hcU a).sub (hcV a))
  have hmU (t : ℝ) : Measurable (U t) :=
    (measurable_torusWalkMass_uncurry m g hg.le t.toNNReal).stronglyMeasurable.integral_prod_right'.measurable
  have hmV (t : ℝ) : Measurable (V t) :=
    (continuous_boxWalkAverage_initial hwalk ν t).measurable.comp
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun y : box ρ => PiLp.continuous_apply 2 _ (toTorusSite L y))).measurable
  have hm (t : ℝ) : Measurable (F t) := measurable_const.fun_mul ((hmU t).fun_sub (hmV t))
  have hfn (t : ℝ) (ht : t ∈ Icc 0 T) : eLpNorm (F t) 2 μ ≤ d := by
    have hh := hB t.toNNReal (by rw [Real.coe_toNNReal _ ht.1]; exact ht.2)
    rw [Real.coe_toNNReal _ ht.1] at hh
    change eLpNorm (Real.exp (-s * t) • (fun a => U t a - V t a)) 2 μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.exp_nonneg _)]
    have he : ENNReal.ofReal (Real.exp (-s * t)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hs ht.1]))
    exact (mul_le_mul' he hh).trans_eq (one_mul _)
  have hI := timeAbs_l2 (P := μ) F hT (fun t _ => (hm t).aemeasurable)
    (ae_of_all _ fun a => (hc a).continuousOn) hfn
  have hmI : AEStronglyMeasurable (fun a => ∫ t in (0 : ℝ)..T, F t a) μ := by
    have hprod := measurable_uncurry_of_continuous_of_measurable hc hm
    simp_rw [intervalIntegral.integral_of_le hT]
    exact hprod.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have he (a : TorusE L) :
      (s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * U t a) -
        boxApproximation (m := mb) (g := g) (hg := hg.le) ν s T
          (fun y => a (toTorusSite L y)) =
        s * ∫ t in (0 : ℝ)..T, F t a := by
    change (s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * U t a) -
      (s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * V t a) = _
    rw [← mul_sub]
    have hU : IntervalIntegrable (fun t => Real.exp (-s * t) * U t a) volume 0 T :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcU a)).intervalIntegrable 0 T
    have hV : IntervalIntegrable (fun t => Real.exp (-s * t) * V t a) volume 0 T :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcV a)).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_sub hU hV]
    simp only [F, mul_sub]
  change eLpNorm (fun a => (s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * U t a) -
    boxApproximation (m := mb) (g := g) (hg := hg.le) ν s T
      (fun y => a (toTorusSite L y))) 2 μ ≤ _
  simp_rw [he]
  change eLpNorm (s • (fun a => ∫ t in (0 : ℝ)..T, F t a)) 2 μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hs]
  apply mul_le_mul_right _ _
  refine (eLpNorm_mono_ae_real hmI (ae_of_all _ fun a => ?_)).trans hI.2
  simp only [intervalIntegral.integral_of_le hT, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

end Phi44.Proofs.LocalApprox
