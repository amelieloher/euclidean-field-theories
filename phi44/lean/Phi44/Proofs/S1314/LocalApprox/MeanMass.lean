module

public import Phi44.Proofs.S1314.LocalApprox.Variation
public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.KTorus.FlowIntegration
import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.FlowContinuity

/-!
The conditional torus walk mass is nonnegative, and its Gibbs mean is the
sum of the dynamic kernel at time (t), bounded by one in Lemma 13.3.
This gives an integrable majorant in Gibbs mean for every positive screen
in Theorem D, Step 3 (paper line 4979).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra KTorus

variable {L : ℕ} [NeZero L]

/-- The Brownian conditional mean of the sum of first variations. -/
@[expose] public def torusWalkAverage (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0)
    (a : TorusE L) : ℝ :=
  ∫ w, torusWalkMass m g hg t a w ∂Wiener.wienerMeasure (TorusSite L)

private theorem measurable_torus_path_fderiv (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) :
    Measurable (fun p : TorusE L × Wiener.WienerPath (TorusSite L) =>
      fderiv ℝ (fun b => torusPath m g hg t b p.2) p.1) := by
  let X (w : Wiener.WienerPath (TorusSite L)) (a : TorusE L) := torusPath m g hg t a w
  have hc : Continuous (Function.uncurry X) :=
    (continuous_torusPath m g hg t).comp continuous_swap
  have hm : Measurable (fun p : Wiener.WienerPath (TorusSite L) × TorusE L =>
      fderiv ℝ (X p.1) p.2) := measurable_fderiv_with_param ℝ hc
  change Measurable ((fun p : Wiener.WienerPath (TorusSite L) × TorusE L =>
      fderiv ℝ (X p.1) p.2) ∘ Prod.swap)
  exact hm.comp measurable_swap

private theorem torusVariation_nonneg (hwalk : WalkBounds.Stmt)
    (m g : ℝ) (hg : 0 ≤ g) (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) (t : ℝ≥0)
    (x : TorusSite L) : 0 ≤ torusVariation m g hg a w t x := by
  have hc : Continuous (fun s : ℝ => torusPath m g hg s.toNNReal a w) :=
    (gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg) a (Real.sqrt 2 • w)).continuous.comp continuous_real_toNNReal
  exact (hwalk.2.1 L m (fun s x => m + 3 * g * (torusPath m g hg s.toNNReal a w) x ^ 2)
    (torusVariation m g hg a w) (fun x => continuous_const.add (continuous_const.mul
      (((PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x).comp hc).pow 2)))
    (fun s x => le_add_of_nonneg_right (by positivity))
    (isTorusWalkSolution_torusVariation m g hg a w) t t.2).1 x

public theorem measurable_torusWalkMass_uncurry (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) :
    Measurable (fun p : TorusE L × Wiener.WienerPath (TorusSite L) =>
      torusWalkMass m g hg t p.1 p.2) := by
  let E (A : TorusE L →L[ℝ] TorusE L) := spinSum (A torusOriginDir)
  have hc : Continuous E := (spinSum (L := L)).continuous.comp
    (continuous_id.clm_apply continuous_const)
  exact hc.measurable.comp (measurable_torus_path_fderiv m g hg t)

private theorem measurable_torusVariation_uncurry (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0)
    (x : TorusSite L) :
    Measurable (fun p : TorusE L × Wiener.WienerPath (TorusSite L) =>
      torusVariation m g hg p.1 p.2 t x) := by
  let E (A : TorusE L →L[ℝ] TorusE L) := (A torusOriginDir) x
  have hc : Continuous E := (PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x).comp
    (continuous_id.clm_apply continuous_const)
  simp only [torusVariation, Real.toNNReal_coe]
  exact hc.measurable.comp (measurable_torus_path_fderiv m g hg t)

private theorem torusVariation_le_mass (hwalk : WalkBounds.Stmt)
    (m g : ℝ) (hg : 0 ≤ g) (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) (t : ℝ≥0)
    (x : TorusSite L) : ‖torusVariation m g hg a w t x‖ ≤ ‖torusWalkMass m g hg t a w‖ := by
  rw [Real.norm_of_nonneg (torusVariation_nonneg hwalk m g hg a w t x),
    Real.norm_of_nonneg (torusWalkMass_nonneg_le hwalk m g hg a w t).1,
    torusWalkMass_eq_sum]
  exact Finset.single_le_sum (fun y _ => torusVariation_nonneg hwalk m g hg a w t y)
    (Finset.mem_univ x)

/-- The Gibbs average of the conditional first variation equals the total
mass of the dynamic kernel. -/
public theorem torusWalkAverage_integral_eq_kernel (hwalk : WalkBounds.Stmt)
    (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P) (t : ℝ≥0) :
    let μ := HelfferSjostrand.gibbs (torusPot L m g)
    (∫ a, torusWalkAverage m g hg.le t a ∂μ) = ∑ x, torusDynKernel φ P t x := by
  let μ := HelfferSjostrand.gibbs (torusPot L m g)
  let W := Wiener.wienerMeasure (TorusSite L)
  let Z (ω : Ω) : TorusE L × Wiener.WienerPath (TorusSite L) :=
    (WithLp.toLp 2 (φ 0 ω), driverPath m g φ ω)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  have hZm : AEMeasurable Z P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable).prodMk
      (aemeasurable_driverPath hsol)
  have hZlaw : HasLaw Z (μ.prod W) P := ⟨hZm, by
    rw [show P.map Z = _ from map_initial_driverPath hsol, ← gibbs_torusPot m g]⟩
  let F (p : TorusE L × Wiener.WienerPath (TorusSite L)) := torusWalkMass m g hg.le t p.1 p.2
  have hm : Measurable F := measurable_torusWalkMass_uncurry m g hg.le t
  have hb (p : TorusE L × Wiener.WienerPath (TorusSite L)) :
      ‖F p‖ ≤ Real.exp (|m| * t) := by
    have h := torusWalkMass_nonneg_le hwalk m g hg.le p.1 p.2 t
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hi : Integrable F (μ.prod W) :=
    (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have he (ω : Ω) :
      F (Z ω) = ∑ x, sitePartial 0 (fun a => flowSpin m g hg.le t x a (driverPath m g φ ω)) (φ 0 ω) := by
    rw [show F (Z ω) = torusWalkMass m g hg.le t (WithLp.toLp 2 (φ 0 ω)) (driverPath m g φ ω) from rfl,
      torusWalkMass_eq_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [sitePartial_flowSpin]
    simp only [torusVariation, Real.toNNReal_coe, torusOriginDir]
    rfl
  have hint (x : TorusSite L) :
      Integrable (fun ω => sitePartial 0 (fun a => flowSpin m g hg.le t x a (driverPath m g φ ω)) (φ 0 ω)) P := by
    let V (p : TorusE L × Wiener.WienerPath (TorusSite L)) := torusVariation m g hg.le p.1 p.2 t x
    have hmV : Measurable V := measurable_torusVariation_uncurry m g hg.le t x
    have hV (p : TorusE L × Wiener.WienerPath (TorusSite L)) : ‖V p‖ ≤ ‖F p‖ :=
      torusVariation_le_mass hwalk m g hg.le p.1 p.2 t x
    refine (hZlaw.integrable_comp (hi.norm.mono' hmV.aestronglyMeasurable (ae_of_all _ hV))).congr ?_
    exact ae_of_all _ fun ω => by
      simp only [Function.comp_apply, sitePartial_flowSpin, V, Z, torusVariation, Real.toNNReal_coe, torusOriginDir]
      rfl
  change (∫ a, torusWalkAverage m g hg.le t a ∂μ) = _
  rw [show (∫ a, torusWalkAverage m g hg.le t a ∂μ) = ∫ p, F p ∂(μ.prod W) from
    (integral_prod F hi).symm, ← hZlaw.integral_comp hm.aestronglyMeasurable]
  simp_rw [Function.comp_apply, he]
  rw [integral_finsetSum _ (fun x _ => hint x)]
  exact Finset.sum_congr rfl fun x _ =>
    (torusDynKernel_eq_integral_flowSpin_partial hstation hg hsol t x).symm

private theorem measurable_torusWalkAverage_time_initial (m g : ℝ) (hg : 0 ≤ g) :
    Measurable (fun p : ℝ × TorusE L => torusWalkAverage m g hg p.1.toNNReal p.2) := by
  let V (t : ℝ) (p : TorusE L × Wiener.WienerPath (TorusSite L)) :=
    torusWalkMass m g hg t.toNNReal p.1 p.2
  have hc (p : TorusE L × Wiener.WienerPath (TorusSite L)) : Continuous (fun t => V t p) := by
    have hh := semigroupFDeriv_flow_continuous_time (torusPot L m g) (contDiff_torusPot m g)
      (-m) (torusPot_hess m g hg) (Real.sqrt 2 • p.2) p.1
    let E (A : TorusE L →L[ℝ] TorusE L) := spinSum (A torusOriginDir)
    have hE : Continuous E := (spinSum (L := L)).continuous.comp
      (continuous_id.clm_apply continuous_const)
    exact hE.comp (hh.comp continuous_real_toNNReal)
  have hm : Measurable (Function.uncurry V) :=
    measurable_uncurry_of_continuous_of_measurable hc
      (fun t => measurable_torusWalkMass_uncurry m g hg t.toNNReal)
  have hmk : Measurable (fun z : (ℝ × TorusE L) × Wiener.WienerPath (TorusSite L) =>
      (z.1.1, (z.1.2, z.2))) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (hm.comp hmk).stronglyMeasurable.integral_prod_right'.measurable

/-- The exponentially screened conditional variation is jointly integrable in time and Gibbs field. -/
public theorem torusWalkAverage_screen_integrable_prod (hwalk : WalkBounds.Stmt)
    (hkernel : KernelTorus.Stmt) (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P) {s : ℝ} (hs : 0 < s) :
    let μ := HelfferSjostrand.gibbs (torusPot L m g)
    let ν : Measure ℝ := volume.restrict (Ioi 0)
    Integrable (fun p : ℝ × TorusE L =>
      Real.exp (-s * p.1) * torusWalkAverage m g hg.le p.1.toNNReal p.2) (ν.prod μ) := by
  let μ := HelfferSjostrand.gibbs (torusPot L m g)
  let W := Wiener.wienerMeasure (TorusSite L)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  let A (t : ℝ) (a : TorusE L) := torusWalkAverage m g hg.le t.toNNReal a
  let F (p : ℝ × TorusE L) := Real.exp (-s * p.1) * A p.1 p.2
  have hA : Measurable (Function.uncurry A) := measurable_torusWalkAverage_time_initial m g hg.le
  have hF : Measurable F := (Real.continuous_exp.comp
    (continuous_const.mul continuous_fst)).measurable.fun_mul hA
  have h₀ (t : ℝ) (a : TorusE L) : 0 ≤ A t a :=
    integral_nonneg fun w => (torusWalkMass_nonneg_le hwalk m g hg.le a w t.toNNReal).1
  have hAi (t : ℝ) : Integrable (A t) μ := by
    refine (integrable_const (Real.exp (|m| * (t.toNNReal : ℝ)))).mono' ?_ (ae_of_all _ fun a => ?_)
    · exact (hA.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · change ‖∫ w, torusWalkMass m g hg.le t.toNNReal a w ∂W‖ ≤ _
      simpa only [probReal_univ, mul_one] using (norm_integral_le_of_norm_le_const
        (μ := W) (f := torusWalkMass m g hg.le t.toNNReal a)
        (ae_of_all _ fun w => by
          have h := torusWalkMass_nonneg_le hwalk m g hg.le a w t.toNNReal
          rw [Real.norm_of_nonneg h.1]
          exact h.2))
  have hMass (t : ℝ) (ht : 0 ≤ t) : (∫ a, A t a ∂μ) ≤ 1 := by
    have h := torusWalkAverage_integral_eq_kernel hwalk hstation hg hsol t.toNNReal
    dsimp only at h
    change (∫ a, A t a ∂μ) = _ at h
    rw [h, Real.coe_toNNReal _ ht]
    exact ((hkernel L m g hg Ω P ξ φ hsol).2.2.2.1 t ht).2
  have hi : Integrable F (ν.prod μ) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hF.enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (-s * t)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hI := (hAi t).const_mul (Real.exp (-s * t))
        have hnon (a : TorusE L) : 0 ≤ F (t, a) := mul_nonneg (Real.exp_nonneg _) (h₀ t a)
        simp_rw [Real.enorm_eq_ofReal (hnon _)]
        rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnon), integral_const_mul]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left (hMass t ht.le) (Real.exp_nonneg _)).trans_eq (mul_one _)
      _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)
          (ae_of_all _ fun _ => Real.exp_nonneg _)]
        exact ENNReal.ofReal_lt_top
  exact hi

/-- At every positive screening rate the time integral of the conditional
variation is finite for Gibbs-almost every initial state. -/
public theorem torusWalkAverage_screen_integrable_ae (hwalk : WalkBounds.Stmt)
    (hkernel : KernelTorus.Stmt) (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ a ∂HelfferSjostrand.gibbs (torusPot L m g),
      IntegrableOn (fun t => Real.exp (-s * t) * torusWalkAverage m g hg.le t.toNNReal a) (Ioi 0) := by
  let : IsProbabilityMeasure (HelfferSjostrand.gibbs (torusPot L m g)) :=
    isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  exact (torusWalkAverage_screen_integrable_prod hwalk hkernel hstation hg hsol hs).prod_left_ae

end Phi44.Proofs.LocalApprox
