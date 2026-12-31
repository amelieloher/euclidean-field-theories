module

public import Phi44.Proofs.S1314.LocalApprox.Coupling
public import Phi44.Proofs.S1314.LocalApprox.MeanMass
import Phi44.Proofs.S1314.LocalApprox.MassComparison
import Phi44.Proofs.S1314.LocalApprox.WalkAveraging
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity

/-!
The walk comparison at paper line 4983, averaged over the coupled
torus and box drivers.
-/

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

variable {L ρ : ℕ} [NeZero L]

private theorem measurable_coupled_initial :
    Measurable (coupledBoxInitial (L := L) (ρ := ρ)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun j => (PiLp.continuous_apply 2 _ (toTorusSite L j.1)).measurable)

private theorem measurable_coupled_driver (hL : 2 * ρ < L) :
    Measurable (coupledBoxDriver hL) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.2
  intro j
  exact measurable_const.fun_mul (Wiener.measurable_eval_coord t (boxEmbedding hL j))

private theorem boxWalkMass_continuous_initial (hwalk : WalkBounds.Stmt)
    (ρ : ℕ) (mb g : ℝ) (hg : 0 ≤ g) (w : BoxDriver ρ) (t : ℝ) :
    Continuous (fun a => boxWalkMass ρ mb g hg a w t) := by
  have hc := continuous_boxWalkAverage_initial (m := mb) (g := g) (hg := hg) hwalk
    (Measure.dirac w) t
  simpa only [boxWalkAverage, integral_dirac] using hc

private theorem aemeasurable_uncurry_of_continuous_sections {X W : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : X → W → ℝ) (hc : ∀ w, Continuous fun a => F a w)
    (hm : ∀ a, AEMeasurable (F a) ν) :
    AEMeasurable (Function.uncurry F) (μ.prod ν) := by
  classical
  let A (n : ℕ) : SimpleFunc X X := stronglyMeasurable_id.approx n
  let U (n : ℕ) (i : (A n).range) (w : W) := (hm i).mk (F i) w
  have hmU (n : ℕ) : Measurable (Function.uncurry (U n)) :=
    measurable_from_prod_countable_right (fun i => (hm i).measurable_mk)
  let V (n : ℕ) (p : X × W) := U n ⟨A n p.1, SimpleFunc.mem_range_self _ _⟩ p.2
  have hmV (n : ℕ) : Measurable (V n) := (hmU n).comp
    ((((A n).measurable.comp measurable_fst).subtype_mk).prodMk measurable_snd)
  have he : ∀ᵐ w ∂ν, ∀ n : ℕ, ∀ i : (A n).range, U n i w = F i w :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => (hm i).ae_eq_mk.symm
  have hf : MeasurePreserving (Prod.snd : X × W → W) (μ.prod ν) ν :=
    ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  refine aemeasurable_of_tendsto_metrizable_ae' (fun n => (hmV n).aemeasurable) ?_
  filter_upwards [hf.quasiMeasurePreserving.tendsto_ae.eventually he] with p hp
  have ht := ((hc p.2).tendsto p.1).comp (stronglyMeasurable_id.tendsto_approx p.1)
  exact ht.congr (fun n => (hp n ⟨A n p.1, SimpleFunc.mem_range_self _ _⟩).symm)

private theorem boxWalkMass_abs_le (hwalk : WalkBounds.Stmt)
    (ρ : ℕ) (mb g : ℝ) (hg : 0 ≤ g) (a : BoxE (box ρ)) (w : BoxDriver ρ) (t : ℝ≥0) :
    ‖boxWalkMass ρ mb g hg a w t‖ ≤ Real.exp (|mb| * (t : ℝ)) := by
  have h := hwalk.2.2.1 ρ mb (fun s y => mb + 3 * g * boxFlow ρ mb g hg a w s y ^ 2)
    (boxVariation ρ mb g hg a w)
    (fun y => continuous_const.add (continuous_const.mul
      ((continuous_boxFlow ρ mb g hg a w y).pow 2)))
    (fun s y => le_add_of_nonneg_right (by positivity))
    (isBoxWalkSolution_boxVariation ρ mb g hg a w) t t.2
  rw [boxWalkMass, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => (h.1 y).1)]
  exact h.2

private theorem measurable_potential_difference (hL : 2 * ρ < L) (mb m g : ℝ)
    (hg : 0 ≤ g) (y : Site) :
    Measurable (fun p : ℝ × (TorusE L × Wiener.WienerPath (TorusSite L)) =>
      m + 3 * g * periodicTorusPath m g hg p.2.1 p.2.2 p.1 y ^ 2 -
      (mb + 3 * g * boxFlow ρ mb g hg (coupledBoxInitial p.2.1) (coupledBoxDriver hL p.2.2) p.1 y ^ 2)) := by
  let U (s : ℝ) (p : TorusE L × Wiener.WienerPath (TorusSite L)) :=
    boxFlow ρ mb g hg (coupledBoxInitial p.1) (coupledBoxDriver hL p.2) s y
  let V (s : ℝ) (p : TorusE L × Wiener.WienerPath (TorusSite L)) :=
    periodicTorusPath m g hg p.1 p.2 s y
  have hmV (s : ℝ) : Measurable (V s) :=
    (PiLp.continuous_apply 2 _ (toTorusSite L y)).measurable.comp
      (continuous_torusPath m g hg s.toNNReal).measurable
  have hmU (s : ℝ) : Measurable (U s) := by
    by_cases hy : y ∈ box ρ
    · have hC := continuous_gradientDiffusionPath_eval (boxPotential (S := box ρ) mb g)
        (contDiff_boxPotential mb g) (-mb) (boxPotential_hess mb g hg) s.toNNReal
      dsimp only [U]
      simp only [boxFlow, boxExtend, dite_eq_left hy]
      exact (PiLp.continuous_apply 2 _ ⟨y, hy⟩).measurable.comp (hC.measurable.comp
        ((measurable_coupled_initial (L := L) (ρ := ρ) |>.comp measurable_fst).prodMk
          ((measurable_coupled_driver hL).comp measurable_snd)))
    · simp only [U, boxFlow, boxExtend, dite_eq_right hy]
      exact measurable_const
  have hV : Measurable (Function.uncurry V) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => continuous_periodicTorusPath_time m g hg p.1 p.2 y) hmV
  have hU : Measurable (Function.uncurry U) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => continuous_boxFlow ρ mb g hg _ _ y) hmU
  exact (measurable_const.fun_add (measurable_const.fun_mul (hV.pow_const 2))).fun_sub
    (measurable_const.fun_add (measurable_const.fun_mul (hU.pow_const 2)))

/-- For bounded times the (L^2) conditional walk error is controlled by the
(L^1) potential error in the inner box and the probability of exit. -/
public theorem coupled_walk_error_L2 (hwalk : WalkBounds.Stmt) (hL : 2 * ρ + 2 < L)
    {k : ℕ} (hk : k ≤ ρ) (mb m g : ℝ) (hg : 0 < g) (t : ℝ≥0) {B : ℝ≥0∞}
    (hB : ∀ s ∈ Icc 0 (t : ℝ), ∀ y ∈ (box ρ).filter (fun y => siteDistOne y 0 ≤ k),
      eLpNorm (fun p : TorusE L × Wiener.WienerPath (TorusSite L) =>
        m + 3 * g * periodicTorusPath m g hg.le p.1 p.2 s y ^ 2 -
        (mb + 3 * g * boxFlow ρ mb g hg.le (coupledBoxInitial p.1)
          (coupledBoxDriver (by omega : 2 * ρ < L) p.2) s y ^ 2)) 1
        ((HelfferSjostrand.gibbs (torusPot L m g)).prod (Wiener.wienerMeasure (TorusSite L))) ≤ B) :
    let μ := HelfferSjostrand.gibbs (torusPot L m g)
    let ν := (Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w)
    eLpNorm (fun a => torusWalkAverage m g hg.le t a -
      boxWalkAverage ρ mb g hg.le ν (coupledBoxInitial a) t) 2 μ ^ 2 ≤
        ENNReal.ofReal (Real.exp (|m| * t) + Real.exp (|mb| * t)) *
        (ENNReal.ofReal (Real.exp ((|m| + |mb|) * t)) *
          (ENNReal.ofReal t * B + ENNReal.ofReal (2 * expTail t k))) := by
  let μ := HelfferSjostrand.gibbs (torusPot L m g)
  let W := Wiener.wienerMeasure (TorusSite L)
  let ν := (Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w)
  let Ω := TorusE L × Wiener.WienerPath (TorusSite L)
  let P := μ.prod W
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.prod W))
  have hL' : 2 * ρ < L := by omega
  let wB := coupledBoxDriver hL'
  have hwB : Measurable wB := measurable_coupled_driver hL'
  have hν : W.map wB = ν := map_coupledBoxDriver hL'
  let X (p : Ω) := torusWalkMass m g hg.le t p.1 p.2
  let Y (p : Ω) := boxWalkMass ρ mb g hg.le (coupledBoxInitial p.1) (wB p.2) t
  let J (p : Ω) := X p - Y p
  let F (s : ℝ) (p : Ω) (y : Site) := m + 3 * g * periodicTorusPath m g hg.le p.1 p.2 s y ^ 2 -
    (mb + 3 * g * boxFlow ρ mb g hg.le (coupledBoxInitial p.1) (wB p.2) s y ^ 2)
  let S := (box ρ).filter (fun y => siteDistOne y 0 ≤ k)
  have hX : Measurable X := measurable_torusWalkMass_uncurry m g hg.le t
  have hYsec (a : TorusE L) : AEMeasurable (fun w => Y (a, w)) W := by
    let : IsProbabilityMeasure ν := hν ▸ inferInstanceAs (IsProbabilityMeasure (W.map wB))
    have hi := integrable_boxWalkMass (m := mb) (g := g) (hg := hg.le) hwalk ν (coupledBoxInitial a) t
    rw [← hν] at hi
    exact (hi.comp_measurable hwB).aemeasurable
  have hY : AEMeasurable Y P :=
    aemeasurable_uncurry_of_continuous_sections (fun a w => Y (a, w))
      (fun w => (boxWalkMass_continuous_initial hwalk ρ mb g hg.le (wB w) t).comp
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j : box ρ => PiLp.continuous_apply 2 _ (toTorusSite L j.1)))) hYsec
  have hJ : AEMeasurable J P := hX.aemeasurable.fun_sub hY
  let D := Real.exp (|m| * t) + Real.exp (|mb| * t)
  have hXD (p : Ω) : ‖X p‖ ≤ Real.exp (|m| * t) := by
    have hh := torusWalkMass_nonneg_le hwalk m g hg.le p.1 p.2 t
    change ‖torusWalkMass m g hg.le t p.1 p.2‖ ≤ _
    rw [Real.norm_of_nonneg hh.1]
    exact hh.2
  have hYD (p : Ω) : ‖Y p‖ ≤ Real.exp (|mb| * t) :=
    boxWalkMass_abs_le hwalk ρ mb g hg.le _ _ t
  have hJD (p : Ω) : ‖J p‖ ≤ D := (norm_sub_le _ _).trans (add_le_add (hXD p) (hYD p))
  have hdiff (a : TorusE L) :
      (∫ w, J (a, w) ∂W) = torusWalkAverage m g hg.le t a -
        boxWalkAverage ρ mb g hg.le ν (coupledBoxInitial a) t := by
    have hXi : Integrable (fun w => X (a, w)) W :=
      (integrable_const _).mono' (hX.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun w => hXD (a, w))
    have hYi : Integrable (fun w => Y (a, w)) W :=
      (integrable_const _).mono' (hYsec a).aestronglyMeasurable
        (ae_of_all _ fun w => hYD (a, w))
    let : IsProbabilityMeasure ν := hν ▸ inferInstanceAs (IsProbabilityMeasure (W.map wB))
    have hbox := integrable_boxWalkMass (m := mb) (g := g) (hg := hg.le) hwalk ν (coupledBoxInitial a) t
    change (∫ w, X (a, w) - Y (a, w) ∂W) = _
    rw [integral_sub hXi hYi]
    congr 1
    unfold boxWalkAverage
    rw [← hν, integral_map hwB.aemeasurable (hν.symm ▸ hbox.aestronglyMeasurable)]
  have hJ₂ := conditional_walk_error_L2 (μ := μ) (ν := W) J hJ hJD
  simp_rw [hdiff] at hJ₂
  refine hJ₂.trans ?_
  have hC (ω : Ω) (y : Site) : Continuous (fun s => F s ω y) :=
    (continuous_const.add (continuous_const.mul ((continuous_periodicTorusPath_time m g hg.le
      ω.1 ω.2 y).pow 2))).sub (continuous_const.add (continuous_const.mul
        ((continuous_boxFlow ρ mb g hg.le (coupledBoxInitial ω.1) (wB ω.2) y).pow 2)))
  let I (ω : Ω) := ∫ s in (0 : ℝ)..(t : ℝ), ∑ y ∈ S, walkKernel s y * |F s ω y|
  have hI : eLpNorm I 1 P ≤ ENNReal.ofReal t * B :=
    averaged_walk_potential_error t.2 S F
      (measurable_potential_difference hL' mb m g hg.le) hC hB
  have hT : 0 ≤ expTail t k := tsum_nonneg fun _ => by split <;> positivity
  have hbound (p : Ω) :
      ‖J p‖ ≤ Real.exp ((|m| + |mb|) * t) * (I p + 2 * expTail t k) := by
    rw [Real.norm_eq_abs]
    exact torusWalkMass_sub_boxWalkMass_le hwalk hL hk m mb g hg.le
      p.1 (coupledBoxInitial p.1) p.2 (wB p.2) t
  have hJ₁ : eLpNorm J 1 P ≤
      ENNReal.ofReal (Real.exp ((|m| + |mb|) * t)) *
        (ENNReal.ofReal t * B + ENNReal.ofReal (2 * expTail t k)) := by
    refine (eLpNorm_mono_ae_real hJ.aestronglyMeasurable (ae_of_all _ hbound)).trans ?_
    change eLpNorm (Real.exp ((|m| + |mb|) * t) • (fun p => I p + 2 * expTail t k)) 1 P ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.exp_nonneg _)]
    refine mul_le_mul_right ((eLpNorm_add_le (p := 1) le_rfl).trans ?_) _
    rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal (by positivity)]
    exact add_le_add_left hI _
  exact mul_le_mul_right hJ₁ _

end Phi44.Proofs.LocalApprox
