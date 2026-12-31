module

public import Phi44.Statements.S1011.OneLink
import Phi44.Proofs.S1011.Link.Bound
import Phi44.Proofs.S1011.Link.Kernel
import Phi44.Proofs.S1011.Link.PhaseDensity
import Phi44.Proofs.S1011.Link.Score
public import Phi44.Proofs.S1011.Link.Stationary
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Coupling the quarter-period position with the initial velocity

The first coordinate is the position at the quarter period. The second is
the mean plus the initial velocity. The cost is bounded by the stationary
directional force, with no initial-position error term.
-/

public section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal Matrix MatrixOrder ContDiff

namespace Phi44.Proofs.Link

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def dotCLM (v : X → ℝ) : (X → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj i

omit [DecidableEq X] in
private theorem dotCLM_apply (v x : X → ℝ) : dotCLM v x = v ⬝ᵥ x := by
  simp only [dotCLM, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    dotProduct]

private theorem pair_quarter {S : Matrix X X ℝ} (hS : S.PosDef) {V : (X → ℝ) → ℝ}
    (hV : ContDiff ℝ ∞ V) (a v : X → ℝ) {γ : ℝ → Phase X}
    (hγ : ∀ t ∈ Icc 0 (Real.pi / 2), HasDerivAt γ
      (CFC.sqrt S *ᵥ (γ t).2, -(CFC.sqrt S *ᵥ coordinateGradient (linkEnergy S V a) (γ t).1)) t) :
    v ⬝ᵥ ((γ (Real.pi / 2)).1 - (a + CFC.sqrt S *ᵥ (γ 0).2)) =
      -(∫ t in (0 : ℝ)..Real.pi / 2, Real.cos t *
        ((S *ᵥ v) ⬝ᵥ coordinateGradient V (γ t).1)) := by
  let L := CFC.sqrt S
  let x (t : ℝ) := v ⬝ᵥ ((γ t).1 - a)
  let p (t : ℝ) := v ⬝ᵥ (L *ᵥ (γ t).2)
  let force (t : ℝ) := (S *ᵥ v) ⬝ᵥ coordinateGradient V (γ t).1
  have hx (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : HasDerivAt x (p t) t := by
    have H := (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have H' : HasDerivAt (fun s => (γ s).1 - a) (L *ᵥ (γ t).2) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using H.sub_const a
    simpa only [Function.comp_def, dotCLM_apply, x, p] using
      (dotCLM v).hasFDerivAt.comp_hasDerivAt t H'
  have hp (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : HasDerivAt p (-x t - force t) t := by
    have H := (ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have H' : HasDerivAt (fun s => (γ s).2)
        (-(L *ᵥ coordinateGradient (linkEnergy S V a) (γ t).1)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using H
    have hv := hasDerivAt_velocity (x := fun s => (γ s).1) (p := fun s => (γ s).2)
      (a := a) (V := V) hS (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
      (hV.differentiable (by simp) _) H'
    have hv' := (dotCLM v).hasFDerivAt.comp_hasDerivAt t hv
    have he : v ⬝ᵥ (S *ᵥ coordinateGradient V (γ t).1) = force t := by
      unfold force
      rw [hS.isHermitian.isSymm.dotProduct_mulVec_comm, dotProduct_comm]
    simpa only [Function.comp_def, dotCLM_apply, p, x, dotProduct_sub, dotProduct_neg, he] using hv'
  have hforce : ContinuousOn force (Icc 0 (Real.pi / 2)) := by
    have hγc : ContinuousOn (fun s => (γ s).1) (Icc 0 (Real.pi / 2)) :=
      continuous_fst.comp_continuousOn (fun s hs => (hγ s hs).continuousAt.continuousWithinAt)
    have h := (dotCLM (S *ᵥ v)).continuous.comp_continuousOn
      ((contDiff_coordinateGradient hV).continuous.comp_continuousOn hγc)
    simpa only [Function.comp_def, dotCLM_apply] using h
  have H := quarterPeriod hx hp hforce
  have he : v ⬝ᵥ ((γ (Real.pi / 2)).1 - (a + CFC.sqrt S *ᵥ (γ 0).2)) =
      x (Real.pi / 2) - p 0 := by
    unfold x p L
    rw [dotProduct_sub, dotProduct_add, dotProduct_sub]
    ring
  exact he.trans H

private noncomputable def canonicalKernel (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) : Kernel (X → ℝ) (Phase X) :=
  (positionKernel S V hV).prod (Kernel.const _ (centredGaussian (1 : Matrix X X ℝ)))

private instance (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (hV : Measurable V) :
    IsMarkovKernel (canonicalKernel S V hV) := by
  unfold canonicalKernel
  infer_instance

private theorem canonicalKernel_apply (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (a : X → ℝ) :
    canonicalKernel S V hV a =
      (positionKernel S V hV a).prod (centredGaussian (1 : Matrix X X ℝ)) := by
  simp only [canonicalKernel, Kernel.prod_apply, Kernel.const_apply]

private theorem gaussian_of_kernel (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (a : X → ℝ) :
    (canonicalKernel S V hV a).map (fun p => CFC.sqrt S *ᵥ p.2) = centredGaussian S := by
  have hm : Measurable (fun p : X → ℝ => CFC.sqrt S *ᵥ p) := by
    simpa only [← mulVecCLM_apply] using (mulVecCLM (CFC.sqrt S)).continuous.measurable
  change (canonicalKernel S V hV a).map ((fun p => CFC.sqrt S *ᵥ p) ∘ Prod.snd) = _
  rw [← Measure.map_map hm measurable_snd, canonicalKernel_apply, Measure.map_snd_prod,
    measure_univ, one_smul, centredGaussian_map_sqrt]

private noncomputable def forceCost (V : (X → ℝ) → ℝ) (u x : X → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((u ⬝ᵥ coordinateGradient V x) ^ 2)

private theorem measurable_forceCost {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) (u : X → ℝ) :
    Measurable (forceCost V u) := by
  unfold forceCost
  simpa only [Function.comp_def, dotCLM_apply] using
    (((dotCLM u).continuous.measurable.comp
      (contDiff_coordinateGradient hV).continuous.measurable).pow_const 2).ennreal_ofReal

private noncomputable def initialPhaseMeasure (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hV : Measurable V) (ρ : Measure (X → ℝ)) : Measure ((X → ℝ) × Phase X) :=
  ρ ⊗ₘ canonicalKernel S V hV

private theorem lintegral_position (S : Matrix X X ℝ) {V : (X → ℝ) → ℝ}
    (hV : Measurable V) {ρ : Measure (X → ℝ)} [IsProbabilityMeasure ρ]
    (hGibbs : ∀ᵐ a ∂ρ, HasGibbsDensity (linkEnergy S V a))
    {F : (X → ℝ) × Phase X → Phase X} (hF : Measurable F)
    (hstat : ∀ a, HasGibbsDensity (linkEnergy S V a) →
      MeasurePreserving (fun z => F (a, z))
        ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ)))
        ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ))))
    {g : (X → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ q, g (F q).1 ∂initialPhaseMeasure S V hV ρ) =
      ∫⁻ a, ∫⁻ x, g x ∂linkLaw S V a ∂ρ := by
  have hm : Measurable (fun q => g (F q).1) := hg.comp (measurable_fst.comp hF)
  rw [initialPhaseMeasure, Measure.lintegral_compProd hm]
  apply lintegral_congr_ae
  filter_upwards [hGibbs] with a ha
  rw [canonicalKernel_apply, positionKernel_apply S V hV a ha]
  have hgf : Measurable (fun z : Phase X => g z.1) := hg.comp measurable_fst
  rw [← lintegral_map hgf (hstat a ha).measurable, (hstat a ha).map_eq,
    ← lintegral_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private theorem lintegral_initial_position (S : Matrix X X ℝ) {V : (X → ℝ) → ℝ}
    (hV : Measurable V) {ρ : Measure (X → ℝ)} [IsProbabilityMeasure ρ]
    (hGibbs : ∀ᵐ a ∂ρ, HasGibbsDensity (linkEnergy S V a))
    {g : (X → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ q, g q.2.1 ∂initialPhaseMeasure S V hV ρ) =
      ∫⁻ a, ∫⁻ x, g x ∂linkLaw S V a ∂ρ :=
  lintegral_position S hV hGibbs measurable_snd
    (fun a _ => MeasurePreserving.id ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ)))) hg

private noncomputable def scoreSize (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (ρ : Measure (X → ℝ)) : ℝ≥0∞ :=
  ⨆ (u : X → ℝ) (_ : ∑ i, u i ^ 2 = 1),
    (∫⁻ a, ∫⁻ x, forceCost V u x ∂linkLaw S V a ∂ρ) ^ (1 / 2 : ℝ)

private theorem directional_score (S : Matrix X X ℝ) (hS : S.PosDef)
    {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V)
    {ρ : Measure (X → ℝ)} [IsProbabilityMeasure ρ]
    (hGibbs : ∀ᵐ a ∂ρ, HasGibbsDensity (linkEnergy S V a))
    {c : ℝ} (hc : 0 ≤ c) (hform : FormLE S (c • (1 : Matrix X X ℝ))) (v : X → ℝ) :
    (∫⁻ a, ∫⁻ x, forceCost V (S *ᵥ v) x ∂linkLaw S V a ∂ρ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal c * scoreSize S V ρ * ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2)) := by
  let μ := initialPhaseMeasure S V hV.continuous.measurable ρ
  have hm (u : X → ℝ) := lintegral_initial_position S hV.continuous.measurable hGibbs
    (measurable_forceCost hV u)
  have hg := (contDiff_coordinateGradient hV).continuous.measurable.comp
    (measurable_snd.fst : Measurable (fun q : (X → ℝ) × Phase X => q.2.1))
  have hs := score_direction_le μ hg (S *ᵥ v)
  change (∫⁻ q, forceCost V (S *ᵥ v) q.2.1 ∂μ) ^ (1 / 2 : ℝ) ≤
    ENNReal.ofReal (Real.sqrt (∑ i, (S *ᵥ v) i ^ 2)) *
      ⨆ (u : X → ℝ) (_ : ∑ i, u i ^ 2 = 1),
        (∫⁻ q, forceCost V u q.2.1 ∂μ) ^ (1 / 2 : ℝ) at hs
  simp only [μ, hm] at hs
  change _ ≤ ENNReal.ofReal (Real.sqrt _) * scoreSize S V ρ at hs
  have hn := Real.sqrt_le_sqrt (sum_sq_mulVec_le hS.posSemidef hc hform v)
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at hn
  refine hs.trans ?_
  calc
    _ ≤ ENNReal.ofReal (c * Real.sqrt (∑ i, v i ^ 2)) * scoreSize S V ρ :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hn) _
    _ = _ := by rw [ENNReal.ofReal_mul hc, mul_right_comm]

private noncomputable def pairCost (v : X → ℝ) (p : Phase X) : ℝ≥0∞ :=
  ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2)

omit [DecidableEq X] in
private theorem measurable_pairCost (v : X → ℝ) : Measurable (pairCost v) := by
  unfold pairCost
  simpa only [Function.comp_def, dotCLM_apply, Pi.sub_apply] using
    (((dotCLM v).continuous.measurable.comp
      (measurable_fst.sub measurable_snd : Measurable (fun p : Phase X => p.1 - p.2))).pow_const
        2).ennreal_ofReal

private theorem lintegral_endpoint (S : Matrix X X ℝ) {V : (X → ℝ) → ℝ}
    (hV : Measurable V) (ρ : Measure (X → ℝ)) [IsProbabilityMeasure ρ]
    {F : (X → ℝ) × Phase X → Phase X} (hF : Measurable F) {g : Phase X → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ a, ∫⁻ p, g p ∂mapWithMean (canonicalKernel S V hV) F a ∂ρ) =
      ∫⁻ q, g (F q) ∂initialPhaseMeasure S V hV ρ := by
  have hm : Measurable (fun q => g (F q)) := hg.comp hF
  rw [initialPhaseMeasure, Measure.lintegral_compProd hm]
  refine lintegral_congr fun a => ?_
  have hFa : Measurable (fun z => F (a, z)) := hF.comp measurable_prodMk_left
  rw [mapWithMean_apply _ hF, lintegral_map hg hFa]

private theorem endpoint_fst (S : Matrix X X ℝ) {V : (X → ℝ) → ℝ}
    (hV : Measurable V) {a : X → ℝ} (ha : HasGibbsDensity (linkEnergy S V a))
    {F : (X → ℝ) × Phase X → Phase X} (hF : Measurable F)
    {G : Phase X → Phase X}
    (hG : MeasurePreserving G
      ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ)))
      ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ))))
    (he : ∀ z, (F (a, z)).1 = (G z).1) :
    ((mapWithMean (canonicalKernel S V hV) F) a).map Prod.fst = linkLaw S V a := by
  have he' : Prod.fst ∘ (fun z => F (a, z)) = Prod.fst ∘ G := funext he
  have hFa : Measurable (fun z => F (a, z)) := hF.comp measurable_prodMk_left
  rw [mapWithMean_apply _ hF, Measure.map_map measurable_fst hFa,
    he', ← Measure.map_map measurable_fst hG.measurable, canonicalKernel_apply,
    positionKernel_apply S V hV a ha, hG.map_eq, Measure.map_fst_prod, measure_univ, one_smul]

private theorem endpoint_snd (S : Matrix X X ℝ) {V : (X → ℝ) → ℝ}
    (hV : Measurable V) (a : X → ℝ)
    {F : (X → ℝ) × Phase X → Phase X} (hF : Measurable F)
    (he : ∀ z, (F (a, z)).2 = a + CFC.sqrt S *ᵥ z.2) :
    ((mapWithMean (canonicalKernel S V hV) F) a).map (fun p => p.2 - a) = centredGaussian S := by
  have he' : (fun p : Phase X => p.2 - a) ∘ (fun z => F (a, z)) =
      (fun z : Phase X => CFC.sqrt S *ᵥ z.2) := by
    funext z
    change (F (a, z)).2 - a = _
    rw [he z, add_sub_cancel_left]
  have hFa : Measurable (fun z => F (a, z)) := hF.comp measurable_prodMk_left
  rw [mapWithMean_apply _ hF, Measure.map_map (by fun_prop) hFa,
    he', gaussian_of_kernel S V hV a]

private theorem endpoint_bound (S : Matrix X X ℝ) (hS : S.PosDef)
    {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V)
    {ρ : Measure (X → ℝ)} [IsProbabilityMeasure ρ]
    (hGibbs : ∀ᵐ a ∂ρ, HasGibbsDensity (linkEnergy S V a))
    {α : (X → ℝ) → Phase X → ℝ → Phase X}
    (hα : ∀ a z, α a z 0 = z ∧ ∀ t ∈ Icc 0 (Real.pi / 2), HasDerivAt (α a z)
      (CFC.sqrt S *ᵥ (α a z t).2,
       -(CFC.sqrt S *ᵥ coordinateGradient (linkEnergy S V a) (α a z t).1)) t)
    (hm : Measurable (fun p : Icc (0 : ℝ) (Real.pi / 2) × ((X → ℝ) × Phase X) =>
      α p.2.1 p.2.2 p.1))
    (hstat : ∀ a, HasGibbsDensity (linkEnergy S V a) → ∀ t ∈ Icc 0 (Real.pi / 2),
      MeasurePreserving (fun z => α a z t)
        ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ)))
        ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ))))
    {F : (X → ℝ) × Phase X → Phase X}
    (he : ∀ q, F q = ((α q.1 q.2 (Real.pi / 2)).1, q.1 + CFC.sqrt S *ᵥ q.2.2))
    (v : X → ℝ) :
    (∫⁻ q, pairCost v (F q) ∂initialPhaseMeasure S V hV.continuous.measurable ρ) ≤
      ∫⁻ a, ∫⁻ x, forceCost V (S *ᵥ v) x ∂linkLaw S V a ∂ρ := by
  let T := Real.pi / 2
  let clip := Set.projIcc (0 : ℝ) T Real.pi_div_two_pos.le
  let μ := initialPhaseMeasure S V hV.continuous.measurable ρ
  have : SFinite μ := by unfold μ initialPhaseMeasure; infer_instance
  let γ (p : ℝ × ((X → ℝ) × Phase X)) := α p.2.1 p.2.2 (clip p.1)
  have hclip : Measurable clip := (continuous_projIcc (h := Real.pi_div_two_pos.le)).measurable
  have hc : Measurable γ :=
    hm.comp ((hclip.comp measurable_fst).prodMk measurable_snd)
  let force (p : ℝ × ((X → ℝ) × Phase X)) :=
    (S *ᵥ v) ⬝ᵥ coordinateGradient V (γ p).1
  have hforce : Measurable force := by
    simpa only [Function.comp_def, dotCLM_apply] using
      (dotCLM (S *ᵥ v)).continuous.measurable.comp
        ((contDiff_coordinateGradient hV).continuous.measurable.comp hc.fst)
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) (q : (X → ℝ) × Phase X) :
      γ (t, q) = α q.1 q.2 t := by simp only [γ, clip, Set.projIcc_of_mem _ ht]
  have hcont (q : (X → ℝ) × Phase X) :
      ContinuousOn (fun t => force (t, q)) (Icc 0 T) := by
    have H : ContinuousOn (α q.1 q.2) (Icc 0 T) :=
      fun t ht => ((hα q.1 q.2).2 t ht).continuousAt.continuousWithinAt
    have J := (dotCLM (S *ᵥ v)).continuous.comp_continuousOn
      ((contDiff_coordinateGradient hV).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn H))
    refine J.congr fun t ht => ?_
    simp only [Function.comp_def, dotCLM_apply, force, heq t ht q]
  have hstation (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ q, ENNReal.ofReal (force (t, q) ^ 2) ∂μ) ≤
        ∫⁻ a, ∫⁻ x, forceCost V (S *ᵥ v) x ∂linkLaw S V a ∂ρ := by
    have ht' := Ioc_subset_Icc_self ht
    have hF : Measurable (fun q : (X → ℝ) × Phase X => α q.1 q.2 t) :=
      hm.comp (measurable_const.prodMk measurable_id :
        Measurable (fun q : (X → ℝ) × Phase X => ((⟨t, ht'⟩ : Icc 0 T), q)))
    have hh := lintegral_position S hV.continuous.measurable hGibbs hF
      (fun a ha => hstat a ha t ht') (measurable_forceCost hV (S *ᵥ v))
    refine le_of_eq ?_
    convert hh using 1
    apply lintegral_congr
    intro q
    simp only [force, heq t ht' q, forceCost]
  refine Eq.trans_le ?_ (lintegral_quarterPeriod_le μ hforce hcont hstation)
  apply lintegral_congr
  intro q
  have hh := pair_quarter hS hV q.1 v (γ := α q.1 q.2) (hα q.1 q.2).2
  rw [(hα q.1 q.2).1] at hh
  rw [pairCost, he q, hh, neg_sq]
  congr 2
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_div_two_pos.le] at ht
  simp only [force, heq t ht q]

/-- The preconditioned quarter-period coupling satisfies the directional force bound
uniformly in the covariance bound and the test vector. -/
theorem exists_quarter_coupling (S : Matrix X X ℝ) (hS : S.PosDef)
    {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) {k : ℝ} (hfloor : HessianGE (-k) V)
    (ρ : Measure (X → ℝ)) [IsProbabilityMeasure ρ]
    (hGibbs : ∀ᵐ a ∂ρ, HasGibbsDensity (linkEnergy S V a)) :
    ∃ κ : Kernel (X → ℝ) (Phase X), IsMarkovKernel κ ∧
      (∀ᵐ a ∂ρ, (κ a).map Prod.fst = linkLaw S V a) ∧
      (∀ a, (κ a).map (fun p => p.2 - a) = centredGaussian S) ∧
      ∀ c : ℝ, 0 ≤ c → FormLE S (c • (1 : Matrix X X ℝ)) → ∀ v : X → ℝ,
        let s : ℝ≥0∞ := ⨆ (u : X → ℝ) (_ : ∑ i, u i ^ 2 = 1),
          (∫⁻ a, ∫⁻ x, ENNReal.ofReal ((∑ i, u i * sitePartial i V x) ^ 2)
            ∂linkLaw S V a ∂ρ) ^ (1 / 2 : ℝ)
        (∫⁻ a, ∫⁻ p, ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2) ∂κ a ∂ρ) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal c * s * ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2)) := by
  let T := Real.pi / 2
  obtain ⟨α, hα, hm, hstat⟩ := exists_stationary_link_flow S hS hV hfloor Real.pi_div_two_pos.le
  have hT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr Real.pi_div_two_pos.le
  let F (q : (X → ℝ) × Phase X) : Phase X :=
    ((α q.1 q.2 T).1, q.1 + CFC.sqrt S *ᵥ q.2.2)
  have hαm : Measurable (fun q : (X → ℝ) × Phase X => α q.1 q.2 T) :=
    hm.comp (measurable_const.prodMk measurable_id : Measurable
      (fun q : (X → ℝ) × Phase X => ((⟨T, hT⟩ : Icc 0 T), q)))
  have hF : Measurable F := by
    unfold F
    simp only [← mulVecCLM_apply]
    have hL := (mulVecCLM (CFC.sqrt S)).continuous.measurable
    fun_prop
  let κ := mapWithMean (canonicalKernel S V hV.continuous.measurable) F
  refine ⟨κ, isMarkovKernel_mapWithMean _ hF, ?_, ?_, fun c hc hform v => ?_⟩
  · exact hGibbs.mono fun a ha =>
      endpoint_fst S hV.continuous.measurable ha hF (hstat a ha T hT) (fun _ => rfl)
  · exact fun a => endpoint_snd S hV.continuous.measurable a hF (fun _ => rfl)
  · change (∫⁻ a, ∫⁻ p, pairCost v p ∂κ a ∂ρ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal c * scoreSize S V ρ * ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2))
    rw [lintegral_endpoint S hV.continuous.measurable ρ hF (measurable_pairCost v)]
    have hb := endpoint_bound S hS hV hGibbs hα hm hstat (F := F) (fun _ => rfl) v
    exact (ENNReal.rpow_le_rpow hb (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (directional_score S hS hV hGibbs hc hform v)

end Phi44.Proofs.Link
