module

public import KPZ.Proofs.Sec06.Expansion.FreeLaw
public import KPZ.Proofs.Sec06.Expansion.CenteredAlgebra
import KPZ.Proofs.Sec05.Trial.Pair
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec06.Expansion.VariationTests
import KPZ.Proofs.Sec06.Expansion.TrialComparisonTools
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Free rows preserve the number of centred coordinates under the
independent Gaussian reference marginals (Step 5 of the proof of Theorem 6.4). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Foundations Trial

/-- The single-coordinate free reference on canonical torus representatives. -/
@[expose] public noncomputable def torusFreePositionLaw (l : ℝ≥0∞) (s : ℝ) : Measure Plane :=
  (freePositionLaw s).map (torusRepresentative l)

private theorem representative_measurable (l : ℝ≥0∞) : Measurable (torusRepresentative l) :=
  (measurable_pi_apply (0 : Fin 1)).comp
    ((torusPositionProjection_measurable l 1).comp (measurable_pi_iff.mpr fun _ => measurable_id))

public theorem torusFreePositionLaw_probability (l : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (torusFreePositionLaw l s) := by
  let _ := freePositionLaw_probability hs
  exact (Measure.isProbabilityMeasure_map_iff (representative_measurable l).aemeasurable).2 inferInstance

public theorem torusFreeTuple_product (l : ℝ≥0∞) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => freePositionLaw s)).map (projectPositions l) =
    Measure.pi (fun _ : Fin n => torusFreePositionLaw l s) := by
  have h (i : Fin n) : IsProbabilityMeasure (freePositionLaw s) := freePositionLaw_probability hs
  exact Measure.pi_map_pi (fun _ => (representative_measurable l).aemeasurable)

private theorem representative_eq_on_cell {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) : torusRepresentative l x = x := by
  have hL := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  apply PiLp.ext
  intro i
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hlt.ne).mp (hx i)
  have hlo : -(1/2:ℝ) ≤ x i/l.toReal :=
    (le_div_iff₀ hL).mpr (by linarith only [h, neg_abs_le (x i)])
  have hhi : x i/l.toReal < 1/2 :=
    (div_lt_iff₀ hL).mpr (by linarith only [h, le_abs_self (x i)])
  have he : ⌊x i/l.toReal+1/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  change x i - l.toReal*(⌊x i/l.toReal+1/2⌋ : ℝ) = x i
  rw [he,Int.cast_zero,mul_zero,sub_zero]

private noncomputable def coordinateTransfer (l : ℝ≥0∞) (r t : ℝ) : Kernel Plane Plane :=
  ((transferKernel l 1).comap (fun z => ((r,t),fun _ => z))
    (measurable_const.prodMk (measurable_pi_iff.mpr fun _ => measurable_id))).map (fun X => X 0)

private theorem coordinateTransfer_probability {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (r t : ℝ) : IsMarkovKernel (coordinateTransfer l r t) := by
  let _ := transferKernel_markov (zero_lt_one.trans_le hl) hlt 1
  constructor
  intro z
  rw [coordinateTransfer,Kernel.map_apply _ (measurable_pi_apply 0),Kernel.comap_apply]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).2
    inferInstance

private theorem coordinateTransfer_density {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r)
    (hrt : r < t) (z : Plane) :
    coordinateTransfer l r t z =
      (volume.restrict (cell l)).withDensity (fun y => ENNReal.ofReal (transferDensity l r t z y)) := by
  let p := (volume.restrict (cell l)).withDensity
    (fun y => ENNReal.ofReal (transferDensity l r t z y))
  have hm : Measurable (fun y => ENNReal.ofReal (transferDensity l r t z y)) :=
    (transfer_density_measurable r t z).ennreal_ofReal
  have hσ : IsProbabilityMeasure p := by
    constructor
    rw [show p = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact KPZ.Foundations.Killing.lintegral_transferDensity (zero_lt_one.trans_le hl) hlt hr hrt z
  rw [coordinateTransfer,Kernel.map_apply _ (measurable_pi_apply 0),Kernel.comap_apply,
    transferKernel_apply_of_pos hr hrt,volume_pi,cellPi,Measure.restrict_pi_pi]
  rw [← LocalTest.pi_withDensity _ _ (fun _ => hm)]
  change (Measure.pi (fun _ : Fin 1 => p)).map
    (MeasurableEquiv.piUnique (fun _ : Fin 1 => Plane)) = p
  exact (measurePreserving_piUnique (fun _ : Fin 1 => p)).map_eq

private theorem transferKernel_product {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) {n : ℕ} (X : Fin n → Plane) :
    transferKernel l n ((r,t),X) = Measure.pi (fun i => coordinateTransfer l r t (X i)) := by
  let _ := coordinateTransfer_probability hl hlt r t
  have hσ (i : Fin n) : SigmaFinite ((volume.restrict (cell l)).withDensity
      (fun y => ENNReal.ofReal (transferDensity l r t (X i) y))) :=
    coordinateTransfer_density hl hlt hr hrt (X i) ▸ inferInstanceAs
      (SigmaFinite (coordinateTransfer l r t (X i)))
  rw [transferKernel_apply_of_pos hr hrt,volume_pi,cellPi,Measure.restrict_pi_pi]
  simp_rw [coordinateTransfer_density hl hlt hr hrt]
  exact (LocalTest.pi_withDensity _ _ (fun i =>
    (transfer_density_measurable r t (X i)).ennreal_ofReal)).symm

private theorem coordinateTransfer_comp_free {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    coordinateTransfer l r t ∘ₘ torusFreePositionLaw l t = torusFreePositionLaw l r := by
  let κ := coordinateTransfer l r t
  let _ := coordinateTransfer_probability hl hlt r t
  have hτ (s : ℝ) (hs : 0 < s) : IsProbabilityMeasure (torusFreePositionLaw l s) :=
    torusFreePositionLaw_probability l hs
  ext S hS
  have hme (x : Plane) : Measurable fun X : Fin 1 → Plane => X 0 := measurable_pi_apply 0
  let f : (Fin 1 → Plane) → ℝ := ((fun X : Fin 1 → Plane => X 0) ⁻¹' S).indicator (fun _ => 1)
  have hf : Measurable f := measurable_one.indicator ((hme 0) hS)
  obtain ⟨hg,_⟩ := projected_unitTest hl hlt hf (fun X => by
    by_cases h : X 0 ∈ S <;> simp [f,h])
  let g := f ∘ projectPositions l
  let P (s : ℝ) := (Measure.pi (fun _ : Fin 1 => freePositionLaw s)).map (projectPositions l)
  have hheat := (freePositionTransfer l hl 1 r r t hr le_rfl hrt.le g hg.1 hg.2.1 hg.2.2).2.2.2.2.1
  change (∫ X, freeTransfer l r t g X ∂P t) = ∫ X, g X ∂P r at hheat
  have hconst : Measurable (fun x : Plane => fun _ : Fin 1 => x) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have hP (s : ℝ) (hs : 0 < s) :
      P s = (torusFreePositionLaw l s).map (fun x : Plane => fun _ : Fin 1 => x) := by
    unfold P
    rw [torusFreeTuple_product l hs]
    let _ := hτ s hs
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Plane)
    exact ((measurePreserving_piUnique (fun _ : Fin 1 => torusFreePositionLaw l s)).symm e).map_eq.symm
  have hg_row (x : Plane) :
      freeTransfer l r t g (fun _ : Fin 1 => x) = (κ x).real S := by
    rw [← transferKernel_integral hr g hg.1,transferKernel_product hl hlt hr hrt]
    let _ := coordinateTransfer_probability hl hlt r t
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Plane)
    have h := (measurePreserving_piUnique (fun _ : Fin 1 => κ x)).symm e
    rw [← h.integral_comp']
    change (∫ y, (S.indicator (fun _ => (1:ℝ))) (torusRepresentative l y) ∂κ x) = _
    have hae : ∀ᵐ y ∂κ x, torusRepresentative l y = y := by
      change ∀ᵐ y ∂coordinateTransfer l r t x, _
      rw [coordinateTransfer_density hl hlt hr hrt]
      exact (withDensity_absolutelyContinuous _ _).ae_le
        ((ae_restrict_mem (Maps.measurableSet_cell l)).mono fun _ hy => representative_eq_on_cell hl hlt hy)
    rw [integral_congr_ae (hae.mono fun _ hy => congrArg (S.indicator (fun _ => (1:ℝ))) hy),
      integral_indicator_const _ hS,smul_eq_mul,mul_one]
  have hg_init : (∫ X, g X ∂P r) = (torusFreePositionLaw l r).real S := by
    rw [hP r hr,integral_map hconst.aemeasurable
      (show Measurable g from hg.1).aestronglyMeasurable]
    change (∫ x, (S.indicator (fun _ => (1:ℝ))) (torusRepresentative l x)
      ∂torusFreePositionLaw l r) = _
    have hae : ∀ᵐ x ∂torusFreePositionLaw l r, torusRepresentative l x = x := by
      apply (ae_map_iff (representative_measurable l).aemeasurable
        (measurableSet_eq_fun (representative_measurable l) measurable_id)).2
      exact ae_of_all _ fun x => congrFun (torusPositionProjection_idempotent
        (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
        (fun _ : Fin 1 => x)) 0
    rw [integral_congr_ae (hae.mono fun _ hy => congrArg (S.indicator (fun _ => (1:ℝ))) hy),
      integral_indicator_const _ hS,smul_eq_mul,mul_one]
  have hgm : Measurable (freeTransfer l r t g) :=
    (freePositionTransfer l hl 1 r r t hr le_rfl hrt.le g hg.1 hg.2.1 hg.2.2).2.1
  rw [hg_init,hP t (hr.trans hrt),
    integral_map hconst.aemeasurable
      hgm.aestronglyMeasurable] at hheat
  simp_rw [hg_row] at hheat
  have hreal : (κ ∘ₘ torusFreePositionLaw l t).real S =
      ∫ x, (κ x).real S ∂torusFreePositionLaw l t := by
    have hm := κ.measurable_coe hS
    rw [measureReal_def,Measure.bind_apply hS κ.aemeasurable]
    exact (integral_toReal hm.aemeasurable
      (ae_of_all _ fun x => (measure_ne_top (κ x) S).lt_top)).symm
  let _ := hτ t (hr.trans hrt)
  let _ := hτ r hr
  have he := hreal.trans hheat
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (κ ∘ₘ torusFreePositionLaw l t) S)
    (measure_ne_top (torusFreePositionLaw l r) S)).mp he

/-- The free transfer transports a centred order at time `r` into the
same order at time `t`. -/
public theorem freeTransfer_centered {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {n q : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : BoundedCentered (fun _ => torusFreePositionLaw l r) q f) :
    BoundedCentered (fun _ => torusFreePositionLaw l t) q (freeTransfer l r t f) := by
  rcases hrt.eq_or_lt with rfl | hrt
  · have hfree : freeTransfer l r r f = f := by funext X; simp [freeTransfer]
    rwa [hfree]
  obtain ⟨U,hU⟩ := hf.2.1
  obtain ⟨hm,hb⟩ := freeTransfer_finite_measurable_bound hl hlt (t := t) hr hf.1 hU
  refine ⟨hm,⟨U,hb⟩,?_⟩
  intro S hS ν hν he
  let κ := coordinateTransfer l r t
  let K := (transferKernel l n).comap (fun X => ((r,t),X))
    (measurable_const.prodMk measurable_id)
  let μ := Measure.pi ν
  let _ := coordinateTransfer_probability hl hlt r t
  let _ := transferKernel_markov (zero_lt_one.trans_le hl) hlt n
  let _ : IsMarkovKernel K := inferInstance
  let ρ (i : Fin n) := κ ∘ₘ ν i
  have hρ (i : Fin n) : IsProbabilityMeasure (ρ i) := inferInstanceAs
    (IsProbabilityMeasure (κ ∘ₘ ν i))
  have hK : K ∘ₘ μ = Measure.pi ρ := by
    refine (Measure.pi_eq (fun A hA => ?_)).symm
    rw [Measure.bind_apply (MeasurableSet.univ_pi hA) K.aemeasurable]
    have hprod (X : Fin n → Plane) : K X (univ.pi A) = ∏ i, κ (X i) (A i) := by
      change transferKernel l n ((r,t),X) (univ.pi A) = _
      rw [transferKernel_product hl hlt hr hrt, Measure.pi_pi]
    simp_rw [hprod]
    change (∫⁻ X, ∏ i, κ (X i) (A i) ∂Measure.pi ν) = ∏ i, ρ i (A i)
    rw [FeynmanKac.lintegral_fin_prod
      (fun i z => κ z (A i)) (fun i => κ.measurable_coe (hA i))]
    exact Finset.prod_congr rfl fun i _ => (Measure.bind_apply (hA i) κ.aemeasurable).symm
  have hI : Integrable f (K ∘ₘ μ) := Integrable.of_bound hf.1.aestronglyMeasurable U
    (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hU X))
  have hI' := (Measure.integrable_compProd_snd_iff hI.1).2 hI
  have hcomp : (∫ X, freeTransfer l r t f X ∂μ) = ∫ X, f X ∂(K ∘ₘ μ) := by
    rw [← Measure.snd_compProd,Measure.snd,integral_map measurable_snd.aemeasurable hf.1.aestronglyMeasurable,
      Measure.integral_compProd hI']
    exact integral_congr_ae (ae_of_all _ fun X => (transferKernel_integral hr f hf.1 X).symm)
  change (∫ X, freeTransfer l r t f X ∂μ) = 0
  rw [hcomp,hK]
  apply hf.2.2 S hS ρ
  intro i hi
  change κ ∘ₘ ν i = _
  rw [he i hi,coordinateTransfer_comp_free hl hlt hr hrt]

end KPZ.Expansion
