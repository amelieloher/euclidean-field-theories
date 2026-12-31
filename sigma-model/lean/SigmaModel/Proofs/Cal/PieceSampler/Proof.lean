module

public import SigmaModel.Statements.Cal.SamplingSteps
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# CalPieceSampler: the Borel sampler of the piece law, admissible at every seed
P2:L4567, P2:L4604.

The piece law, completed by the Dirac mass at the filling where the normaliser vanishes, is a
Markov kernel. It is represented by one uniform seed
(`Kernel.exists_measurable_map_eq_unitInterval`). The seeds whose output does not keep the
boundary values or has zero piece weight are then sent to the filling; they are a null set
wherever the normaliser is positive.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

namespace CalPieceSampler

open Compact Cal

variable {a b n K : ℕ} {a₂ : ℝ} {cut : PassProfile 1 2}

private theorem continuous_fill :
    Continuous fun p : Config (Cal.boundary a b) n × Config (Box a b) n => fill p.1 p.2 := by
  refine continuous_pi fun x => ?_
  unfold fill
  split
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd

private theorem continuous_pieceWeight :
    Continuous (pieceWeight K a₂ cut : Config (Box a b) n → ℝ) := by
  have := cut.smooth.continuous
  unfold pieceWeight
  fun_prop

private theorem pieceWeight_mem (q : Config (Box a b) n) :
    0 ≤ pieceWeight K a₂ cut q ∧ pieceWeight K a₂ cut q ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (cut.bounds _).1,
    Finset.prod_le_one₀ (fun _ _ => (cut.bounds _).1) fun _ _ => (cut.bounds _).2⟩

private theorem continuous_weight_fill :
    Continuous fun p : Config (Cal.boundary a b) n × Config (Box a b) n =>
      pieceWeight K a₂ cut (fill p.1 p.2) :=
  continuous_pieceWeight.comp continuous_fill

private theorem measurable_fill (v : Config (Cal.boundary a b) n) :
    Measurable (fill v : Config (Box a b) n → Config (Box a b) n) :=
  (continuous_fill.comp (Continuous.prodMk_right v)).measurable

private theorem fill_boundary (v : Config (Cal.boundary a b) n) (u : Config (Box a b) n)
    (x : Cal.boundary a b) : fill v u x.val = v x :=
  dite_eq_left x.property

/-- The outputs which keep the boundary values and have positive piece weight. -/
private def good (K : ℕ) (a₂ : ℝ) (cut : PassProfile 1 2) :
    Set (Config (Cal.boundary a b) n × Config (Box a b) n) :=
  {p | (∀ x : Cal.boundary a b, p.2 x.val = p.1 x) ∧ 0 < pieceWeight K a₂ cut p.2}

private theorem measurableSet_good :
    MeasurableSet (good (a := a) (b := b) (n := n) K a₂ cut) := by
  unfold good
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_eq_fun
      ((measurable_pi_apply x.val).comp measurable_snd)
      ((measurable_pi_apply x).comp measurable_fst)
  · exact measurableSet_lt measurable_const
      (continuous_pieceWeight.measurable.comp measurable_snd)

variable [IsProbabilityMeasure (productUnif (Box a b) n)]

private theorem measurable_pieceZ :
    Measurable (pieceZ K a₂ cut : Config (Cal.boundary a b) n → ℝ) :=
  (continuous_weight_fill.stronglyMeasurable.integral_prod_right'
    (ν := productUnif (Box a b) n)).measurable

private theorem measurable_density :
    Measurable fun p : Config (Cal.boundary a b) n × Config (Box a b) n =>
      ENNReal.ofReal (pieceWeight K a₂ cut (fill p.1 p.2) / pieceZ K a₂ cut p.1) :=
  (continuous_weight_fill.measurable.div
    (measurable_pieceZ.comp measurable_fst)).ennreal_ofReal

private theorem measurable_pieceLaw :
    Measurable (pieceLaw K a₂ cut : Config (Cal.boundary a b) n → Measure _) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm : Measurable fun p : Config (Cal.boundary a b) n × Config (Box a b) n =>
      (Function.uncurry fill p ∈ s : Prop) :=
    measurableSet_setOfPred.1 (continuous_fill.measurable hs)
  have h : (fun v => pieceLaw K a₂ cut v s) = fun v : Config (Cal.boundary a b) n =>
      ∫⁻ u, ((fun p => fill p.1 p.2) ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (pieceWeight K a₂ cut (fill p.1 p.2) / pieceZ K a₂ cut p.1))
        (v, u) ∂productUnif (Box a b) n := by
    funext v
    rw [pieceLaw, Measure.map_apply (measurable_fill v) hs,
      withDensity_apply _ (measurable_fill v hs), ← lintegral_indicator (measurable_fill v hs)]
    rfl
  rw [h]
  exact (measurable_density.indicator (continuous_fill.measurable hs)).lintegral_prod_right'

private theorem isProbabilityMeasure_pieceLaw {v : Config (Cal.boundary a b) n}
    (hZ : 0 < pieceZ K a₂ cut v) : IsProbabilityMeasure (pieceLaw K a₂ cut v) := by
  have hm : Measurable fun u : Config (Box a b) n => pieceWeight K a₂ cut (fill v u) :=
    continuous_pieceWeight.measurable.comp (measurable_fill v)
  have hi : Integrable (fun u : Config (Box a b) n => pieceWeight K a₂ cut (fill v u))
      (productUnif (Box a b) n) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (pieceWeight_mem _).1]
      exact (pieceWeight_mem _).2)
  refine ⟨?_⟩
  rw [pieceLaw, Measure.map_apply (measurable_fill v) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (ae_of_all _ fun u => div_nonneg (pieceWeight_mem _).1 hZ.le),
    integral_div]
  change ENNReal.ofReal (pieceZ K a₂ cut v / pieceZ K a₂ cut v) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

omit [IsProbabilityMeasure (productUnif (Box a b) n)] in
private theorem ae_pieceLaw_good (v : Config (Cal.boundary a b) n) :
    ∀ᵐ q ∂pieceLaw K a₂ cut v, (v, q) ∈ good K a₂ cut := by
  have hs : MeasurableSet {q : Config (Box a b) n | (v, q) ∈ good K a₂ cut} :=
    measurable_prodMk_left measurableSet_good
  have hd : Measurable fun u : Config (Box a b) n =>
      ENNReal.ofReal (pieceWeight K a₂ cut (fill v u) / pieceZ K a₂ cut v) :=
    ((continuous_pieceWeight.measurable.comp (measurable_fill v)).div_const _).ennreal_ofReal
  unfold pieceLaw
  rw [ae_map_iff (measurable_fill v).aemeasurable hs, ae_withDensity_iff hd]
  refine ae_of_all _ fun u hu => ⟨fill_boundary v u, ?_⟩
  change 0 < pieceWeight K a₂ cut (fill v u)
  refine (pieceWeight_mem (fill v u)).1.lt_of_ne fun h => hu ?_
  rw [← h, zero_div, ENNReal.ofReal_zero]

end CalPieceSampler

open Compact Cal CalPieceSampler in
/-- The piece law has a Borel sampler from one uniform seed which keeps the boundary values and
has positive piece weight at every seed (P2:L4567, P2:L4604). -/
theorem CalPieceSampler.proof : CalPieceSampler.Stmt := by
  classical
  intro n hn a b K a₂ cut g hg
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  have : IsProbabilityMeasure (productUnif (Box a b) n) := by unfold productUnif; infer_instance
  have : Nonempty (Sph n) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  let κ : Kernel (Config (Cal.boundary a b) n) (Config (Box a b) n) :=
    { toFun := fun v =>
        if 0 < pieceZ K a₂ cut v then pieceLaw K a₂ cut v else Measure.dirac (fill v (g v))
      measurable' := Measurable.ite (measurableSet_lt measurable_const measurable_pieceZ)
        measurable_pieceLaw (Measure.measurable_dirac.comp
          (continuous_fill.measurable.comp (measurable_id.prodMk hg))) }
  have hκ : ∀ v, 0 < pieceZ K a₂ cut v → κ v = pieceLaw K a₂ cut v := fun v hZ => ite_eq_left hZ
  have : IsMarkovKernel κ := ⟨fun v => by
    by_cases hZ : 0 < pieceZ K a₂ cut v
    · rw [hκ v hZ]
      exact isProbabilityMeasure_pieceLaw hZ
    · have h : κ v = Measure.dirac (fill v (g v)) := ite_eq_right hZ
      rw [h]
      infer_instance⟩
  obtain ⟨G, hG, hGκ⟩ := κ.exists_measurable_map_eq_unitInterval
  let f (p : Config (Cal.boundary a b) n × unitInterval) : Config (Box a b) n :=
    if (p.1, G p.1 p.2) ∈ good K a₂ cut then G p.1 p.2 else fill p.1 (g p.1)
  have hf : Measurable f :=
    Measurable.ite ((measurable_fst.prodMk hG) measurableSet_good) hG
      (continuous_fill.measurable.comp (measurable_fst.prodMk (hg.comp measurable_fst)))
  refine ⟨f, hf, fun v _ hZ hpos => ⟨?_, fun u => ?_⟩⟩
  · have hmap : (volume : Measure unitInterval).map (G v) = pieceLaw K a₂ cut v :=
      (hGκ v).trans (hκ v hZ)
    have hae : ∀ᵐ u ∂(volume : Measure unitInterval), (v, G v u) ∈ good K a₂ cut :=
      ae_of_ae_map (hG.comp measurable_prodMk_left).aemeasurable
        (hmap ▸ ae_pieceLaw_good v)
    rw [← hmap]
    refine Measure.map_congr ?_
    filter_upwards [hae] with u hu
    exact ite_eq_left hu
  · by_cases hu : (v, G v u) ∈ good K a₂ cut
    · have h : f (v, u) = G v u := ite_eq_left hu
      rw [h]
      exact hu
    · have h : f (v, u) = fill v (g v) := ite_eq_right hu
      rw [h]
      exact ⟨fill_boundary v (g v), hpos⟩

end SigmaModel
