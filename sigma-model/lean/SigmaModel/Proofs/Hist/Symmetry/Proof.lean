module

public import SigmaModel.Proofs.Hist.Symmetry.Weights
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# HistorySymmetry (P2:L1785, L1837–1866, L2993)
The output marginal, partition function and reverse kernel under a wrapped reference symmetry.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

namespace HistorySymmetry

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (s : StepSymmetry d)

private def jointDensity (d : StepData X Y (Site R R) J n) (z : State X Y n × d.Collection) :
    ℝ≥0∞ :=
  open Classical in ENNReal.ofReal (if z.1 ∈ d.output then
    Real.exp (-d.b * d.energy z.1) * d.weight ∅ z.1 z.2 *
      (∏ j, (d.rules j).pass z.1) / (∫ r, d.inWeight r ∂d.area)
    else 0)

omit [DecidableEq X] [DecidableEq Y] in
private theorem measurable_jointDensity {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath)
    (hw : Measurable (Function.uncurry (d.weight ∅))) : Measurable (jointDensity d) := by
  classical
  unfold jointDensity
  have hpass : Measurable (fun z : State X Y n × d.Collection => ∏ j, (d.rules j).pass z.1) :=
    Finset.measurable_prod _ (fun j _ => (hp.normalized j).2.2.1.comp measurable_fst)
  have hE : Measurable (fun z : State X Y n × d.Collection =>
      Real.exp (-d.b * d.energy z.1)) :=
    (measurable_const.mul (hp.energy.1.comp measurable_fst)).exp
  exact (Measurable.ite (hp.domains.2.2.1.preimage measurable_fst)
    (((hE.mul hw).mul hpass).div_const _) measurable_const).ennreal_ofReal

omit [DecidableEq X] [DecidableEq Y] in
private theorem jointDensity_relabel {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hs : s.Valid d) {r : State X Y n} {γ : d.Collection}
    (hw : d.weight ∅ (s.act d r) (relabelCollection s γ) = d.weight ∅ r γ) :
    jointDensity d (s.act d r, relabelCollection s γ) = jointDensity d (r, γ) := by
  classical
  have he : (∏ j, (d.rules j).pass (s.act d r)) = ∏ j, (d.rules j).pass r := by
    exact Fintype.prod_equiv s.label.symm _ _ fun j => by
      obtain ⟨j, rfl⟩ := s.label.surjective j
      simpa only [Equiv.symm_apply_apply] using (hs.2.2.2.2.2.2.2.2 j r).1
  by_cases hr : r ∈ d.output
  · have hsr := (hs.2.2.2.2.1 r).mp hr
    simp only [jointDensity, ite_eq_left hr, ite_eq_left hsr, hw, he,
      hs.2.2.2.2.2.1 _ (hp.domains.2.2.2.2.2 hr)]
  · have hsr := fun h => hr ((hs.2.2.2.2.1 r).mpr h)
    simp only [jointDensity, ite_eq_right hr, ite_eq_right hsr]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem ae_valid_pair
    (hT : MeasurePreserving (relabelCollection s)
      (collectionReference (rules := d.rules) (budget := d.budget) d.cap)
      (collectionReference d.cap)) :
    ∀ᵐ γ ∂collectionReference (rules := d.rules) (budget := d.budget) d.cap,
      Collection.Valid d.cap γ ∧ Collection.Valid d.cap (relabelCollection s γ) := by
  have hV : MeasurableSet {γ : d.Collection | Collection.Valid d.cap γ} :=
    HistoryNormalisation.measurableSet_collectionValid d.cap
  have h : ∀ᵐ γ ∂collectionReference (rules := d.rules) (budget := d.budget) d.cap,
      Collection.Valid d.cap γ := ae_restrict_mem hV
  exact h.and (hT.quasiMeasurePreserving.ae h)

omit [DecidableEq X] [DecidableEq Y] in
private theorem outputLaw_relabel {C c₀ cPath : ℝ} {P : ℕ} (hn : 0 < n)
    (hp : RuleProperties d C P c₀ cPath) (hs : s.Valid d)
    (hμ : IsFiniteMeasure ((d.weights ∅).reference))
    (hT : MeasurePreserving (relabelCollection s) (d.weights ∅).reference (d.weights ∅).reference)
    (hm : Measurable (Function.uncurry (d.weight ∅)))
    (hw : ∀ᵐ γ ∂(d.weights ∅).reference, ∀ r,
      d.weight ∅ (s.act d r) (relabelCollection s γ) = d.weight ∅ r γ) :
    (d.jointLaw.map Prod.fst).map (s.act d) = d.jointLaw.map Prod.fst := by
  let T := Prod.map (stateEquiv s) (relabelCollection s)
  let ν := d.area.prod (d.weights ∅).reference
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif X n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : X => sphUnif n))
  have : IsProbabilityMeasure (productUnif Y n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Y => sphUnif n))
  have : IsProbabilityMeasure d.area :=
    inferInstanceAs (IsProbabilityMeasure ((productUnif X n).prod (productUnif Y n)))
  have hMT : MeasurePreserving T ν ν := (area_preserving s hn).prod hT
  have he : jointDensity d =ᵐ[ν] jointDensity d ∘ T := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw] with ⟨r, γ⟩ hz
    change jointDensity d (r, γ) = jointDensity d (stateEquiv s r, relabelCollection s γ)
    rw [stateEquiv_apply]
    exact (jointDensity_relabel s hp hs (hz r)).symm
  have hmap : d.jointLaw.map T = d.jointLaw := by
    change (ν.withDensity (jointDensity d)).map T = _
    rw [withDensity_congr_ae he, Bg.LawTower.map_withDensity_comp hMT
      (measurable_jointDensity hp hm)]
    rfl
  have hstate := (continuous_act s).measurable
  have hf : (s.act d) ∘ Prod.fst = Prod.fst ∘ T := by
    funext z
    exact (stateEquiv_apply s z.1).symm
  calc
    _ = d.jointLaw.map (Prod.fst ∘ T) := by rw [Measure.map_map hstate measurable_fst, hf]
    _ = (d.jointLaw.map T).map Prod.fst := (Measure.map_map measurable_fst hMT.measurable).symm
    _ = _ := congrArg (Measure.map Prod.fst) hmap

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem reverseLaw_relabel (r : State X Y n)
    (hT : MeasurePreserving (relabelCollection s) (d.weights ∅).reference (d.weights ∅).reference)
    (hw : Measurable (Function.uncurry (d.weight ∅)))
    (hu : Measurable (Function.uncurry (d.weights ∅).undo))
    (he : ∀ᵐ γ ∂(d.weights ∅).reference,
      d.weight ∅ (s.act d r) (relabelCollection s γ) = d.weight ∅ r γ)
    (huE : ∀ᵐ γ ∂(d.weights ∅).reference,
      Collection.undo (relabelCollection s γ) (s.act d r) = s.act d (Collection.undo γ r)) :
    d.Z ∅ (s.act d r) = d.Z ∅ r ∧
      ((d.weights ∅).reverse r).map (fun q => q ∘ s.fine.symm) =
        (d.weights ∅).reverse (s.act d r) := by
  let μ := (d.weights ∅).reference
  let r' := s.act d r
  let U := (d.weights ∅).undo
  have hw' : Measurable (d.weight ∅ r') := hw.comp (measurable_const.prodMk measurable_id)
  have hZ : d.Z ∅ r' = d.Z ∅ r := by
    change (∫ γ, d.weight ∅ r' γ ∂μ) = ∫ γ, d.weight ∅ r γ ∂μ
    calc
      _ = ∫ γ, d.weight ∅ r' (relabelCollection s γ) ∂μ := by
        rw [← integral_map hT.measurable.aemeasurable]
        · rw [hT.map_eq]
        · exact hw'.aestronglyMeasurable
      _ = _ := integral_congr_ae he
  refine ⟨hZ, ?_⟩
  let f (q : State X Y n) (γ : d.Collection) :=
    ENNReal.ofReal (d.weight ∅ q γ / d.Z ∅ q)
  have hfm : Measurable (f r') := (hw'.div_const _).ennreal_ofReal
  have hfe : f r =ᵐ[μ] f r' ∘ relabelCollection s := by
    filter_upwards [he] with γ hγ
    change ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r) =
      ENNReal.ofReal (d.weight ∅ r' (relabelCollection s γ) / d.Z ∅ r')
    rw [hγ, hZ]
  have hmap : (μ.withDensity (f r)).map (relabelCollection s) = μ.withDensity (f r') := by
    rw [withDensity_congr_ae hfe, Bg.LawTower.map_withDensity_comp hT hfm]
  have hU (q : State X Y n) : Measurable (U q) := hu.comp (measurable_const.prodMk measurable_id)
  let F : Config X n → Config X n := fun q => q ∘ s.fine.symm
  have hF : Measurable F := Measurable.of_eval fun x => measurable_pi_apply _
  change (((μ.withDensity (f r)).map (U r)).map F) = (μ.withDensity (f r')).map (U r')
  rw [Measure.map_map hF (hU r), ← hmap, Measure.map_map (hU r') hT.measurable]
  refine Measure.map_congr ((withDensity_absolutelyContinuous μ (f r)).ae_le ?_)
  filter_upwards [huE] with γ hγ
  exact (congrArg Prod.fst hγ).symm

end

end HistorySymmetry

/-- Independent uniform priorities preserve the wrapped reference symmetries. -/
theorem HistorySymmetry.proof : HistorySymmetry.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath R hR _ X Y J _ _ _ _ _ _ d hp hm s hs
  obtain ⟨hμ, _, hweight, hundo, _, _⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hp hm ∅
      MeasurableSet.empty
  have hcharts := (HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcPath
    R hR X Y J d hp hm).1
  have hT := HistorySymmetry.collectionReference_preserving s hp hs
  have hV := HistorySymmetry.ae_valid_pair s hT
  have hweightEq : ∀ᵐ γ ∂(d.weights ∅).reference, ∀ r,
      d.weight ∅ (s.act d r) (HistorySymmetry.relabelCollection s γ) = d.weight ∅ r γ := by
    filter_upwards [hV] with γ hγ r
    exact HistorySymmetry.weight_relabel s (by omega) hp hm hs
      (fun r hr γ hγ hg => (hcharts r hr γ hγ hg).1) hγ.1 hγ.2 r
  refine ⟨HistorySymmetry.outputLaw_relabel s (by omega) hp hs hμ hT hweight hweightEq, ?_⟩
  intro r _
  have hu : ∀ᵐ γ ∂(d.weights ∅).reference,
      Collection.undo (HistorySymmetry.relabelCollection s γ) (s.act d r) =
        s.act d (Collection.undo γ r) :=
    hV.mono fun γ hγ => HistorySymmetry.collectionUndo_relabel s hs hp.locality hγ.1 hγ.2 r
  exact HistorySymmetry.reverseLaw_relabel s r hT hweight hundo
    (hweightEq.mono fun γ hγ => hγ r) hu

end SigmaModel


