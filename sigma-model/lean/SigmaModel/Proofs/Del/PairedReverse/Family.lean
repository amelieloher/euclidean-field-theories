module

public import SigmaModel.Proofs.Del.PairedReverse.Pair
import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Assembly of p.del.reverse
One Markov kernel for all pairs of coarse fields. P2:L3796-3808.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelPairedReverse

theorem family_kernel {C X Γ : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace Γ] [Nonempty X] (ch : Set C) (Dom : Set (C × C)) (hDom : MeasurableSet Dom)
    (hsub : ∀ q ∈ Dom, q.1 ∈ ch) (J : C → Measure (X × Γ))
    (hJ : Measurable (fun V : ch => J V)) (hJp : ∀ V ∈ ch, IsProbabilityMeasure (J V))
    (S : C → X) (hS : Measurable (fun V : ch => S V))
    (cut : X × (X × Γ) → ℝ) (hcut : Measurable cut) (h0 : ∀ z, 0 ≤ cut z) (h1 : ∀ z, cut z ≤ 1)
    (u : (X × C) × Γ → X) (hu : Measurable u)
    (T : C → C → X → X) (hT : Measurable (fun z : (C × C) × X => T z.1.1 z.1.2 z.2)) :
    ∃ κ : Kernel (C × C) (X × X), IsMarkovKernel κ ∧ ∀ V V', (V,V') ∈ Dom →
      0 < ∫ z, cut (S V,z) ∂J V →
      κ (V,V') = ((J V).withDensity (fun z => ENNReal.ofReal (cut (S V,z))/
          ENNReal.ofReal (∫ y, cut (S V,y) ∂J V))).map
        (fun z => (u ((z.1,V),z.2),u ((T V V' z.1,V'),z.2))) := by
  have hf : Measurable (fun q : Dom => (⟨q.1.1,hsub _ q.2⟩ : ch)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have hpair : Measurable (fun z : Dom × (X × Γ) => z.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  obtain ⟨κ,hκ,key⟩ := exists_kernel Dom hDom (fun q => J q.1.1) (hJ.comp hf)
    (fun q => hJp _ (hsub _ q.2)) (fun z => ENNReal.ofReal (cut (S z.1.1.1,z.2)))
    ((hcut.comp (((hS.comp hf).comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal)
    (fun z => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h1 _))
    (fun z => (u ((z.2.1,z.1.1.1),z.2.2),u ((T z.1.1.1 z.1.1.2 z.2.1,z.1.1.2),z.2.2)))
    ((hu.comp (((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp hpair)).prodMk (measurable_snd.comp measurable_snd))).prodMk
      (hu.comp (((hT.comp (hpair.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp hpair)).prodMk (measurable_snd.comp measurable_snd))))
  refine ⟨κ,hκ,fun V V' hV hZ => ?_⟩
  have hP := hJp V (hsub _ hV)
  have h2 := key ⟨(V,V'),hV⟩
  simp only at h2
  rw [lintegral_cut (ψ := fun z => cut (S V,z)) (hcut.comp measurable_prodMk_left)
    (fun z => h0 _) (fun z => h1 _)] at h2
  exact h2 (ENNReal.ofReal_pos.2 hZ)

instance (g : Grid) : Nonempty (Config g.X 3) :=
  ⟨fun _ => ⟨EuclideanSpace.single 0 1,by simp⟩⟩

theorem paired_kernel {g : Grid} [LinearOrder g.TestLabel] {D : ConditionalData g 2}
    {p : StepData g.X g.Y g.Y g.TestLabel 3} (F₀ : StepFacts D p) (hτ : 0 < D.tests.τ)
    {Sstar : Config g.Y 3 → Config g.X 3}
    (hcont : ∀ x, ContinuousOn (fun V => Sstar V x) (chart (8*D.tests.τ)))
    (A F : Finset g.Y) (v : ℝ) (χ : PassProfile (1/2) 1)
    (T : Config g.Y 3 → Config g.Y 3 → (Config g.X 3 ≃ Config g.X 3))
    (hT : Measurable (fun z : (Config g.Y 3 × Config g.Y 3) × Config g.X 3 =>
      T z.1.1 z.1.2 z.2)) :
    ∃ κ : Kernel (Config g.Y 3 × Config g.Y 3) (Config g.X 3 × Config g.X 3),
      IsMarkovKernel κ ∧ ∀ V V', V ∈ chart D.tests.τ → V' ∈ chart D.tests.τ →
        agreesOff A V V' →
        0 < ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V →
        κ (V,V') = ((DelJointDraw D p V).withDensity (fun z =>
          ENNReal.ofReal (DelJointCut p F (Sstar V) χ v z)/
            ENNReal.ofReal (∫ y, DelJointCut p F (Sstar V) χ v y ∂DelJointDraw D p V))).map
          (fun z => ((Collection.undo z.2 (z.1,V)).1,
            (Collection.undo z.2 (T V V' z.1,V')).1)) := by
  have hch : MeasurableSet (chart D.tests.τ : Set (Config g.Y 3)) :=
    (CompactLocalCentres.isOpen_chart _).measurableSet
  have hag : MeasurableSet {q : Config g.Y 3 × Config g.Y 3 | agreesOff A q.1 q.2} := by
    have e : {q : Config g.Y 3 × Config g.Y 3 | agreesOff A q.1 q.2} =
        ⋂ x, ⋂ _ : x ∉ A, {q | q.1 x = q.2 x} := by ext q; simp [agreesOff]
    rw [e]
    exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hS : Measurable (fun V : (chart D.tests.τ : Set (Config g.Y 3)) => Sstar V) := by
    refine measurable_pi_iff.2 fun x => ?_
    have h1 : ContinuousOn (fun V => Sstar V x) (chart D.tests.τ) :=
      (hcont x).mono fun V hV e => (hV e).trans (by linarith)
    exact (continuousOn_iff_continuous_domRestrict.1 h1).measurable
  obtain ⟨κ,hκ,key⟩ := family_kernel (chart D.tests.τ)
    ((chart D.tests.τ ×ˢ chart D.tests.τ) ∩
      {q : Config g.Y 3 × Config g.Y 3 | agreesOff A q.1 q.2})
    ((hch.prod hch).inter hag) (fun q hq => hq.1.1) (DelJointDraw D p) F₀.meas F₀.prob
    Sstar hS (fun z => DelJointCut p F z.1 χ v z.2) (measurable_cut p F χ v)
    (fun z => (cut_bounds p F z.1 χ v z.2).1) (fun z => (cut_bounds p F z.1 χ v z.2).2)
    (fun z => (Collection.undo z.2 z.1).1) F₀.undoM (fun V V' => T V V') hT
  exact ⟨κ,hκ,fun V V' hV hV' hA hZ => key V V' ⟨⟨hV,hV'⟩,hA⟩ hZ⟩

end SigmaModel.DelPairedReverse
