module

public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Proofs.Cal.EntropyTransfer.Local
public import SigmaModel.Proofs.Cal.EntropyTransfer.Run
public import SigmaModel.Proofs.Cal.EntropyTransfer.Colouring
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Proof

/-!
# The reverse directions of the entropy transfer
Used for `CalEntropyTransfer`, P2:L4795–4801. On agreement of the inputs on the doubled window the
posterior locality `CalPosteriorStep` bounds the variation of the output; the reverse inputs lie in
the supports on which this locality is stated, almost surely.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

open Compact Stiff Cal CalRestrictedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Reference D true}

/-- The vertex output passes every terminal test, almost surely. -/
theorem output_passes (hE : E.Valid r) (i : Fin (s.J+1))
    (f : Draws s true → VArray s true i) (hf : Measurable f)
    (hmarg : ∀ c : Core s true, (E.jointDraws c).map f = E.observe i (c.2 i)) :
    E.P (((fun z => output (R := s.sideAt true i) (K := s.mesh) E.samplers (f z.2)) ⁻¹'
      (outputSupport s true i r.a₂ r.cut))ᶜ) = 0 := by
  have := s.levelNeZero hs true i
  let := (E.appended i).order
  have hout := measurable_vertexOutput hE i
  have hfm : Measurable (fun z : Run s true => f z.2) := hf.comp measurable_snd
  have hpair : Measurable (fun z : Run s true => (z.v i, f z.2)) :=
    (measurable_level i).prodMk hfm
  have hlaw := level_draw_law E hE.2.2.2.1 hE.2.2.2.2.2.1 i f hf hmarg
  have hdraw := (hE.2.2.2.2.2.2.1 i).2.1
  have hg : Measurable (fun p : Level s true i × VArray s true i =>
      (p.1, output (K := s.mesh) E.samplers p.2)) :=
    measurable_fst.prodMk (hout.comp measurable_snd)
  have hM : E.P.map (fun z => output (R := s.sideAt true i) (K := s.mesh) E.samplers (f z.2)) =
      terminalLaw r.t (D.b i.val) ((D.laws true).U i) (E.appendZ i)
        (fun e q => terminalPass s.mesh 8 r.a₂ r.cut q e) ∅ := by
    have hb : (E.appended i).data.b = D.b i.val := (hE.2.1.2 i).2.2.2.2.1
    rw [← hb, ← hdraw, ← hlaw, Measure.map_map hg hpair,
      Measure.map_map measurable_snd (hg.comp hpair)]
    rfl
  set S := outputSupport s true i r.a₂ r.cut with hS
  have hSm : MeasurableSet S := by
    rw [hS]
    unfold outputSupport
    exact isClosed_closure.measurableSet
  have h0 : terminalLaw r.t (D.b i.val) ((D.laws true).U i) (E.appendZ i)
      (fun e q => terminalPass s.mesh 8 r.a₂ r.cut q e) ∅ Sᶜ = 0 := by
    classical
    unfold terminalLaw
    rw [withDensity_apply _ hSm.compl]
    refine setLIntegral_eq_zero hSm.compl fun q hq => ?_
    have hzero : ∃ e : Bond (s.sideAt true i), terminalPass s.mesh 8 r.a₂ r.cut q e = 0 := by
      by_contra hc
      refine hq (subset_closure fun e => ?_)
      exact lt_of_le_of_ne (r.cut.bounds _).1 (Ne.symm fun h => hc ⟨e, h⟩)
    obtain ⟨e, he⟩ := hzero
    have hprod : ∏ e' : Bond (s.sideAt true i), terminalPass s.mesh 8 r.a₂ r.cut q e' = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) he
    simp [hprod]
  rw [← hM, Measure.map_apply (show Measurable (fun z : Run s true =>
    output (R := s.sideAt true i) (K := s.mesh) E.samplers (f z.2)) from hout.comp hfm)
    hSm.compl] at h0
  exact h0

theorem mem_inputWindow_of_coarse (tr : Transition s) (hc : tr.coarse = tr.source)
    (A : Finset (s.LevelSite true tr.target)) (radius : ℕ)
    [NeZero (s.sideAt true tr.source)] (x : s.LevelSite true tr.source)
    (h : x ∈ Compact.neighbourhood (A.image (Cal.ancestor s true tr.target tr.source)) radius) :
    x ∈ tr.inputWindow hs true A radius := by
  have key : ∀ (c : Fin (s.J+1)) [NeZero (s.sideAt true c)], tr.coarse = c →
      Cal.ancestor s true tr.source c x ∈
        Compact.neighbourhood (A.image (Cal.ancestor s true tr.target c)) radius →
      x ∈ tr.inputWindow hs true A radius := by
    intro c _ hcc hx
    have := s.levelNeZero hs true tr.source
    subst hcc
    unfold Transition.inputWindow descendants
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  refine key tr.source hc ?_
  rwa [ancestor_self hs]

/-- The variation of one reverse step on a window of the target grid, for inputs agreeing on a
set containing the enlarged window, from `CalPosteriorStep`. -/
theorem posterior_window {C c : ℝ} {P : ℕ} (u : ReverseStep s)
    [NeZero (s.sideAt true u.source)]
    [IsMarkovKernel (u.kernel E)]
    (hpost : ∀ (A : Finset (s.LevelSite true u.source)), A.Nonempty →
      ∀ f : Level s true u.target → ℝ, Measurable f → (∀ q, |f q| ≤ 1) →
      (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source A) → f q = f q') →
      ∀ V V', V ∈ u.support D r true → V' ∈ u.support D r true →
        ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
          |(∫ q, f q ∂u.kernel E V) - ∫ q, f q ∂u.kernel E V'| ≤
            C * (D.b u.source.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius))
    (A : Finset (s.LevelSite true u.target)) (hA : A.Nonempty) (radius : ℕ)
    {V V' : Level s true u.source} (hV : V ∈ u.support D r true)
    (hV' : V' ∈ u.support D r true)
    (heq : Set.EqOn V V' (Compact.neighbourhood
      (A.image (Cal.ancestor s true u.target u.source)) radius)) :
    Bg.tv ((u.kernel E V).map (restrictField A)) ((u.kernel E V').map (restrictField A)) ≤
      ENNReal.ofReal (C * (D.b u.source.val)^P *
        (1+((A.image (Cal.ancestor s true u.target u.source)).card : ℝ))^P *
        Real.exp (-c*radius)) := by
  classical
  refine tv_map_le_of_events _ _ (measurable_restrictField A) fun U hU => ?_
  have hm : MeasurableSet (restrictField A ⁻¹' U : Set (Level s true u.target)) :=
    hU.preimage (measurable_restrictField A)
  have h := hpost _ (hA.image _) ((restrictField A ⁻¹' U).indicator 1)
    (measurable_const.indicator hm)
    (fun q => by
      by_cases hq : q ∈ restrictField A ⁻¹' U
      · simp [Set.indicator_of_mem hq]
      · simp [Set.indicator_of_notMem hq])
    (fun q q' hqq => by
      have hr : restrictField A q = restrictField A q' := by
        funext x
        refine hqq ?_
        have := s.levelNeZero hs true u.target
        unfold descendants
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ x.2⟩
      simp only [Set.indicator, Set.mem_preimage, hr, Pi.one_apply])
    V V' hV hV' radius heq
  rwa [integral_indicator_one hm, integral_indicator_one hm] at h

end SigmaModel.CalEntropyTransfer
