module

public import SigmaModel.Proofs.Del.PairedReverse.Main

/-!
# Assembly of p.del.reverse
p.del.reverse from its two halves. P2:L3742-3846.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelPairedReverse

/-- One pair of coarse fields: everything which is said about the image measure. -/
theorem paired_pair {g : Grid} [LinearOrder g.TestLabel] {D : ConditionalData g 2}
    {p : StepData g.X g.Y g.Y g.TestLabel 3} (F₀ : StepFacts D p) (hb0 : 0 ≤ D.b)
    (hblock : p.block = g.index)
    {Sstar : Config g.Y 3 → Config g.X 3} {V V' : Config g.Y 3} {P₀ F Wset : Finset g.Y}
    {eps acc v a₀ : ℝ} {χ : PassProfile (1/2) 1} {T : Config g.X 3 ≃ Config g.X 3}
    (hW : Wset ⊆ F)
    (hV : V ∈ chart D.tests.τ) (hV' : V' ∈ chart D.tests.τ)
    (hE : Ecut D.tests.rate V < 8*D.tests.T)
    (tr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    {Z₀ Z₁ : ℝ} (e₀ : Z₀ = ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V)
    (e₁ : Z₁ = ∫ z, DelJointCut p F (Sstar V) χ v (T.symm z.1,z.2) ∂DelJointDraw D p V')
    (hZ₀ : 1/2 ≤ Z₀) (hZ₁ : 1/2 ≤ Z₁)
    (hclose : ∀ z, 0 < DelJointCut p F (Sstar V) χ v z → ∀ x, g.index x ∈ Wset →
      dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (T z.1 x) (Sstar V' x) ≤ acc)
    (ν₀ : Measure (Config g.X 3 × p.Collection))
    (hν₀ : ν₀ = (DelJointDraw D p V).withDensity
      (fun z => ENNReal.ofReal (DelJointCut p F (Sstar V) χ v z)/ENNReal.ofReal Z₀))
    (μ : Measure (Config g.X 3 × Config g.X 3))
    (hμ : μ = ν₀.map (fun z => ((Collection.undo z.2 (z.1,V)).1,
      (Collection.undo z.2 (T z.1,V')).1))) :
    (∀ᵐ z ∂μ, (∀ x, g.index x ∉ P₀ → z.1 x = z.2 x) ∧ ∀ x, g.index x ∈ Wset →
        dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (z.2 x) (Sstar V' x) ≤ acc) ∧
    μ.map Prod.fst ≤ ENNReal.ofReal (1/Z₀) • ((compactResidual D V).bind fun q =>
      (p.weights ∅).reverse (q,V)) ∧
    μ.map Prod.snd ≤ ENNReal.ofReal (Real.exp (D.b*(eps/16))/Z₁) •
      ((compactResidual D V').bind fun q => (p.weights ∅).reverse (q,V')) := by
  have tr' := tr
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8⟩ := tr
  have hJ := F₀.prob V hV
  have hJ' := F₀.prob V' hV'
  set ψ := DelJointCut p F (Sstar V) χ v with hψ
  have hb := cut_bounds p F (Sstar V) χ v
  have hXm : ∀ U : Config g.Y 3, Measurable (fun z : Config g.X 3 × p.Collection =>
      (Collection.undo z.2 (z.1,U)).1) := fun U =>
    F₀.undoM.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hmove : Measurable (fun z : Config g.X 3 × p.Collection => (T z.1,z.2)) :=
    (t1.comp measurable_fst).prodMk measurable_snd
  have hunmove : Measurable (fun z : Config g.X 3 × p.Collection => (T.symm z.1,z.2)) :=
    (t2.comp measurable_fst).prodMk measurable_snd
  have hGm : Measurable (fun z : Config g.X 3 × p.Collection =>
      ((Collection.undo z.2 (z.1,V)).1,(Collection.undo z.2 (T z.1,V')).1)) :=
    (hXm V).prodMk ((hXm V').comp hmove)
  have hZp : 0 < Z₀ := by linarith
  have hZp' : 0 < Z₁ := by linarith
  refine ⟨?_,?_,?_⟩
  · -- support
    rw [hμ]
    refine (ae_map_iff hGm.aemeasurable ?_).2 ?_
    · have c1 : IsClosed {z : Config g.X 3 × Config g.X 3 |
          ∀ x, g.index x ∉ P₀ → z.1 x = z.2 x} := by
        have e : {z : Config g.X 3 × Config g.X 3 | ∀ x, g.index x ∉ P₀ → z.1 x = z.2 x} =
            ⋂ x, ⋂ _ : g.index x ∉ P₀, {z | z.1 x = z.2 x} := by ext z; simp
        rw [e]
        exact isClosed_iInter fun x => isClosed_iInter fun _ =>
          isClosed_eq (by fun_prop) (by fun_prop)
      have c2 : IsClosed {z : Config g.X 3 × Config g.X 3 | ∀ x, g.index x ∈ Wset →
          dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (z.2 x) (Sstar V' x) ≤ acc} := by
        have e : {z : Config g.X 3 × Config g.X 3 | ∀ x, g.index x ∈ Wset →
            dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (z.2 x) (Sstar V' x) ≤ acc} =
            ⋂ x, ⋂ _ : g.index x ∈ Wset, {z | dist (z.1 x) (Sstar V x) ≤ acc} ∩
              {z | dist (z.2 x) (Sstar V' x) ≤ acc} := by ext z; simp
        rw [e]
        exact isClosed_iInter fun x => isClosed_iInter fun _ =>
          (isClosed_le (by fun_prop) (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop))
      exact (c1.inter c2).measurableSet
    rw [hν₀]
    have hdm : Measurable (fun z => ENNReal.ofReal (ψ z)/ENNReal.ofReal Z₀) :=
      t3.ennreal_ofReal.div_const _
    rw [ae_withDensity_iff hdm]
    rw [ae_withDensity_iff t3.ennreal_ofReal] at t6
    filter_upwards [t6,F₀.good V hV hE] with z hz6 hzG hz0
    have hpos : 0 < ψ z := by
      by_contra h
      apply hz0
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)]
      simp
    have hcomm := hz6 (by simpa using hpos)
    have hval : Collection.Valid p.cap z.2 := hzG.2.2.1
    have hfix : ∀ (r : State g.X g.Y 3) x, g.index x ∈ F →
        (Collection.undo z.2 r).1 x = r.1 x := by
      intro r x hx
      refine collection_undo_fix F₀.loc z.2 hval r x fun a ha h => ?_
      have h2 : p.block x ∈ F := by rw [hblock]; exact hx
      exact Finset.disjoint_left.1 (cut_avoid hpos a ha) h h2
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · have h := t5 x
      rw [ite_eq_right hx] at h
      rw [hcomm,h]
    · rw [hfix _ x (hW hx),hfix _ x (hW hx)]
      exact hclose z hpos x hx
  · -- first marginal
    rw [hμ,Measure.map_map measurable_fst hGm,← F₀.rev V hV,
      ← Measure.map_smul _ (hXm V).aemeasurable,hν₀]
    exact Measure.map_mono (first_marginal (fun z => (hb z).2) hZp) (hXm V)
  · -- second marginal
    have key := second_marginal (J := DelJointDraw D p V) (J' := DelJointDraw D p V')
      (ψ := ψ) (E := fun z => a₀+D.b*DelTransportIncrement D p V V' T z)
      (move := fun z => (T z.1,z.2)) (unmove := fun z => (T.symm z.1,z.2))
      (Good := {z | (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2}) (ε := D.b*(eps/16))
      (Z₀ := Z₀) (Z₁ := Z₁) t3 (fun z => (hb z).1) (fun z => (hb z).2)
      ((t4.const_mul _).const_add _) hmove hunmove (fun z => by simp) t7 (F₀.goodM V)
      (F₀.good V hV hE) ?_ e₀ e₁ hZp hZp'
    · rw [← hν₀] at key
      rw [hμ,Measure.map_map measurable_snd hGm,← F₀.rev V' hV',
        ← Measure.map_smul _ (hXm V').aemeasurable]
      have h := Measure.map_mono key (hXm V')
      rw [Measure.map_map (hXm V') hmove] at h
      exact h
    · intro z z' hz hz' hG hG'
      have h := t8 z z' hz hz' hG.1 hG'.1 hG.2 hG'.2
      have e : a₀+D.b*DelTransportIncrement D p V V' T z-
          (a₀+D.b*DelTransportIncrement D p V V' T z') =
          D.b*(DelTransportIncrement D p V V' T z-DelTransportIncrement D p V V' T z') := by ring
      change |_| ≤ _
      rw [e,abs_mul,abs_of_nonneg hb0]
      exact mul_le_mul_of_nonneg_left h hb0

end SigmaModel.DelPairedReverse
