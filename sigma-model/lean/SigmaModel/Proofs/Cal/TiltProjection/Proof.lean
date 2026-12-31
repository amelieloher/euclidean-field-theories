module

public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Proofs.Cal.TiltProjection.Markov

/-!
# `CalTiltProjection`, P2:L4712–4721
Retaining a marginal of an absolutely continuous law and restoring the reference kernel contracts
the entropy. With `μᵢ` the law of the level field `i` under `P`, the reference is the restart
`givenV i ∘ₘ μᵢ`, so data processing for a measurable map and then for a Markov kernel gives both
entropy bounds. The restored marginals use that a restart from a supported field keeps that field,
and the common fine prefix is the Markov property of the reverse run.
-/

public section

namespace SigmaModel.CalTiltProjection

open MeasureTheory ProbabilityTheory InformationTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules} {E : Reference D true}

/-- The reference law is its own restart at every level. -/
private theorem restart_self (hE : E.Valid r) (i : Fin (s.J+1)) :
    E.restart i (E.P.map (Run.v i)) = E.P := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := isMarkov_givenV hE i
  have h : E.P.map (fun z => (z.v i, z)) = E.P.map (Run.v i) ⊗ₘ E.givenV i :=
    hE.2.2.2.2.2.1.2.2.1 i
  have hm : Measurable (fun z : Run s true => (z.v i, z)) :=
    (measurable_level i).prodMk measurable_id
  have h2 := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd hm] at h2
  change E.P.map id = E.givenV i ∘ₘ E.P.map (Run.v i) at h2
  rw [Measure.map_id] at h2
  exact h2.symm

/-- A law of the level field which is absolutely continuous with respect to the reference one
sits on the closed support. -/
private theorem support_of_ac (hE : E.Valid r) (i : Fin (s.J+1))
    {ν : Measure (Level s true i)} (hν : ν ≪ E.P.map (Run.v i)) :
    ν (levelSupport D r.t true i)ᶜ = 0 :=
  hν (hE.2.2.2.2.2.2.2.2.1 i)

/-- Restarting from an absolutely continuous probability law of a level field gives an absolutely
continuous probability law of runs, with no more entropy than that of the field. -/
private theorem restart_facts (hE : E.Valid r) (i : Fin (s.J+1))
    (ν : Measure (Level s true i)) [IsProbabilityMeasure ν] (hν : ν ≪ E.P.map (Run.v i)) :
    IsProbabilityMeasure (E.restart i ν) ∧ E.restart i ν ≪ E.P ∧
      klDiv (E.restart i ν) E.P ≤ klDiv ν (E.P.map (Run.v i)) := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := isMarkov_givenV hE i
  have hself := restart_self hE i
  unfold Reference.restart at hself ⊢
  refine ⟨inferInstance, ?_, ?_⟩
  · have h := hν.comp_right (E.givenV i)
    rwa [hself] at h
  · have h := klDiv_comp_right_le ν (E.P.map (Run.v i)) (E.givenV i)
    rwa [hself] at h

/-- Retaining the level field `i` of an absolutely continuous law and restarting from it. -/
private theorem retain_facts (hE : E.Valid r) (i : Fin (s.J+1))
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P) :
    IsProbabilityMeasure (E.restart i (T.map (Run.v i))) ∧
      E.restart i (T.map (Run.v i)) ≪ E.P ∧
      (E.restart i (T.map (Run.v i))).map (Run.v i) = T.map (Run.v i) ∧
      klDiv (E.restart i (T.map (Run.v i))) E.P ≤ klDiv T E.P := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hm := measurable_level (s := s) i
  have : IsProbabilityMeasure (T.map (Run.v i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hac : T.map (Run.v i) ≪ E.P.map (Run.v i) := hT.map hm
  obtain ⟨h1, h2, h3⟩ := restart_facts hE i _ hac
  exact ⟨h1, h2, restart_map_level hE i _ (support_of_ac hE i hac),
    h3.trans (klDiv_map_le T E.P hm)⟩

end SigmaModel.CalTiltProjection

namespace SigmaModel

open MeasureTheory ProbabilityTheory InformationTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

/-- Retaining a marginal and restoring the reference kernel contracts entropy, and `T₀`, `Uₖ`
have the marginals and the common fine prefix of P2:L4712–4721. -/
theorem CalTiltProjection.proof : CalTiltProjection.Stmt := by
  intro r s hs D E hE T hTp hT i
  obtain ⟨h0p, h0ac, h0v, h0kl⟩ :=
    CalTiltProjection.retain_facts hE (Fin.last s.J) T hT
  change IsProbabilityMeasure (E.T0 T) at h0p
  change E.T0 T ≪ E.P at h0ac
  change (E.T0 T).map (Run.v (Fin.last s.J)) = T.map (Run.v (Fin.last s.J)) at h0v
  change klDiv (E.T0 T) E.P ≤ klDiv T E.P at h0kl
  obtain ⟨hUp, hUac, hUv, hUkl⟩ := CalTiltProjection.retain_facts hE i (E.T0 T) h0ac
  have hprefix : (E.T0 T).map (Run.prefix i) = (E.Uk i T).map (Run.prefix i) :=
    CalTiltProjection.restart_prefix hE i (Fin.last s.J) (Fin.le_last i)
      (T.map (Run.v (Fin.last s.J))) (CalTiltProjection.support_of_ac hE (Fin.last s.J)
        (hT.map (CalTiltProjection.measurable_level (s := s) (Fin.last s.J))))
  exact ⟨h0p, hUp, h0ac, hUac, h0v, hUv, hprefix.symm, h0kl, hUkl.trans h0kl⟩

end SigmaModel
