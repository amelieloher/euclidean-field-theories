module

public import SigmaModel.Statements.Tilt.DescentRuns
public import SigmaModel.Statements.Tilt.FailAssembly

/-!
# TiltDescentMarginal from the laws of the two runs, P2:L5615–5621
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

theorem TiltDescentMarginal.proof_of (hRec : TiltRecordedReference.Stmt)
    (hRuns : TiltDescentRuns.Stmt) (hTilt : CalTiltProjection.Stmt) :
    TiltDescentMarginal.Stmt := by
  intro r hv s hs D E hE C P' Cs κ hκ k lo hi hk hlo T _ hac π hπ Q hQ
  obtain ⟨P, hP⟩ := hRec r hv s hs D E hE
  obtain ⟨hm, hm1, hm2, h⟩ := hRuns r hv s hs D E hE P hP C P' Cs κ hκ k lo hi hk hlo
  obtain ⟨h1, h2⟩ := h T hac π hπ Q hQ
  have hvm := fun i => FailAsm.measurable_v (s := s) i
  have hread : Measurable fun z : RunPart D lo hi => z.1 ⟨hi, hlo, le_rfl⟩ :=
    (measurable_pi_apply (X := fun l : LevelsIn s lo hi => Cal.Level s true l.val)
      ⟨hi, hlo, le_rfl⟩).comp measurable_fst
  obtain ⟨hT0, -, hacT, -⟩ := hTilt r s hs D E hE T inferInstance hac k
  have hU : (recordedLift E P k T).map Prod.fst = E.Uk k T := by
    have : IsProbabilityMeasure ((E.T0 T).map (Cal.Run.v k)) :=
      ⟨by rw [Measure.map_apply (hvm k) MeasurableSet.univ]; simp⟩
    exact FailAsm.recordedLift_fst r E hE P hP k T (hacT.map (hvm k))
  have hfield : Measurable fun ω : DescentSample D => ω.1 hi :=
    (measurable_pi_apply (X := FieldPair s) hi).comp measurable_fst
  constructor
  · rw [Measure.map_map measurable_fst hfield, ← hU, Measure.map_map (hvm hi) measurable_fst]
    have := congrArg (fun m => m.map fun z : RunPart D lo hi => z.1 ⟨hi, hlo, le_rfl⟩) h1
    simp only at this
    rw [Measure.map_map hread hm1, Measure.map_map hread hm] at this
    exact this
  · rw [Measure.map_map measurable_snd hfield, ← hP.2.1, Measure.map_map (hvm hi) measurable_fst]
    have := congrArg (fun m => m.map fun z : RunPart D lo hi => z.1 ⟨hi, hlo, le_rfl⟩) h2
    simp only at this
    rw [Measure.map_map hread hm2, Measure.map_map hread hm] at this
    exact this

end SigmaModel
