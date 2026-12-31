module

public import SigmaModel.Proofs.Cal.ForwardStage.Bind
public import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
public import SigmaModel.Proofs.Cal.ForwardStage.Vertices
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel

/-!
# Terminal readout of a marked run, P2:L4646
After the terminal cutoff, appending the conditional vertex draws gives the joint law
of the preceding spin field and the final vertex array.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal

namespace SigmaModel.CalForwardStage

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
  {E : Reference D ref} {r : Rules}

theorem terminal_input (hE : E.Valid r) :
    letI := s.levelNeZero hs ref (Fin.last s.J)
    letI := (D.terminal ref).order
    (D.terminal ref).data.input.map Prod.fst = E.P.map (Run.v (Fin.last s.J)) := by
  let i := Fin.last s.J
  let := s.levelNeZero hs ref i
  let := (D.terminal ref).order
  let d := (D.terminal ref).data
  have hCI := hE.1
  have h := hCI.2.2.2.2.2.2.1 ref
  obtain ⟨hp, hsm, hstep, hb, _⟩ := h.2.2.2
  have hguard := (hCI.2.2.2.2.2.2.2.2.2.2.2.1 ref i).1
  have hR := hs.2.2.2.2.2.2.2.2.1 ref i.val (by omega)
  have ht := HistoryTerminalKernel.proof s.n hs.1 r.t r.Cmove r.Pmove r.cDrop r.cPath
    hp.positive.1 hp.positive.2.2.1 hp.positive.2.2.2 _ hR hguard d hp hsm
    ((D.laws ref).U i) r.a₂ r.cut hstep
  have hv := hE.2.2.2.2.2.1.2.1 i
  change d.input.map Prod.fst = _
  rw [ht.1, hv, LawData.LevelLaw]
  exact congrArg (fun b => compactLaw r.t b ((D.laws ref).U i)) hb

theorem terminal_draw (sampling : CalSamplingLaw.Stmt) (hr : r.Valid) (hE : E.Valid r)
    [NeZero (s.sideAt ref (Fin.last s.J) / s.mesh)] :
    let i := Fin.last s.J
    letI := s.levelNeZero hs ref i
    letI := (D.terminal ref).order
    let d := (D.terminal ref).data
    ∃ F : Level s ref i × SiteUniforms (s.sideAt ref i) → VArray s ref i, Measurable F ∧
      (∀ y q q' u u', Set.EqOn q q' (incident (R := s.sideAt ref i) (K := s.mesh) y) →
        (∀ x ∈ incident (R := s.sideAt ref i) (K := s.mesh) y, u x = u' x) →
        F (q,u) y = F (q',u') y) ∧
      ((d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, z.1.1))).prod
        (siteUniformLaw (s.sideAt ref i))).map (fun z => (z.1.1, F (z.1.2,z.2))) =
        E.P.map (fun z => (z.v i,z.ω)) := by
  let i := Fin.last s.J
  let R := s.sideAt ref i
  let := s.levelNeZero hs ref i
  let := (D.terminal ref).order
  let d := (D.terminal ref).data
  have hn := hs.1
  have hK : 0 < s.mesh := hs.2.2.2.1
  have he := hE
  obtain ⟨hCI, hAppend, hS, hM, _, hLaw, hDraw, hVert, _, _⟩ := he
  have hmesh := hCI.2.2.1
  have hleg : 3 ≤ R/s.mesh := by
    rw [hmesh]
    exact hCI.2.2.2.2.2.1 ref i.val (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, hK₂, _⟩ := hr
  have hK₂' : 2 ≤ s.mesh := hmesh ▸ hK₂
  obtain ⟨cK, hcK, hPieces⟩ := hS
  let p : VArray s ref i → Level s ref i := output E.samplers
  have hsamp := sampling s.n hn s.mesh R hK₂' hleg r.a₂ r.cut ha.le cK hcK E.samplers
    hPieces (fun _ => 0) measurable_const ⟨0, by simp⟩
  have hp : Measurable p := hsamp.1
  have hpa (ω : VArray s ref i) : outputAdmissible (K := s.mesh) r.a₂ (p ω) :=
    (hsamp.2.2.2.2.1 ω).1
  have hPost := hVert i
  have hB := hM.2.2.2.2.2.2.2.1 i
  have hBy := hM.2.2.2.2.2.2.2.2.1 i
  obtain ⟨F,hF,hFl,hFm⟩ := vertex_sampler hK (by omega : 0 < s.n) r.a₂ (E.vertexBack i)
    (E.vertexSite i) hPost.2.2.1 hPost.2.2.2.2
  have := hM.1
  have hObs := hM.2.2.2.2.2.1 i
  let μ := E.P.map (Run.v i)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_v i).aemeasurable).2 inferInstance
  have hJ : (μ ⊗ₘ E.observe i).map (fun z => (z.1,p z.2)) =
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2,z.1.1)) := by
    have hj := (hDraw i).1
    have hterm := hAppend.1
    dsimp only [μ]
    rw [hLaw.2.1 i]
    rw [show E.appended i = D.terminal ref from hterm] at hj
    exact hj
  refine ⟨F,hF,hFl,?_⟩
  rw [← hJ, reference_terminal_forward hE]
  exact redraw_jointLaw μ (siteUniformLaw R) (E.observe i) (E.vertexBack i) p hp F hF
    ((ae_levelSupport hE i).mono fun q hq => hPost.2.2.2.1 q hq)
    (fun ω => hFm (p ω) (hpa ω))

end SigmaModel.CalForwardStage

