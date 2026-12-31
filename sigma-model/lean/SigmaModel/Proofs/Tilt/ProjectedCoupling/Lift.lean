module

public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Descent
public import SigmaModel.Proofs.Tilt.PathCouple.Proof
import SigmaModel.Proofs.Tilt.Assembled.TiltDescentMarginal
import SigmaModel.Proofs.Tilt.Recorded.Proof
import SigmaModel.Proofs.Tilt.DescentRuns.Main
import SigmaModel.Proofs.Cal.TiltProjection.Proof
import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
import SigmaModel.Proofs.Bg.Laws.Wasserstein.CouplingLift
import Mathlib.Topology.MetricSpace.Polish

/-!
# The coupled descents of the anchors and the lift to runs

Support for `TiltProjectedCoupling` (P2:L5615–5621, L5660): the descents started at the couplings
of the level `i`, and a coupling of the runs with the law of the two fields at level `t`.
The standard Borel argument follows this repository's `Tilt/InitialCoupling/Proof.lean`.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- A descent from the projected coupling of level `i`, for every anchor. -/
theorem exists_descents {X : Type*} (hr : r.Valid) (hE : E.Valid r) {i t : Fin (s.J+1)}
    (hit : i ≤ t) {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (hκ : ∀ l, IsMarkovKernel (κ l))
    (π : X → Measure (Cal.Run s true × Cal.Run s true)) [∀ x, IsProbabilityMeasure (π x)] :
    ∃ Q : X → Measure (DescentSample D),
      ∀ x, IsDescent D i t κ ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) (Q x) := by
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) i
  have h := fun x : X => TiltPathCouple.proof r hr s hs D hE.1 i t hit κ hκ
    ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i)))
    ((Measure.isProbabilityMeasure_map_iff (hv.prodMap hv).aemeasurable).mpr inferInstance)
  choose Q hQ using h
  exact ⟨Q, hQ⟩

private theorem standardBorel_run (s : Schedule) : StandardBorelSpace (Cal.Run s true) := by
  have : PolishSpace (Sph s.n) := Metric.isClosed_sphere.polishSpace
  have : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have : ∀ i, StandardBorelSpace (Cal.Level s true i) := fun i => by infer_instance
  have : ∀ i, StandardBorelSpace (Cal.VArray s true i) := fun i => by infer_instance
  have : StandardBorelSpace (Cal.Core s true) := by infer_instance
  have : StandardBorelSpace (Cal.Draws s true) := by infer_instance
  infer_instance

/-- A coupling of `U_i` with the reference whose fields at level `t` have the law of the end of
the descent. -/
theorem exists_lift (hr : r.Valid) (hE : E.Valid r) {i t : Fin (s.J+1)} (hit : i ≤ t)
    {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    {T : Measure (Cal.Run s true)} [IsProbabilityMeasure T] (hT : T ≪ E.P)
    {π : Measure (Cal.Run s true × Cal.Run s true)}
    (hπ : Bg.IsCoupling (E.Uk i T) E.P π) {Q : Measure (DescentSample D)}
    (hQ : IsDescent D i t κ (π.map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) Q) :
    ∃ γ : Measure (Cal.Run s true × Cal.Run s true), Bg.IsCoupling (E.Uk i T) E.P γ ∧
      ∀ F : FieldPair s t → ℝ≥0∞, Measurable F →
        (∫⁻ z, F (Cal.Run.v t z.1, Cal.Run.v t z.2) ∂γ) = ∫⁻ ω, F (ω.1 t) ∂Q := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hU : IsProbabilityMeasure (E.Uk i T) :=
    (CalTiltProjection.proof r s hs D E hE T inferInstance hT i).2.1
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) t
  have hm := (TiltDescentMarginal.proof_of TiltRecordedReference.proof TiltDescentRuns.proof
    CalTiltProjection.proof) r hr s hs D E hE C P Cs κ hκ i i t le_rfl hit T hT _
    (coupling_fields hπ) Q hQ
  have := standardBorel_run s
  obtain ⟨γ, hγ, hmap⟩ := Bg.CouplingLift.proof (Cal.Run s true) (Cal.Run s true)
    (Cal.Level s true t) (Cal.Level s true t) (E.Uk i T) E.P
    (Cal.Run.v t) (Cal.Run.v t) hv hv _ hm
  refine ⟨γ, hγ, fun F hF => ?_⟩
  have hlev : Measurable fun ω : DescentSample D => ω.1 t :=
    (measurable_pi_apply (X := FieldPair s) t).comp measurable_fst
  have h := congrArg (fun μ => ∫⁻ p, F p ∂μ) hmap
  rw [lintegral_map hF (hv.prodMap hv), lintegral_map hF hlev] at h
  exact h

end SigmaModel.TiltProjectedCoupling
