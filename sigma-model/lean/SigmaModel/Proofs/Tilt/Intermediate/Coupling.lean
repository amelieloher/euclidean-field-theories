module

public import SigmaModel.Proofs.Tilt.Intermediate.Gains
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.CouplingLift
public import SigmaModel.Proofs.Tilt.Assembled.TiltDescentMarginal
public import SigmaModel.Proofs.Tilt.PathCouple.Proof
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Couplings for TiltIntermediate (P2:L5624, P2:L5661–5667)
Restart the paired descent at the output of the projected coupling. Read the
gain moments from its marginal records and lift the final paired fields to runs.
The standard Borel argument follows this repository's Tilt/InitialCoupling/Proof.lean.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true} {G : Finset (Anchor s)}

/-- Project a coupling of the runs to their two fields. -/
theorem coupling_fields (lo : Fin (s.J+1))
    {μ ν : Measure (Cal.Run s true)} {π : Measure (Cal.Run s true × Cal.Run s true)}
    (hπ : Bg.IsCoupling μ ν π) :
    Bg.IsCoupling (μ.map (Cal.Run.v lo)) (ν.map (Cal.Run.v lo))
      (π.map (Prod.map (Cal.Run.v lo) (Cal.Run.v lo))) := by
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) lo
  refine ⟨?_, ?_⟩
  · rw [Measure.map_map measurable_fst (hv.prodMap hv), ← hπ.1,
      Measure.map_map hv measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd (hv.prodMap hv), ← hπ.2,
      Measure.map_map hv measurable_snd]
    rfl

/-- A paired descent started at a projected coupling of the two runs. -/
theorem descent_of_coupling (hr : r.Valid) (hE : E.Valid r) (k lo hi : Fin (s.J+1))
    (hlo : lo ≤ hi) (T : Measure (Cal.Run s true)) [IsProbabilityMeasure (E.Uk k T)]
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l))
    (hκ : ∀ l, IsMarkovKernel (κ l))
    (π : G → Measure (Cal.Run s true × Cal.Run s true))
    (hπ : ∀ x, Bg.IsCoupling (E.Uk k T) E.P (π x)) :
    ∃ Q : G → Measure (DescentSample D),
      ∀ x, IsDescent D lo hi κ ((π x).map (Prod.map (Cal.Run.v lo) (Cal.Run.v lo))) (Q x) := by
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) lo
  have h (x : G) : IsProbabilityMeasure (π x) := by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure (Cal.Run s true) => μ Set.univ) (hπ x).1
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using h
  have hh (x : G) :=
    have := h x
    TiltPathCouple.proof r hr s hs D hE.1 lo hi hlo κ hκ
      ((π x).map (Prod.map (Cal.Run.v lo) (Cal.Run.v lo)))
      ((Measure.isProbabilityMeasure_map_iff (hv.prodMap hv).aemeasurable).mpr inferInstance)
  choose Q hQ using hh
  exact ⟨Q, hQ⟩

theorem chord_secondMoment_of_coupling (lo hi : Fin (s.J+1))
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (π : G → Measure (Cal.Run s true × Cal.Run s true)) (Q : G → Measure (DescentSample D))
    (hQ : ∀ x, IsDescent D lo hi κ ((π x).map (Prod.map (Cal.Run.v lo) (Cal.Run.v lo))) (Q x))
    (a : Site 0 0) :
    average Q (fun x ω => (chordAt ω lo (placeAt lo x.val a))^2) =
      (∑ x : G, ∫⁻ z, ENNReal.ofReal (dist (z.1.v lo (placeAt lo x.val a))
        (z.2.v lo (placeAt lo x.val a))) ^ (2:ℝ) ∂π x) / (G.card : ℝ≥0∞) := by
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) lo
  simp only [average, Fintype.card_coe, ENNReal.rpow_two]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let f : FieldPair s lo → ℝ≥0∞ := fun z =>
    (edist (z.1 (placeAt lo x.val a)) (z.2 (placeAt lo x.val a)))^2
  have hf : Measurable f := (((measurable_pi_apply _).comp measurable_fst).edist
    ((measurable_pi_apply _).comp measurable_snd)).pow_const _
  calc
    _ = ∫⁻ z, f z ∂((Q x).map fun ω => ω.1 lo) :=
      (lintegral_map hf (PathSumAsm.measurable_field lo)).symm
    _ = _ := by
      rw [(hQ x).2.1, lintegral_map hf (hv.prodMap hv)]
      simp only [f, Prod.map_fst, Prod.map_snd, edist_dist]

private theorem standardBorel_run (s : Schedule) : StandardBorelSpace (Cal.Run s true) := by
  have : PolishSpace (Sph s.n) := Metric.isClosed_sphere.polishSpace
  have : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have : ∀ i, StandardBorelSpace (Cal.Level s true i) := fun i => by infer_instance
  have : ∀ i, StandardBorelSpace (Cal.VArray s true i) := fun i => by infer_instance
  have : StandardBorelSpace (Cal.Core s true) := by infer_instance
  have : StandardBorelSpace (Cal.Draws s true) := by infer_instance
  infer_instance

/-- Lifting the last pair of fields back to runs preserves all chord costs at that level. -/
theorem lift_descent (hE : E.Valid r) {U : Measure (Cal.Run s true)} [IsProbabilityMeasure U]
    (hi : Fin (s.J+1)) (Q : G → Measure (DescentSample D))
    (hm : ∀ x, Bg.IsCoupling (U.map (Cal.Run.v hi)) (E.P.map (Cal.Run.v hi))
      ((Q x).map fun ω => ω.1 hi)) :
    ∃ π : G → Measure (Cal.Run s true × Cal.Run s true),
      (∀ x, Bg.IsCoupling U E.P (π x)) ∧ ∀ a : Site 0 0,
      (∑ x : G, ∫⁻ z, edist (z.1.v hi (placeAt hi x.val a))
        (z.2.v hi (placeAt hi x.val a)) ∂π x) / (G.card : ℝ≥0∞) =
        average Q (fun x ω => chordAt ω hi (placeAt hi x.val a)) := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) hi
  have := standardBorel_run s
  have h (x : G) := Bg.CouplingLift.proof (Cal.Run s true) (Cal.Run s true)
    (Cal.Level s true hi) (Cal.Level s true hi) U E.P
    (Cal.Run.v hi) (Cal.Run.v hi) hv hv _ (hm x)
  choose π hπ hmap using h
  refine ⟨π, hπ, fun a => ?_⟩
  simp only [average, Fintype.card_coe]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let f : FieldPair s hi → ℝ≥0∞ := fun p =>
    edist (p.1 (placeAt hi x.val a)) (p.2 (placeAt hi x.val a))
  have hf : Measurable f := ((measurable_pi_apply _).comp measurable_fst).edist
    ((measurable_pi_apply _).comp measurable_snd)
  calc
    _ = ∫⁻ p, f p ∂((π x).map (Prod.map (Cal.Run.v hi) (Cal.Run.v hi))) :=
      (lintegral_map hf (hv.prodMap hv)).symm
    _ = _ := by rw [hmap x, lintegral_map hf (PathSumAsm.measurable_field hi)]; rfl

end SigmaModel.TiltIntermediate
