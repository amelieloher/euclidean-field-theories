module

public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Defs.Cal.Transitions
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The joint law of a level and its appended or terminal observation
For `CalRestrictedCoupling`, P2:L4573–4582, L4780–4793: the output of the vertex draws is
measurable, and the joint law of a level and the output of its draws is that of the appended step.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Stiff Cal

theorem measurable_boxRead {α : Type*} [MeasurableSpace α] {a b n : ℕ}
    {q : α → Config (Box a b) n} {v : α → Sph n} (hq : Measurable q) (hv : Measurable v)
    (x y : ℕ) : Measurable (fun w => boxRead (q w) x y (v w)) := by
  unfold boxRead
  by_cases hx : x < a+1
  · by_cases hy : y < b+1
    · simp only [hx, hy, dite_true]
      exact (measurable_pi_apply _).comp hq
    · simp only [hx, hy, dite_true, dite_false]
      exact hv
  · simp only [hx, dite_false]
    exact hv

/-- The output of the vertex draws is measurable in the draws. -/
theorem measurable_samplerOutput {R K n : ℕ} (hK : 0 < K) {a₂ cK : ℝ}
    {cut : PassProfile 1 2} {S : Samplers n} (hS : S.PiecesValid K a₂ cut cK) :
    Measurable (output (R := R) (K := K) S) := by
  have hwidth : ∀ (y : Site (R/K) (R/K)) (i : Fin 2),
      K ≤ sideLen y i ∧ sideLen y i ≤ 2*K := by
    intro y i
    have := Nat.mod_lt R hK
    unfold sideLen axisWidth
    split_ifs <;> omega
  have hcorner : ∀ y, Measurable (fun ω : Vertices R K n => corner ω y) :=
    fun y => (measurable_pi_apply y).fst
  have hside : ∀ y i, Measurable (fun ω : Vertices R K n => sideOutput S ω y i) := by
    intro y i
    refine (hS _ 0 (hwidth y i).1 (hwidth y i).2 (Or.inl rfl)).1.comp
      (Measurable.prodMk (Measurable.of_eval fun z => ?_)
        ((measurable_pi_apply _).comp (measurable_pi_apply y).snd))
    unfold sideBoundary
    by_cases hz : z.val.1.val = 0
    · simp only [hz, ite_true]
      exact hcorner y
    · simp only [hz, ite_false]
      exact hcorner _
  have hread : ∀ y i x, Measurable (fun ω : Vertices R K n => sideRead S ω y i x) :=
    fun y i x => measurable_boxRead (hside y i) (hcorner y) x 0
  have hface : ∀ y, Measurable (fun ω : Vertices R K n => faceOutput S ω y) := by
    intro y
    refine (hS _ _ (hwidth y 0).1 (hwidth y 0).2 (Or.inr (hwidth y 1))).1.comp
      (Measurable.prodMk (Measurable.of_eval fun z => ?_)
        ((measurable_pi_apply _).comp (measurable_pi_apply y).snd))
    unfold faceBoundary
    split_ifs <;> exact hread _ _ _
  refine Measurable.of_eval fun x => ?_
  unfold output
  exact measurable_boxRead (hface _) (hcorner _) _ _

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The joint law of a level and a draw with the right conditional law. -/
theorem level_draw_law {r : Cal.Rules} (E : Reference D true) (hM : E.Markov)
    (hL : E.LawEquations r.t) (i : Fin (s.J+1))
    (f : Draws s true → VArray s true i) (hf : Measurable f)
    (hmarg : ∀ c : Core s true, (E.jointDraws c).map f = E.observe i (c.2 i)) :
    E.P.map (fun z => (z.v i, f z.2)) =
      (D.laws true).LevelLaw r.t D.b i ⊗ₘ E.observe i := by
  obtain ⟨hP, -, -, -, -, hobs, -, -, -, hdraws⟩ := hM
  have := hdraws
  have := hobs i
  have hprod : E.P = (E.P.map Prod.fst) ⊗ₘ E.jointDraws := hL.2.2.2.2.2.2.2
  have hvm : Measurable (Run.v (s := s) (ref := true) i) :=
    (measurable_pi_apply i).comp measurable_fst.snd
  have hpair : Measurable (fun z : Run s true => (z.v i, f z.2)) :=
    hvm.prodMk (hf.comp measurable_snd)
  have hcore : Measurable (fun c : Core s true => c.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have : IsProbabilityMeasure ((D.laws true).LevelLaw r.t D.b i) := by
    rw [← hL.2.1 i]
    exact (Measure.isProbabilityMeasure_map_iff hvm.aemeasurable).mpr hP
  have hlevel : (E.P.map Prod.fst).map (fun c => c.2 i) =
      (D.laws true).LevelLaw r.t D.b i := by
    rw [Measure.map_map hcore measurable_fst, ← hL.2.1 i]
    rfl
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  let H : Level s true i → ℝ≥0∞ := fun V => ∫⁻ ω, g (V, ω) ∂E.observe i V
  have hH : Measurable H := hg.lintegral_kernel_prod_right'
  have hG : Measurable (fun z : Run s true => g (z.v i, f z.2)) := hg.comp hpair
  have e1 : ∫⁻ z, g (z.v i, f z.2) ∂E.P =
      ∫⁻ c, ∫⁻ d, g (c.2 i, f d) ∂E.jointDraws c ∂E.P.map Prod.fst := by
    have h := Measure.lintegral_compProd (μ := E.P.map Prod.fst) (κ := E.jointDraws) hG
    rw [← hprod] at h
    exact h
  have e2 : ∀ c : Core s true, ∫⁻ d, g (c.2 i, f d) ∂E.jointDraws c = H (c.2 i) := by
    intro c
    have hgc : Measurable (fun ω => g (c.2 i, ω)) := hg.comp measurable_prodMk_left
    change _ = ∫⁻ ω, g (c.2 i, ω) ∂E.observe i (c.2 i)
    rw [← hmarg c, lintegral_map hgc hf]
  rw [lintegral_map hg hpair, e1, Measure.lintegral_compProd hg, lintegral_congr e2,
    ← hlevel, lintegral_map hH hcore]

/-- The marginals of the draws given the core. -/
theorem draws_marginals {r : Cal.Rules} (E : Reference D true) (hM : E.Markov)
    (hL : E.LawEquations r.t) (c : Core s true) :
    (∀ i, (E.jointDraws c).map (fun d => d.2 i) = E.observe i (c.2 i)) ∧
      (E.jointDraws c).map (fun d => d.1) =
        E.observe (Fin.last s.J) (c.2 (Fin.last s.J)) := by
  have hobs := hM.2.2.2.2.2.1
  have : ∀ i, IsProbabilityMeasure (E.observe i (c.2 i)) := fun i => by
    have := hobs i
    infer_instance
  have hj : E.jointDraws c = ((E.observe (Fin.last s.J)) (c.2 (Fin.last s.J))).prod
      (Measure.pi fun i => E.observe i (c.2 i)) := hL.2.2.2.2.2.2.1 c
  refine ⟨fun i => ?_, ?_⟩
  · rw [hj]
    exact ((measurePreserving_eval (fun i => E.observe i (c.2 i)) i).comp
      measurePreserving_snd).map_eq
  · rw [hj]
    exact measurePreserving_fst.map_eq

/-- The joint law of a level and the appended or terminal observation, from the draw
equations. -/
theorem output_law {r : Cal.Rules} (E : Reference D true) (hE : E.Valid r)
    (i : Fin (s.J+1)) (f : Draws s true → VArray s true i) (hf : Measurable f)
    (hmarg : ∀ c : Core s true, (E.jointDraws c).map f = E.observe i (c.2 i)) :
    letI := s.levelNeZero hs true i
    letI := (E.appended i).order
    AEMeasurable (fun z => (z.v i, output (K := s.mesh) E.samplers (f z.2))) E.P ∧
    E.P.map (fun z => (z.v i, output (K := s.mesh) E.samplers (f z.2))) =
      (E.appended i).data.jointLaw.map
        (fun z => (((E.appended i).data.weights ∅).undo z.1 z.2, z.1.1)) := by
  have := s.levelNeZero hs true i
  let := (E.appended i).order
  obtain ⟨-, -, ⟨cK, -, hS⟩, hM, -, hL, hdraw, -⟩ := hE
  have hout := measurable_samplerOutput (R := s.sideAt true i) hs.2.2.2.1 hS
  have hvm : Measurable (Run.v (s := s) (ref := true) i) :=
    (measurable_pi_apply i).comp measurable_fst.snd
  have hpair : Measurable (fun z : Run s true => (z.v i, f z.2)) :=
    hvm.prodMk (hf.comp measurable_snd)
  have hg : Measurable (fun p : Level s true i × VArray s true i =>
      (p.1, output (K := s.mesh) E.samplers p.2)) :=
    measurable_fst.prodMk (hout.comp measurable_snd)
  refine ⟨(hg.comp hpair).aemeasurable, ?_⟩
  have hlaw := level_draw_law E hM hL i f hf hmarg
  refine Eq.trans ?_ (hdraw i).1
  refine Eq.trans ?_ (congrArg (Measure.map fun p : Level s true i × VArray s true i =>
    (p.1, output (K := s.mesh) E.samplers p.2)) hlaw)
  exact (Measure.map_map hg hpair).symm

end SigmaModel.CalRestrictedCoupling
