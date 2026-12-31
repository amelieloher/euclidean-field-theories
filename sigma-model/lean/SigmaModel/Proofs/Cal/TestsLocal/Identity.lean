module

public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Proofs.Cal.TestsLocal.Basic
public import SigmaModel.Proofs.Cal.RestrictedCoupling.AppendLaw

/-!
# `CalTestsPosteriorIdentity`
P2:L5160, L5175–5178. `Reference.Y` is a version of the conditional mean of the microscopic
average given the output of the appended cutoff. The appended draws depend on the run only
through the field of level `i`, and by the draw equations the joint law of that field and the
output is the law of the output composed with the appended reverse kernel.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalTestsPosteriorIdentity

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules} {E : Reference D true}

/-- A function of the core integrated over an output event of the appended draws: the event is
replaced by its probability given the field of level `i`. -/
theorem setIntegral_output (hE : E.Valid r) (i : Fin (s.J+1))
    (hM : Measurable (Run.M (s := s) (ref := true) E.samplers i))
    (hout : Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : Core s true → F) (hh : StronglyMeasurable h) (C : ℝ) (hC : ∀ c, ‖h c‖ ≤ C)
    (B : Set (Level s true i)) (hB : MeasurableSet B) :
    (∫ z in Run.M E.samplers i ⁻¹' B, h z.1 ∂E.P) =
      ∫ z, ((E.observe i (z.v i)).map
        (output (K := s.mesh) E.samplers)).real B • h z.1 ∂E.P := by
  have hMk : E.Markov := hE.2.2.2.1
  have hL : E.LawEquations r.t := hE.2.2.2.2.2.1
  have := hMk.1
  have := hMk.2.2.2.2.2.2.2.2.2
  have hprod : E.P = (E.P.map Prod.fst) ⊗ₘ E.jointDraws := hL.2.2.2.2.2.2.2
  set g : Run s true → F := (Run.M E.samplers i ⁻¹' B).indicator (fun z => h z.1) with hg
  have hgm : StronglyMeasurable g :=
    (hh.comp_measurable measurable_fst).indicator (hM hB)
  have hgi : Integrable g E.P := by
    refine Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ fun z => ?_)
    exact (norm_indicator_le_norm_self _ _).trans (hC _)
  have hinner : ∀ c : Core s true, (∫ d, g (c, d) ∂E.jointDraws c) =
      ((E.observe i (c.2 i)).map (output (K := s.mesh) E.samplers)).real B • h c := by
    intro c
    have hf : Measurable (fun d : Draws s true => d.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hA : MeasurableSet ((fun d : Draws s true =>
        output (K := s.mesh) E.samplers (d.2 i)) ⁻¹' B) := hout.comp hf hB
    change (∫ d, ((fun d : Draws s true =>
      output (K := s.mesh) E.samplers (d.2 i)) ⁻¹' B).indicator (fun _ => h c) d
        ∂E.jointDraws c) = _
    rw [integral_indicator_const _ hA,
      ← (CalRestrictedCoupling.draws_marginals E hMk hL c).1 i, Measure.map_map hout hf,
      map_measureReal_apply (μ := E.jointDraws c) (hout.comp hf) hB]
    rfl
  rw [← integral_indicator (hM hB), ← hg]
  have hcore : (∫ z, g z ∂E.P) = ∫ c, ∫ d, g (c, d) ∂E.jointDraws c ∂(E.P.map Prod.fst) := by
    have h := Measure.integral_compProd (μ := E.P.map Prod.fst) (κ := E.jointDraws)
      (f := g) (by rwa [← hprod])
    rwa [← hprod] at h
  rw [hcore, integral_congr_ae (ae_of_all _ hinner)]
  have hv : Measurable (fun c : Core s true => c.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have := hMk.2.2.2.2.2.1 i
  have hk : Measurable fun c : Core s true =>
      ((E.observe i (c.2 i)).map (output (K := s.mesh) E.samplers)).real B := by
    refine Measurable.ennreal_toReal ?_
    exact (Measure.measurable_coe hB).comp
      (((Measure.measurable_map _ hout).comp (E.observe i).measurable).comp hv)
  exact integral_map measurable_fst.aemeasurable
    (hk.stronglyMeasurable.smul hh).aestronglyMeasurable

/-- The joint law of the output of the appended cutoff and the field of level `i`. -/
theorem law_output_level (hE : E.Valid r) (i : Fin (s.J+1))
    (hout : Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers)) :
    E.P.map (fun z => (z.M E.samplers i, z.v i)) =
      (E.P.map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i := by
  have := s.levelNeZero hs true i
  let := (E.appended i).order
  have hMk : E.Markov := hE.2.2.2.1
  have hL : E.LawEquations r.t := hE.2.2.2.2.2.1
  have hdraw : E.DrawEquations r := hE.2.2.2.2.2.2.1
  have hf : Measurable (fun d : Draws s true => d.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hmarg := fun c => (CalRestrictedCoupling.draws_marginals E hMk hL c).1 i
  have hlaw := (CalRestrictedCoupling.output_law E hE i _ hf hmarg).2
  obtain ⟨hJ, hsnd, hswap⟩ := hdraw i
  have hJP := hlaw.trans hJ.symm
  have hv : Measurable (Run.v (s := s) (ref := true) i) :=
    (measurable_pi_apply i).comp measurable_fst.snd
  have hM : Measurable (Run.M E.samplers i) := hout.comp (hf.comp measurable_snd)
  have hpair : Measurable (fun z : Run s true => (z.v i, z.M E.samplers i)) := hv.prodMk hM
  change E.P.map (fun z => (z.v i, z.M E.samplers i)) = _ at hJP
  have h1 : E.P.map (fun z => (z.M E.samplers i, z.v i)) =
      (E.P.map (fun z => (z.v i, z.M E.samplers i))).map Prod.swap := by
    rw [Measure.map_map measurable_swap hpair]
    rfl
  have h2 : E.P.map (Run.M E.samplers i) =
      (E.P.map (fun z => (z.v i, z.M E.samplers i))).map Prod.snd := by
    rw [Measure.map_map measurable_snd hpair]
    rfl
  rw [h1, h2, hJP, hswap, hsnd]

end SigmaModel.CalTestsPosteriorIdentity

namespace SigmaModel

open Compact Stiff Cal CalTestsPosteriorIdentity

/-- `Reference.Y` is a version of the posterior mean of the microscopic average given the
output of the appended cutoff (P2:L5160, L5175–5178). -/
theorem CalTestsPosteriorIdentity.proof : CalTestsPosteriorIdentity.Stmt := by
  intro s hs D r E hE i j _ x
  dsimp only
  have hMk : E.Markov := hE.2.2.2.1
  have := hMk.1
  have := hMk.2.2.2.2.1 i
  obtain ⟨cK, -, hS⟩ := hE.2.2.1
  have hout := CalRestrictedCoupling.measurable_samplerOutput (R := s.sideAt true i)
    hs.2.2.2.1 hS
  have hM : Measurable (Run.M E.samplers i) :=
    hout.comp ((measurable_pi_apply i).comp measurable_snd.snd)
  have hv : Measurable (Run.v (s := s) (ref := true) i) :=
    (measurable_pi_apply i).comp measurable_fst.snd
  have hYm := CalTestsLocal.stronglyMeasurable_Y (E := E) hMk i j x
  have hmm := CalTestsLocal.stronglyMeasurable_meanX (E := E) hMk i j x
  have hYi : Integrable (fun z => E.Y i j (z.M E.samplers i) x) E.P :=
    Integrable.of_bound (hYm.comp_measurable hM).aestronglyMeasurable _
      (ae_of_all _ fun z => CalTestsLocal.norm_Y_le hMk i j x _)
  refine ⟨hYm.measurable.comp hM, hYi, CalTestsLocal.integrable_X hs j x E.P, fun B hB => ?_⟩
  -- the left side is the integral of the conditional mean given the field of level `i`
  set K : Level s true i → ℝ := fun V =>
    ((E.observe i V).map (output (K := s.mesh) E.samplers)).real B with hK
  have hXm : Measurable fun c : Core s true => s.β ^ spinNu s.n 1 •
      Cal.average s hs true 0 j (fun y => (c.1 y : Amb s.n)) x :=
    (CalTestsLocal.measurable_scaledAverage (hs := hs) j x).comp measurable_fst
  have hXn : ∀ c : Core s true, ‖s.β ^ spinNu s.n 1 •
      Cal.average s hs true 0 j (fun y => (c.1 y : Amb s.n)) x‖ ≤ s.β ^ spinNu s.n 1 :=
    fun c => CalTestsLocal.norm_scaledAverage_le hs j x c.1
  have hleft : (∫ z in Run.M E.samplers i ⁻¹' B, z.X hs j x ∂E.P) =
      ∫ z, K (z.v i) • z.X hs j x ∂E.P :=
    setIntegral_output hE i hM hout _ hXm.stronglyMeasurable _ hXn B hB
  have hmean : (∫ z in Run.M E.samplers i ⁻¹' B, E.meanX i j (z.v i) x ∂E.P) =
      ∫ z, K (z.v i) • E.meanX i j (z.v i) x ∂E.P :=
    setIntegral_output hE i hM hout (fun c => E.meanX i j (c.2 i) x)
      (hmm.comp_measurable ((measurable_pi_apply i).comp measurable_snd))
      (s.β ^ spinNu s.n 1) (fun c => CalTestsLocal.norm_meanX_le hMk i j x _) B hB
  have hKm : Measurable K := by
    have := hMk.2.2.2.2.2.1 i
    refine Measurable.ennreal_toReal ?_
    exact (Measure.measurable_coe hB).comp
      ((Measure.measurable_map _ hout).comp (E.observe i).measurable)
  have hKn : ∀ V, ‖K V‖ ≤ 1 := fun V => by
    have := hMk.2.2.2.2.2.1 i
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have : IsProbabilityMeasure ((E.observe i V).map (output (K := s.mesh) E.samplers)) :=
      (Measure.isProbabilityMeasure_map_iff hout.aemeasurable).mpr inferInstance
    exact measureReal_le_one
  -- disintegration over the field of level `i`
  have hdis : (∫ z, K (z.v i) • z.X hs j x ∂E.P) =
      ∫ z, K (z.v i) • E.meanX i j (z.v i) x ∂E.P := by
    have hL : E.LawEquations r.t := hE.2.2.2.2.2.1
    have := hMk.2.2.2.2.2.2.1 i
    have : IsProbabilityMeasure (E.P.map (Run.v i)) :=
      (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
    set G : Level s true i × Run s true → Amb s.n := fun p => K p.1 • p.2.X hs j x with hG
    have hGm : StronglyMeasurable G :=
      (hKm.comp measurable_fst).stronglyMeasurable.smul
        ((CalTestsLocal.measurable_X j x).comp measurable_snd).stronglyMeasurable
    have hGi : Integrable G (E.P.map (Run.v i) ⊗ₘ E.givenV i) := by
      refine Integrable.of_bound hGm.aestronglyMeasurable (1 * s.β ^ spinNu s.n 1)
        (ae_of_all _ fun p => ?_)
      rw [hG, norm_smul]
      exact mul_le_mul (hKn _) (CalTestsLocal.norm_X_le hs j x _) (norm_nonneg _) zero_le_one
    have h1 : (∫ z, K (z.v i) • z.X hs j x ∂E.P) =
        ∫ p, G p ∂(E.P.map (Run.v i) ⊗ₘ E.givenV i) := by
      rw [← hL.2.2.1 i,
        integral_map (φ := fun z : Run s true => (z.v i, z))
          (hv.prodMk measurable_id').aemeasurable hGm.aestronglyMeasurable]
    rw [h1, Measure.integral_compProd hGi,
      integral_map (f := fun V => K V • E.meanX i j V x) hv.aemeasurable
        (hKm.stronglyMeasurable.smul hmm).aestronglyMeasurable |>.symm]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    exact integral_smul (K V) _
  -- the output and the field of level `i`
  have hright : (∫ z in Run.M E.samplers i ⁻¹' B, E.Y i j (z.M E.samplers i) x ∂E.P) =
      ∫ z in Run.M E.samplers i ⁻¹' B, E.meanX i j (z.v i) x ∂E.P := by
    have : IsProbabilityMeasure (E.P.map (Run.M E.samplers i)) :=
      (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
    set G : Level s true i × Level s true i → Amb s.n :=
      (Prod.fst ⁻¹' B).indicator (fun p => E.meanX i j p.2 x) with hG
    have hGm : StronglyMeasurable G :=
      (hmm.comp_measurable measurable_snd).indicator (measurable_fst hB)
    have hGi : Integrable G (E.P.map (Run.M E.samplers i) ⊗ₘ E.appendReverse i) := by
      refine Integrable.of_bound hGm.aestronglyMeasurable (s.β ^ spinNu s.n 1)
        (ae_of_all _ fun p => ?_)
      exact (norm_indicator_le_norm_self _ _).trans (CalTestsLocal.norm_meanX_le hMk i j x _)
    have h1 : (∫ z in Run.M E.samplers i ⁻¹' B, E.meanX i j (z.v i) x ∂E.P) =
        ∫ p, G p ∂(E.P.map (Run.M E.samplers i) ⊗ₘ E.appendReverse i) := by
      rw [← law_output_level hE i hout,
        integral_map (hM.prodMk hv).aemeasurable hGm.aestronglyMeasurable,
        ← integral_indicator (hM hB)]
      rfl
    rw [h1, Measure.integral_compProd hGi, ← setIntegral_map (f := fun q => E.Y i j q x) hB
      hYm.aestronglyMeasurable hM.aemeasurable, ← integral_indicator hB]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ B
    · have h2 : ∀ V, G (q, V) = E.meanX i j V x := fun V =>
        Set.indicator_of_mem (s := Prod.fst ⁻¹' B) (by exact hq) _
      simp only [Set.indicator_of_mem hq, h2]
      rfl
    · have h2 : ∀ V, G (q, V) = 0 := fun V =>
        Set.indicator_of_notMem (s := Prod.fst ⁻¹' B) (by exact hq) _
      simp only [Set.indicator_of_notMem hq, h2, integral_zero]
  rw [hleft, hdis, ← hmean, hright]

end SigmaModel
