module

public import SigmaModel.Statements.Cal.Entropy
public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Proofs.Cal.TestsLocal.Identity
public import SigmaModel.Proofs.Cal.ReverseMGF.Variation
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The reference experiment under a change of density, for `CalTestsLimit` (P2:L5179–5189)

The appended output lies in the output support and the level fields in the compact supports.
The law `T₀` is a probability, absolutely continuous with respect to the reference law, with no
larger entropy. A law of the appended output is completed by the reference draws: the completed
law keeps the law of the output, restores the field of the level by the appended reverse kernel,
and has no larger entropy. The restoration estimate compares it with the law at hand.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)}

theorem measurable_output_draws (hE : E.Valid r) (i : Fin (s.J+1)) :
    Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers) := by
  have _ := s.levelNeZero hs true i
  obtain ⟨cK, -, hS⟩ := hE.2.2.1
  exact CalRestrictedCoupling.measurable_samplerOutput (R := s.sideAt true i) hs.2.2.2.1 hS

theorem measurable_appendedOutput (hE : E.Valid r) (i : Fin (s.J+1)) :
    Measurable (Run.M (s := s) (ref := true) E.samplers i) :=
  (measurable_output_draws hE i).comp ((measurable_pi_apply i).comp measurable_snd.snd)

theorem measurable_level (i : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := true) i) :=
  (measurable_pi_apply i).comp measurable_fst.snd

/-- The field of a level lies in its compact support. -/
theorem ae_level_mem (hE : E.Valid r) (i : Fin (s.J+1)) :
    ∀ᵐ z ∂E.P, z.v i ∈ levelSupport D r.t true i := by
  have h : (E.P.map (Run.v i)) (levelSupport D r.t true i)ᶜ = 0 :=
    hE.2.2.2.2.2.2.2.2.1 i
  exact ae_of_ae_map (measurable_level i).aemeasurable (mem_ae_iff.2 h)

/-- The output of the appended cutoff passes every terminal test. -/
theorem ae_output_mem (hE : E.Valid r) (i : Fin (s.J+1)) :
    ∀ᵐ z ∂E.P, z.M E.samplers i ∈ outputSupport s true i r.a₂ r.cut := by
  have _ := s.levelNeZero hs true i
  let := (E.appended i).order
  have hdraw : E.DrawEquations r := hE.2.2.2.2.2.2.1
  have hMk : E.Markov := hE.2.2.2.1
  have hL : E.LawEquations r.t := hE.2.2.2.2.2.1
  have hf : Measurable (fun d : Draws s true => d.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hmarg := fun c => (CalRestrictedCoupling.draws_marginals E hMk hL c).1 i
  have hlaw := (CalRestrictedCoupling.output_law E hE i _ hf hmarg).2
  obtain ⟨hJ, hsnd, -⟩ := hdraw i
  have hJP := hlaw.trans hJ.symm
  change E.P.map (fun z => (z.v i, z.M E.samplers i)) = _ at hJP
  have h2 : E.P.map (Run.M E.samplers i) =
      (E.P.map (fun z => (z.v i, z.M E.samplers i))).map Prod.snd := by
    rw [Measure.map_map measurable_snd
      ((measurable_level i).prodMk (measurable_appendedOutput hE i))]
    rfl
  rw [hJP, hsnd] at h2
  set passes : Bond (s.sideAt true i) → Level s true i → ℝ :=
    fun e q => terminalPass s.mesh 8 r.a₂ r.cut q e with hpass
  set B : Set (Level s true i) := {q | ¬ ∀ e, 0 < passes e q} with hB
  have hpm : ∀ e, Measurable (passes e) := fun e => by
    have h1 : Continuous fun q : Level s true i => chord q e := by
      unfold chord
      fun_prop
    exact r.cut.smooth.continuous.measurable.comp
      ((h1.measurable.const_mul _).div_const _)
  have hBm : MeasurableSet B := by
    have h : B = ⋃ e, {q | passes e q ≤ 0} := by
      ext q
      simp only [hB, Set.mem_ofPred_eq, not_forall, not_lt, Set.mem_iUnion]
    rw [h]
    exact MeasurableSet.iUnion fun e => measurableSet_le (hpm e) measurable_const
  have hzero : (E.P.map (Run.M E.samplers i)) B = 0 := by
    rw [h2]
    unfold terminalLaw
    rw [withDensity_apply _ hBm]
    refine (setLIntegral_congr_fun hBm fun q hq => ?_).trans lintegral_zero
    obtain ⟨e, he⟩ := not_forall.1 hq
    have he0 : passes e q = 0 := le_antisymm (not_lt.1 he) (r.cut.bounds _).1
    have hprod : (∏ e, passes e q) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) he0
    simp [hprod]
  have hae : ∀ᵐ q ∂E.P.map (Run.M E.samplers i), q ∉ B :=
    measure_eq_zero_iff_ae_notMem.1 hzero
  refine (ae_of_ae_map (measurable_appendedOutput hE i).aemeasurable hae).mono fun z hz => ?_
  exact subset_closure (not_not.1 hz)

/-- The reference law is the reverse run started from its own law of a level. -/
theorem reference_restart (hE : E.Valid r) (i : Fin (s.J+1)) :
    E.P = E.givenV i ∘ₘ E.P.map (Run.v i) := by
  have hMk : E.Markov := hE.2.2.2.1
  have hL : E.LawEquations r.t := hE.2.2.2.2.2.1
  have := hMk.1
  have := hMk.2.2.2.2.2.2.1 i
  have : IsProbabilityMeasure (E.P.map (Run.v i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_level i).aemeasurable).mpr inferInstance
  have h := congrArg (fun μ : Measure (Level s true i × Run s true) => μ.map Prod.snd)
    (hL.2.2.1 i)
  change (E.P.map (fun z => (z.v i, z))).map Prod.snd =
    (E.P.map (Run.v i) ⊗ₘ E.givenV i).snd at h
  rw [Measure.snd_compProd, Measure.map_map (g := Prod.snd) measurable_snd
    ((measurable_level i).prodMk measurable_id')] at h
  rw [← h]
  exact (Measure.map_id).symm

/-- The law `T₀` of a change of density: a probability, absolutely continuous with respect to the
reference law, with no larger entropy, started from a supported law of the last level. -/
theorem T0_facts (hE : E.Valid r) (T : Measure (Run s true)) [IsProbabilityMeasure T]
    (hT : T ≪ E.P) :
    IsProbabilityMeasure (E.T0 T) ∧ E.T0 T ≪ E.P ∧ klDiv (E.T0 T) E.P ≤ klDiv T E.P ∧
      Supported (T.map (Run.v (Fin.last s.J)))
        (levelSupport D r.t true (Fin.last s.J)) := by
  have hMk : E.Markov := hE.2.2.2.1
  have := hMk.1
  have := hMk.2.2.2.2.2.2.1 (Fin.last s.J)
  have hv := measurable_level (s := s) (Fin.last s.J)
  have : IsProbabilityMeasure (T.map (Run.v (Fin.last s.J))) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (E.P.map (Run.v (Fin.last s.J))) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have h0 : E.T0 T = E.givenV (Fin.last s.J) ∘ₘ T.map (Run.v (Fin.last s.J)) := rfl
  have hP := reference_restart hE (Fin.last s.J)
  refine ⟨?_, ?_, ?_, inferInstance, ?_⟩
  · rw [h0]
    infer_instance
  · have h := (hT.map hv).comp_right (E.givenV (Fin.last s.J))
    rwa [← hP] at h
  · rw [h0]
    conv_lhs => arg 2; rw [hP]
    exact (klDiv_comp_right_le _ _ _).trans (klDiv_map_le _ _ hv)
  · exact hT.map hv (hE.2.2.2.2.2.2.2.2.1 (Fin.last s.J))

/-- The completion of the law of the appended output of `T` by the reference draws. -/
theorem exists_completion (hE : E.Valid r) (i : Fin (s.J+1)) (T : Measure (Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P) :
    ∃ S : Measure (Run s true), IsProbabilityMeasure S ∧ S ≪ E.P ∧
      klDiv S E.P ≤ klDiv T E.P ∧
      S.map (Run.M E.samplers i) = T.map (Run.M E.samplers i) ∧
      S.map (fun z => (z.M E.samplers i, z.v i)) =
        (T.map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i := by
  have hMk : E.Markov := hE.2.2.2.1
  have := hMk.1
  have := hMk.2.2.2.2.1 i
  have hM := measurable_appendedOutput hE i
  have hv := measurable_level (s := s) i
  have : IsProbabilityMeasure (T.map (Run.M E.samplers i)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (E.P.map (Run.M E.samplers i)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  set g : Level s true i → ℝ≥0∞ :=
    (T.map (Run.M E.samplers i)).rnDeriv (E.P.map (Run.M E.samplers i)) with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  have hdens : (E.P.map (Run.M E.samplers i)).withDensity g = T.map (Run.M E.samplers i) :=
    Measure.withDensity_rnDeriv_eq _ _ (hT.map hM)
  set S : Measure (Run s true) := E.P.withDensity (fun z => g (z.M E.samplers i)) with hS
  have hgM : Measurable fun z : Run s true => g (z.M E.samplers i) := hgm.comp hM
  have hlint : ∀ f : Level s true i → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (z.M E.samplers i) ∂S = ∫⁻ q, f q ∂T.map (Run.M E.samplers i) := by
    intro f hf
    rw [hS, lintegral_withDensity_eq_lintegral_mul E.P hgM
      (show Measurable fun z => f (z.M E.samplers i) from hf.comp hM), ← hdens,
      lintegral_withDensity_eq_lintegral_mul _ hgm hf,
      lintegral_map (hgm.mul hf) hM]
    rfl
  have hmap : S.map (Run.M E.samplers i) = T.map (Run.M E.samplers i) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hM, hlint f hf]
  have hac : S ≪ E.P := withDensity_absolutelyContinuous _ _
  have hprob : IsProbabilityMeasure S := by
    refine ⟨?_⟩
    have h := hlint (fun _ => 1) measurable_const
    simpa using h
  refine ⟨S, hprob, hac, ?_, hmap, ?_⟩
  · have hrn : S.rnDeriv E.P =ᵐ[E.P] fun z => g (z.M E.samplers i) :=
      Measure.rnDeriv_withDensity E.P (hgm.comp hM)
    have h1 : klDiv S E.P = klDiv (T.map (Run.M E.samplers i))
        (E.P.map (Run.M E.samplers i)) := by
      rw [klDiv_eq_lintegral_klFun_of_ac hac, klDiv_eq_lintegral_klFun_of_ac (hT.map hM),
        ← hg]
      have hm : Measurable fun q => ENNReal.ofReal (klFun (g q).toReal) :=
        (measurable_klFun.comp hgm.ennreal_toReal).ennreal_ofReal
      rw [lintegral_map hm hM]
      refine lintegral_congr_ae (hrn.mono fun z hz => ?_)
      simp only [hz]
    rw [h1]
    exact klDiv_map_le _ _ hM
  · have hlaw := CalTestsPosteriorIdentity.law_output_level hE i (measurable_output_draws hE i)
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hpair : Measurable fun z : Run s true => (z.M E.samplers i, z.v i) := hM.prodMk hv
    have hinner : Measurable fun q => ∫⁻ V, f (q, V) ∂E.appendReverse i q :=
      hf.lintegral_kernel_prod_right'
    rw [lintegral_map hf hpair, Measure.lintegral_compProd hf, ← hdens,
      lintegral_withDensity_eq_lintegral_mul _ hgm hinner, hS,
      lintegral_withDensity_eq_lintegral_mul E.P hgM
        (show Measurable fun z => f (z.M E.samplers i, z.v i) from hf.comp hpair)]
    have h2 : ∫⁻ z, g (z.M E.samplers i) * f (z.M E.samplers i, z.v i) ∂E.P =
        ∫⁻ p, g p.1 * f p ∂(E.P.map (fun z => (z.M E.samplers i, z.v i))) := by
      rw [lintegral_map (show Measurable fun p : Level s true i × Level s true i =>
        g p.1 * f p from (hgm.comp measurable_fst).mul hf) hpair]
    refine h2.trans ?_
    rw [hlaw, Measure.lintegral_compProd (show Measurable fun p : Level s true i ×
      Level s true i => g p.1 * f p from (hgm.comp measurable_fst).mul hf)]
    refine lintegral_congr fun q => ?_
    change ∫⁻ V, g q * f (q, V) ∂E.appendReverse i q = g q * ∫⁻ V, f (q, V) ∂E.appendReverse i q
    exact lintegral_const_mul (g q)
      (show Measurable fun V => f (q, V) from hf.comp measurable_prodMk_left)

end SigmaModel.CalTestsLimit
