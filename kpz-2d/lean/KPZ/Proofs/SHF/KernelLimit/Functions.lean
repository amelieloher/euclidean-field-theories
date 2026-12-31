module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.KernelLimit.Tests
import KPZ.Proofs.SHF.KernelLimit.TestsMean
import KPZ.Proofs.SHF.KernelLimit.MomentsBound
import KPZ.Proofs.SHF.KernelLimit.FunctionsConvex
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.SHF.KernelLimit.FunctionsTight
import KPZ.Proofs.SHF.KernelLimit.FunctionsIdent
import KPZ.Proofs.SHF.KernelLimit.FunctionsFdd
import KPZ.Statements.Sec11.LimitInstances

/-!
# Lemma 2.3(c) of the SHF paper

Source: `paper-shf/sections/02-setting.tex:153-154` (statement) and `:164-168` (proof).

The first part is `kernelLimit_partFunctions_pathwise` (`FunctionsConvex.lean`). For the second,
the gains are replaced by their measurable versions `gainSlice` (equal to `sliceOf G` almost
surely, `FunctionsSlice.lean`); the laws of the vectors of slices and tests are tight (the slices
by `isTightMeasureSet_gainSlice`, the tests since they converge by (b)); every subsequential limit
has the finite-dimensional laws of the limit (`fddTendsto_gainOrTest`), hence is the law of the
limit (`ext_of_map_sliceCoords`); so the laws converge (`tendsto_of_isTight_of_subseq`).

The statement is proved given `LimitMean.Stmt`: `kernelLimit_partFunctions_of`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF

/-- The measurable version of the vector of slices and tests. -/
private noncomputable def sliceVec {n m : ℕ} (g : Fin n → SmoothingTriple)
    (j : Fin m → IntegrableTest) {Ω' : Type*} (Z' : Flow Ω') (ω : Ω') :
    (Fin n → KernelSlice) × (Fin m → ℝ) :=
  (fun i => gainSlice Z' (g i) ω, fun l => integrableTestValue Z' (j l) ω)

/-- The index of `gainOrTest` behind a scalar coordinate. -/
private def coordIndex {n m : ℕ} (g : Fin n → SmoothingTriple) (j : Fin m → IntegrableTest) :
    (Fin n × (Plane × Plane)) ⊕ Fin m → (SmoothingTriple × Plane × Plane) ⊕ IntegrableTest :=
  Sum.elim (fun p => Sum.inl (g p.1, p.2.1, p.2.2)) fun l => Sum.inr (j l)

private theorem sliceCoords_sliceVec {n m : ℕ} {g : Fin n → SmoothingTriple}
    {j : Fin m → IntegrableTest} {Ω' : Type*} {Z' : Flow Ω'} {ω : Ω'}
    (hω : ∀ i, ω ∈ goodSet Z' (g i)) (a : (Fin n × (Plane × Plane)) ⊕ Fin m) :
    sliceCoords (sliceVec g j Z' ω) a = gainOrTest Z' (coordIndex g j a) ω := by
  rcases a with p | l
  · simp only [sliceCoords, sliceVec, coordIndex, Sum.elim_inl, gainOrTest, gainSlice_apply,
      ite_eq_left (hω p.1)]
  · rfl

private theorem measurable_integrableTestValue_of {Ω' : Type*} [MeasurableSpace Ω']
    {Z' : Flow Ω'} (hZ : IsRandomFlow Z') (q : IntegrableTest) :
    Measurable (integrableTestValue Z' q) :=
  ((Measure.measurable_lintegral q.2.2.1).comp (hZ.measurable _ _)).ennreal_toReal

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} {n m : ℕ}

private theorem measurable_sliceVec_seq (hv : ∀ k, 0 < v k) (g : Fin n → SmoothingTriple)
    (j : Fin m → IntegrableTest) (k : ℕ) : Measurable (sliceVec g j (seqFlow η v N k)) :=
  (measurable_pi_iff.2 fun i => measurable_gainSlice fun x y =>
      measurable_flowKernel_seqFlow η v hv N k (g i) x y).prodMk
    (measurable_pi_iff.2 fun l => (measurable_lintegral_kernelFlow η (N.white k).toIsWhiteNoise
      (Real.exp_pos _) (hv k).le (j l).2.1 (j l).2.2.1).ennreal_toReal)

omit [IsProbabilityMeasure P] in
private theorem measurable_sliceVec_lim (hZ : IsRandomFlow Z) (g : Fin n → SmoothingTriple)
    (j : Fin m → IntegrableTest) : Measurable (sliceVec g j Z) :=
  (measurable_pi_iff.2 fun i => measurable_gainSlice fun x y =>
      measurable_flowKernel_of_isRandomFlow hZ (g i) x y).prodMk
    (measurable_pi_iff.2 fun l => measurable_integrableTestValue_of hZ (j l))

/-- **Convergence of the laws of the measurable versions.** -/
private theorem tendsto_law_sliceVec (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (g : Fin n → SmoothingTriple)
    (j : Fin m → IntegrableTest) :
    Tendsto (β := ProbabilityMeasure ((Fin n → KernelSlice) × (Fin m → ℝ)))
      (fun k => ⟨(N.P k).map (sliceVec g j (seqFlow η v N k)), inferInstance⟩) atTop
      (𝓝 ⟨P.map (sliceVec g j Z), inferInstance⟩) := by
  have hXm := measurable_sliceVec_seq (η := η) (N := N) hv g j
  have hYm := measurable_sliceVec_lim hZ g j
  have hgoodX : ∀ k, ∀ᵐ ω ∂N.P k, ∀ i, ω ∈ goodSet (seqFlow η v N k) (g i) := fun k =>
    ae_all_iff.2 fun i => ae_mem_goodSet_seqFlow η v hv N k (g i)
  have hgoodY : ∀ᵐ ω ∂P, ∀ i, ω ∈ goodSet Z (g i) :=
    ae_all_iff.2 fun i => ae_mem_goodSet_of_mean hM hv hv0 hZ hconv (g i)
  have hfdd := fddTendsto_gainOrTest hM hv hv0 hZ hconv
  refine tendsto_of_isTight_of_subseq ?_ ?_
  · -- tightness
    simp only [ProbabilityMeasure.coe_mk]
    refine IsTightMeasureSet.prodMk ?_ ?_
    · rw [← Set.range_comp]
      have he : (Measure.fst ∘ fun k => (N.P k).map (sliceVec g j (seqFlow η v N k))) =
          fun k => (N.P k).map (fun ω i => gainSlice (seqFlow η v N k) (g i) ω) := funext fun k =>
        Measure.fst_map_prodMk (hXm k).fst (hXm k).snd
      rw [he]
      refine isTightMeasureSet_pi (fun μ hμ i => (measurable_pi_apply i).aemeasurable) fun i => ?_
      rw [← Set.range_comp]
      have he' : ((fun μ : Measure (Fin n → KernelSlice) => μ.map fun x => x i) ∘
          fun k => (N.P k).map (fun ω i => gainSlice (seqFlow η v N k) (g i) ω)) =
          fun k => (N.P k).map (gainSlice (seqFlow η v N k) (g i)) := funext fun k => by
        have hgm : Measurable fun ω (i : Fin n) => gainSlice (seqFlow η v N k) (g i) ω :=
          (hXm k).fst
        simp only [Function.comp_apply]
        rw [Measure.map_map (measurable_pi_apply i) hgm]
        rfl
      rw [he']
      exact isTightMeasureSet_gainSlice hv hv0 (g i)
    · rw [← Set.range_comp]
      have he : (Measure.snd ∘ fun k => (N.P k).map (sliceVec g j (seqFlow η v N k))) =
          fun k => (N.P k).map (fun ω l => integrableTestValue (seqFlow η v N k) (j l) ω) :=
        funext fun k => Measure.snd_map_prodMk (hXm k).fst (hXm k).snd
      rw [he]
      have hb := kernelLimit_partTests_of hM η v hv hv0 N Ω P Z hZ hconv m j
      have hT := isTightMeasureSet_of_tendsto hb.tendsto
      exact hT
  · -- identification of the subsequential limits
    intro ψ ν' hψ hlim
    refine ProbabilityMeasure.toMeasure_injective ?_
    change (ν' : Measure ((Fin n → KernelSlice) × (Fin m → ℝ))) = P.map (sliceVec g j Z)
    refine ext_of_map_sliceCoords fun r a => ?_
    set F := fun (w : (Fin n → KernelSlice) × (Fin m → ℝ)) (i : Fin r) => sliceCoords w (a i)
    have hF : Continuous F := continuous_pi fun i => continuous_sliceCoords_apply (a i)
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hF
    have h2 := ((hfdd r (coordIndex g j ∘ a)).tendsto).comp hψ
    have hX : ∀ k, (N.P k).map (F ∘ sliceVec g j (seqFlow η v N k)) =
        (N.P k).map (fun ω i => gainOrTest (seqFlow η v N k) ((coordIndex g j ∘ a) i) ω) :=
      fun k => Measure.map_congr ((hgoodX k).mono fun ω hω => funext fun i =>
        sliceCoords_sliceVec hω (a i))
    have hY : P.map (F ∘ sliceVec g j Z) =
        P.map (fun ω i => gainOrTest Z ((coordIndex g j ∘ a) i) ω) :=
      Measure.map_congr (hgoodY.mono fun ω hω => funext fun i => sliceCoords_sliceVec hω (a i))
    have h1' : Tendsto (β := ProbabilityMeasure (Fin r → ℝ))
        (fun k => ⟨(N.P (ψ k)).map (F ∘ sliceVec g j (seqFlow η v N (ψ k))), inferInstance⟩)
        atTop (𝓝 (ν'.map F)) := by
      refine h1.congr fun k => ProbabilityMeasure.toMeasure_injective ?_
      change Measure.map F ((N.P (ψ k)).map (sliceVec g j (seqFlow η v N (ψ k)))) =
        (N.P (ψ k)).map (F ∘ sliceVec g j (seqFlow η v N (ψ k)))
      exact Measure.map_map hF.measurable (hXm _)
    have h2' : Tendsto (β := ProbabilityMeasure (Fin r → ℝ))
        (fun k => ⟨(N.P (ψ k)).map (F ∘ sliceVec g j (seqFlow η v N (ψ k))), inferInstance⟩)
        atTop (𝓝 ⟨P.map (F ∘ sliceVec g j Z), inferInstance⟩) := by
      have eX2 : (fun k => (⟨(N.P (ψ k)).map (F ∘ sliceVec g j (seqFlow η v N (ψ k))),
          inferInstance⟩ : ProbabilityMeasure (Fin r → ℝ))) =
          (fun k => (⟨(N.P k).map (fun ω i => gainOrTest (seqFlow η v N k)
            ((coordIndex g j ∘ a) i) ω), inferInstance⟩ : ProbabilityMeasure (Fin r → ℝ))) ∘ ψ :=
        funext fun k => Subtype.ext (hX (ψ k))
      have eY2 : (⟨P.map (F ∘ sliceVec g j Z), inferInstance⟩ : ProbabilityMeasure (Fin r → ℝ)) =
          ⟨P.map (fun ω i => gainOrTest Z ((coordIndex g j ∘ a) i) ω), inferInstance⟩ :=
        Subtype.ext hY
      rw [eX2, eY2]
      exact h2
    have huniq := congrArg (fun μ : ProbabilityMeasure (Fin r → ℝ) => (μ : Measure (Fin r → ℝ)))
      (tendsto_nhds_unique h1' h2')
    simp only [ProbabilityMeasure.toMeasure_map] at huniq
    rw [huniq, Measure.map_map hF.measurable hYm]
    rfl

/-- **Lemma 2.3(c)**, given the mean of limit points ((T4), `LimitMean.Stmt`). -/
public theorem kernelLimit_partFunctions_of (hM : LimitMean.Stmt) :
    KernelLimit.partFunctions.Stmt := by
  refine ⟨fun η Ω _ P _ Z hRef q => kernelLimit_partFunctions_pathwise hM η Ω P Z hRef q, ?_⟩
  intro η v hv hv0 N Ω _ P _ Z hZ hconv n m g j
  have hpt : ∀ k (q : SmoothingTriple) x y ω,
      smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 q.1.2.2 x y ω =
        flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω := fun k q x y ω =>
    congrFun (smoothedGain_seqFlow η v hv N k q x y) ω
  simp_rw [hpt]
  have hXm := measurable_sliceVec_seq (η := η) (N := N) hv g j
  have hYm := measurable_sliceVec_lim hZ g j
  have hae : ∀ k, (fun ω => ((fun i => sliceOf fun z : Plane × Plane =>
      flowGain (seqFlow η v N k) (g i).1.1 (g i).1.2.1 (g i).1.2.2 z.1 z.2 ω),
      fun i => integrableTestValue (seqFlow η v N k) (j i) ω)) =ᵐ[N.P k]
      sliceVec g j (seqFlow η v N k) := fun k => by
    filter_upwards [ae_all_iff.2 fun i => ae_mem_goodSet_seqFlow η v hv N k (g i)] with ω hω
    exact Prod.ext (funext fun i => (gainSlice_of_good (hω i)).symm) rfl
  have haeY : (fun ω => ((fun i => sliceOf fun z : Plane × Plane =>
      flowGain Z (g i).1.1 (g i).1.2.1 (g i).1.2.2 z.1 z.2 ω),
      fun i => integrableTestValue Z (j i) ω)) =ᵐ[P] sliceVec g j Z := by
    filter_upwards [ae_all_iff.2 fun i => ae_mem_goodSet_of_mean hM hv hv0 hZ hconv (g i)]
      with ω hω
    exact Prod.ext (funext fun i => (gainSlice_of_good (hω i)).symm) rfl
  refine ⟨fun k => (hXm k).aemeasurable.congr (hae k).symm, hYm.aemeasurable.congr haeY.symm, ?_⟩
  have key := tendsto_law_sliceVec hM hv hv0 hZ hconv g j
  have eX : (fun k => (⟨(N.P k).map _, inferInstance⟩ :
      ProbabilityMeasure ((Fin n → KernelSlice) × (Fin m → ℝ)))) =
      fun k => ⟨(N.P k).map (sliceVec g j (seqFlow η v N k)), inferInstance⟩ :=
    funext fun k => Subtype.ext (Measure.map_congr (hae k))
  have eY : (⟨P.map _, inferInstance⟩ :
      ProbabilityMeasure ((Fin n → KernelSlice) × (Fin m → ℝ))) =
      ⟨P.map (sliceVec g j Z), inferInstance⟩ := Subtype.ext (Measure.map_congr haeY)
  rw [eX, eY]
  exact key

end KPZ.SHF
