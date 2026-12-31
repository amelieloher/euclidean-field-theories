module

public import SigmaModel.Defs.Cal.Setup
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Joint marginals of the reference run, P2:L4633–4646
Read the joint marginals through the reverse prefix equations, or through the terminal draw.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

namespace SigmaModel.CalForwardStage

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
  {E : Reference D ref} {r : Rules}

theorem measurable_q : Measurable (Run.q : Run s ref → _) := measurable_fst.fst

theorem measurable_v (i : Fin (s.J+1)) : Measurable (Run.v i : Run s ref → _) :=
  (measurable_pi_apply i).comp measurable_fst.snd

theorem measurable_ω : Measurable (Run.ω : Run s ref → _) := measurable_snd.fst

theorem ae_levelSupport (hE : E.Valid r) (i : Fin (s.J+1)) :
    ∀ᵐ q ∂E.P.map (Run.v i), q ∈ levelSupport D r.t ref i :=
  ae_iff.mpr (hE.2.2.2.2.2.2.2.2.1 i)

private theorem project_given {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} [SFinite μ] {f : α → β} {g : α → γ}
    (hf : Measurable f) (hg : Measurable g) (K : Kernel β α) (H : Kernel β γ)
    [IsMarkovKernel K] [IsMarkovKernel H]
    (h : μ.map (fun z => (f z,z)) = (μ.map f) ⊗ₘ K)
    (hk : ∀ᵐ z ∂μ.map f, (K z).map g = H z) :
    μ.map (fun z => (f z,g z)) = (μ.map f) ⊗ₘ H := by
  have hm : Measurable (Prod.map (id : β → β) g) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  have hmap : (μ.map (fun z => (f z,z))).map (Prod.map id g) = μ.map (fun z => (f z,g z)) :=
    Measure.map_map hm (hf.prodMk measurable_id)
  rw [← hmap, h, ← Measure.compProd_map hg]
  exact Measure.compProd_congr (hk.mono fun z hz => (Kernel.map_apply K hg z).trans hz)

theorem reference_initial_reverse (hE : E.Valid r) :
    E.P.map (fun z => (z.v 0,z.q)) = (E.P.map (Run.v 0)) ⊗ₘ E.reverse.initial := by
  have he := hE
  obtain ⟨_, _, _, hM, _, hL, _, _, _, _⟩ := he
  have := hM.1
  have := hM.2.1
  have := hM.2.2.2.2.2.2.1 0
  apply project_given (measurable_v 0) measurable_q (E.givenV 0) E.reverse.initial (hL.2.2.1 0)
  filter_upwards [ae_levelSupport hE 0] with q hq using hL.2.2.2.2.1 q hq

private theorem kernel_map_eq_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (f : α → β)
    (μ : Measure α) [IsProbabilityMeasure μ] (x : β) (h : ∀ᵐ z ∂μ, f z = x) :
    μ.map f = Measure.dirac x := by
  rw [Measure.map_congr h]
  simp

theorem reference_step_reverse (hE : E.Valid r) (i : Fin s.J)
    (hmarg : E.reverse.steps i ∘ₘ (E.P.map (Run.v i.succ)) = E.P.map (Run.v i.castSucc)) :
    E.P.map (fun z => (z.v i.succ,z.v i.castSucc)) =
      (E.P.map (Run.v i.succ)) ⊗ₘ E.reverse.steps i := by
  have he := hE
  obtain ⟨_, _, _, hM, _, hL, _, _, _, _⟩ := he
  obtain ⟨_, _, hdis, hfixed, _, hrec, _, _⟩ := hL
  have := hM.1
  let K : Kernel (Level s ref i.succ) (Level s ref i.castSucc) := E.reverse.steps i
  have : IsMarkovKernel K := hM.2.2.2.1 i
  change E.P.map (fun z => (z.v i.succ,z.v i.castSucc)) =
    (E.P.map (Run.v i.succ)) ⊗ₘ K
  change K ∘ₘ (E.P.map (Run.v i.succ)) = E.P.map (Run.v i.castSucc) at hmarg
  have : IsMarkovKernel (E.givenV i.succ) := hM.2.2.2.2.2.2.1 i.succ
  have (k : Fin (s.J+1)) : IsMarkovKernel (E.givenV k) := hM.2.2.2.2.2.2.1 k
  let Q := E.P.map (Run.v i.succ)
  let V := (E.P.map (Run.v i.castSucc))
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_v i.succ).aemeasurable).2 inferInstance
  let pull : Prefix s ref i.castSucc → Level s ref i.castSucc :=
    fun z => z.2 ⟨i.castSucc, le_rfl⟩
  have hpull : Measurable pull := (measurable_pi_apply _).comp measurable_snd
  have hpre : Measurable (Run.prefix (ref := ref) i.castSucc) :=
    measurable_q.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply k.val).comp measurable_fst.snd)
  have hae : ∀ᵐ q ∂Q, ∀ᵐ x ∂K q, x ∈ levelSupport D r.t ref i.castSucc := by
    apply Measure.ae_ae_of_ae_compProd
      (μ := Q) (κ := K) (p := fun z => z.2 ∈ levelSupport D r.t ref i.castSucc)
    have ha := ae_levelSupport hE i.castSucc
    rw [← hmarg, ← Measure.snd_compProd] at ha
    exact (ae_map_iff measurable_snd.aemeasurable isClosed_closure.measurableSet).mp ha
  apply project_given (measurable_v i.succ) (measurable_v i.castSucc) (E.givenV i.succ)
    (K) (hdis i.succ)
  filter_upwards [ae_levelSupport hE i.succ, hae] with q hq hqe
  rw [show (E.givenV i.succ q).map (Run.v i.castSucc) =
      ((E.givenV i.succ q).map (Run.prefix i.castSucc)).map pull from
    (Measure.map_map hpull hpre).symm, hrec i q hq]
  change (((E.givenV i.castSucc).map (Run.prefix i.castSucc) : Kernel _ _) ∘ₘ K q).map pull = K q
  rw [Measure.map_comp _ _ hpull]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  conv_rhs => rw [← lintegral_indicator_one hB]
  apply lintegral_congr_ae
  filter_upwards [hqe] with x hx
  rw [Kernel.map_apply _ hpull, Kernel.map_apply _ hpre, Measure.map_map hpull hpre]
  have he := kernel_map_eq_dirac (Run.v i.castSucc)
    (E.givenV i.castSucc x) x ((hfixed _ _ hx).mono fun z hz => hz.1)
  change ((E.givenV i.castSucc x).map (Run.v i.castSucc)) B = _
  rw [he, Measure.dirac_apply' _ hB]

theorem reference_terminal_forward (hE : E.Valid r) :
    E.P.map (fun z => (z.v (Fin.last s.J),z.ω)) =
      (E.P.map (Run.v (Fin.last s.J))) ⊗ₘ E.observe (Fin.last s.J) := by
  have he := hE
  obtain ⟨_, _, _, hM, _, hL, _, _, _, _⟩ := he
  have := hM.1
  have hJ := hM.2.2.2.2.2.2.2.2.2
  have hO := hM.2.2.2.2.2.1
  let ν := E.P.map (Prod.fst : Run s ref → Core s ref)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let v : Core s ref → Level s ref (Fin.last s.J) := fun z => z.2 (Fin.last s.J)
  have hv : Measurable v := (measurable_pi_apply _).comp measurable_snd
  have hproj : E.P.map (Run.v (Fin.last s.J)) = ν.map v :=
    (Measure.map_map hv measurable_fst).symm
  ext B hB
  rw [Measure.map_apply ((measurable_v _).prodMk measurable_ω) hB, hproj,
    Measure.compProd_apply hB, lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hv]
  conv_lhs =>
    rw [hL.2.2.2.2.2.2.2, Measure.compProd_apply (((measurable_v _).prodMk measurable_ω) hB)]
  apply lintegral_congr
  intro q
  rw [hL.2.2.2.2.2.2.1]
  change (((E.observe _) (v q)).prod (Measure.pi fun i => E.observe i (q.2 i)))
    (Prod.fst ⁻¹' (Prod.mk (v q) ⁻¹' B)) = _
  rw [← Measure.map_apply measurable_fst (measurable_prodMk_left hB), Measure.map_fst_prod,
    measure_univ, one_smul]

end SigmaModel.CalForwardStage




