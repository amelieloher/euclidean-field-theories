module

public import SigmaModel.Proofs.Cal.ReferenceSpine.Chain

/-!
# The joint law of a reverse run and its conditional laws, for `CalReferenceSpine`
(P2:L4546–4552, L4654)

The run is the chain from the top level followed by further draws. The conditional law given
level `i` is the chain below `i` from the given value, followed by the conditional law of the run
given its prefix, with the prefix put back pointwise.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReferenceSpine

variable {J : ℕ} {β Ω : Type*} {α : Fin (J+1) → Type*} [MeasurableSpace β] [MeasurableSpace Ω]
  [∀ i, MeasurableSpace (α i)] [∀ i, Nonempty (α i)] [∀ i, StandardBorelSpace (α i)]
  [StandardBorelSpace β] [StandardBorelSpace Ω] [Nonempty β] [Nonempty Ω]

/-- A run: the levels and the further draws. -/
abbrev Joint (β Ω : Type*) (α : Fin (J+1) → Type*) := (β × ((k : Fin (J+1)) → α k)) × Ω

variable (K₀ : Kernel (α 0) β) (K : ∀ i : Fin J, Kernel (α i.succ) (α i.castSucc))
  (μ : ∀ i, Measure (α i)) (jd : Kernel (β × ((k : Fin (J+1)) → α k)) Ω)

/-- The law of the run. -/
@[expose] noncomputable def runLaw : Measure (Joint β Ω α) :=
  (chain K₀ K (Fin.last J) ∘ₘ μ (Fin.last J)) ⊗ₘ jd

/-- The prefix of a run. -/
@[expose] def runPre (i : Fin (J+1)) (r : Joint β Ω α) : Pre β α i := pre i r.1

omit [∀ i, Nonempty (α i)] [∀ i, StandardBorelSpace (α i)] [StandardBorelSpace β]
  [StandardBorelSpace Ω] [Nonempty β] [Nonempty Ω] in
theorem measurable_runPre (i : Fin (J+1)) :
    Measurable (runPre (β := β) (Ω := Ω) (α := α) i) :=
  (measurable_pre i).comp measurable_fst

/-- Replace the prefix of a run. -/
private def glue (i : Fin (J+1)) (x : Pre β α i × Joint β Ω α) : Joint β Ω α :=
  ((x.1.1, fun k => if h : k ≤ i then x.1.2 ⟨k, h⟩ else x.2.1.2 k), x.2.2)

omit [∀ i, Nonempty (α i)] [∀ i, StandardBorelSpace (α i)] [StandardBorelSpace β]
  [StandardBorelSpace Ω] [Nonempty β] [Nonempty Ω] in
private theorem measurable_glue (i : Fin (J+1)) :
    Measurable (glue (β := β) (Ω := Ω) (α := α) i) := by
  refine (measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun k => ?_)).prodMk
    measurable_snd.snd
  by_cases h : k ≤ i
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply (X := fun j : {j : Fin (J+1) // j ≤ i} => α j.val)
      ⟨k, h⟩).comp measurable_fst.snd
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply k).comp measurable_snd.fst.snd

omit [∀ i, Nonempty (α i)] [∀ i, StandardBorelSpace (α i)] [StandardBorelSpace β]
  [StandardBorelSpace Ω] [Nonempty β] [Nonempty Ω] [MeasurableSpace β] [MeasurableSpace Ω]
  [∀ i, MeasurableSpace (α i)] in
private theorem runPre_glue (i : Fin (J+1)) (p : Pre β α i) (r : Joint β Ω α) :
    runPre i (glue i (p, r)) = p := by
  refine Prod.ext rfl (funext fun k => ?_)
  exact dite_eq_left k.2

omit [∀ i, Nonempty (α i)] [∀ i, StandardBorelSpace (α i)] [StandardBorelSpace β]
  [StandardBorelSpace Ω] [Nonempty β] [Nonempty Ω] [MeasurableSpace β] [MeasurableSpace Ω]
  [∀ i, MeasurableSpace (α i)] in
private theorem glue_runPre (i : Fin (J+1)) (r : Joint β Ω α) : glue i (runPre i r, r) = r := by
  refine Prod.ext (Prod.ext rfl (funext fun k => ?_)) rfl
  change (if _ : k ≤ i then r.1.2 k else r.1.2 k) = r.1.2 k
  split <;> rfl

variable [∀ i, IsProbabilityMeasure (μ i)] [IsMarkovKernel K₀] [∀ i, IsMarkovKernel (K i)]
  [IsMarkovKernel jd]

instance runLaw_prob : IsProbabilityMeasure (runLaw K₀ K μ jd) := by
  unfold runLaw
  infer_instance

/-- The conditional law of the run given its prefix, with the prefix put back pointwise. -/
private noncomputable def rest (i : Fin (J+1)) : Kernel (Pre β α i) (Joint β Ω α) :=
  (Kernel.id ×ₖ
    ((runLaw K₀ K μ jd).map (fun r => (runPre i r, r))).condKernel).map (glue i)

private instance rest_markov (i : Fin (J+1)) : IsMarkovKernel (rest K₀ K μ jd i) := by
  have : IsProbabilityMeasure ((runLaw K₀ K μ jd).map (fun r => (runPre i r, r))) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_runPre i).prodMk measurable_id).aemeasurable).2 inferInstance
  exact Kernel.IsMarkovKernel.map _ (measurable_glue i)

private theorem rest_apply (i : Fin (J+1)) (p : Pre β α i) :
    rest K₀ K μ jd i p =
      (((runLaw K₀ K μ jd).map (fun r => (runPre i r, r))).condKernel p).map
        (fun r => glue i (p, r)) := by
  have : IsProbabilityMeasure ((runLaw K₀ K μ jd).map (fun r => (runPre i r, r))) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_runPre i).prodMk measurable_id).aemeasurable).2 inferInstance
  rw [rest, Kernel.map_apply _ (measurable_glue i), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (measurable_glue i) measurable_prodMk_left]
  rfl

private theorem rest_prefix (i : Fin (J+1)) (p : Pre β α i) :
    (rest K₀ K μ jd i p).map (runPre i) = Measure.dirac p := by
  have : IsProbabilityMeasure ((runLaw K₀ K μ jd).map (fun r => (runPre i r, r))) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_runPre i).prodMk measurable_id).aemeasurable).2 inferInstance
  have hg : Measurable (fun r : Joint β Ω α => glue i (p, r)) :=
    (measurable_glue i).comp measurable_prodMk_left
  rw [rest_apply, Measure.map_map (measurable_runPre i) hg,
    show runPre i ∘ (fun r => glue i (p, r)) = fun _ => p from
      funext fun r => runPre_glue i p r,
    Measure.map_const, measure_univ, one_smul]

private theorem rest_disintegrates (i : Fin (J+1)) :
    (runLaw K₀ K μ jd).map (fun r => (runPre i r, r)) =
      ((runLaw K₀ K μ jd).map (runPre i)) ⊗ₘ rest K₀ K μ jd i := by
  let ρ := (runLaw K₀ K μ jd).map (fun r => (runPre i r, r))
  have hpair : Measurable (fun r : Joint β Ω α => (runPre i r, r)) :=
    (measurable_runPre i).prodMk measurable_id
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
  have hfst : ρ.fst = (runLaw K₀ K μ jd).map (runPre i) :=
    Measure.map_map measurable_fst hpair
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have hset : MeasurableSet {x : Pre β α i × Joint β Ω α | runPre i x.2 = x.1} :=
    measurableSet_eq_fun ((measurable_runPre i).comp measurable_snd) measurable_fst
  have hae : ∀ᵐ x ∂ρ.fst ⊗ₘ ρ.condKernel, runPre i x.2 = x.1 := by
    rw [hdis]
    exact (ae_map_iff hpair.aemeasurable hset).mpr (Filter.Eventually.of_forall fun _ => rfl)
  change ρ = _
  rw [← hfst]
  conv_lhs => rw [← hdis]
  refine Measure.compProd_congr ((Measure.ae_ae_of_ae_compProd hae).mono fun p hp => ?_)
  rw [rest_apply]
  change ρ.condKernel p = (ρ.condKernel p).map (fun r => glue i (p, r))
  conv_lhs => rw [← Measure.map_id (μ := ρ.condKernel p)]
  refine Measure.map_congr (hp.mono fun r hr => ?_)
  have h : runPre i r = p := hr
  change r = glue i (p, r)
  rw [← h, glue_runPre]

/-- The conditional law of the run given the value at level `i`. -/
noncomputable def given (i : Fin (J+1)) : Kernel (α i) (Joint β Ω α) :=
  rest K₀ K μ jd i ∘ₖ (chain K₀ K i).map (pre i)

instance given_markov (i : Fin (J+1)) : IsMarkovKernel (given K₀ K μ jd i) := by
  have : IsMarkovKernel ((chain K₀ K i).map (pre (β := β) (α := α) i)) :=
    Kernel.IsMarkovKernel.map _ (measurable_pre i)
  unfold given
  infer_instance

/-- The prefix of the conditional run is the chain below the given level. -/
theorem given_prefix (i : Fin (J+1)) (V : α i) :
    (given K₀ K μ jd i V).map (runPre i) = (chain K₀ K i V).map (pre i) := by
  rw [given, Kernel.comp_apply, Measure.map_comp _ _ (measurable_runPre i),
    Kernel.map_apply _ (measurable_pre i)]
  have h : (rest K₀ K μ jd i).map (runPre i) = Kernel.id := by
    ext1 p
    rw [Kernel.map_apply _ (measurable_runPre i), rest_prefix, Kernel.id_apply]
  rw [h, Measure.id_comp]

/-- At every value in the sets kept by the reverse kernels, the conditional run has this value
and its lower levels lie in the sets. -/
theorem given_mem {S : ∀ i, Set (α i)} (hS : ∀ i, MeasurableSet (S i))
    (hK : ∀ i : Fin J, ∀ V ∈ S i.succ, ∀ᵐ x ∂K i V, x ∈ S i.castSucc)
    (i : Fin (J+1)) (V : α i) (hV : V ∈ S i) :
    ∀ᵐ r ∂given K₀ K μ jd i V, r.1.2 i = V ∧ ∀ k ≤ i, r.1.2 k ∈ S k := by
  let T : Set (Pre β α i) := {p | p.2 ⟨i, le_rfl⟩ = V ∧ ∀ k, p.2 k ∈ S k.val}
  have he (k : {k : Fin (J+1) // k ≤ i}) : Measurable (fun p : Pre β α i => p.2 k) :=
    (measurable_pi_apply (X := fun j : {j : Fin (J+1) // j ≤ i} => α j.val) k).comp
      measurable_snd
  have hT : MeasurableSet T := by
    have h : T = (fun p => p.2 ⟨i, le_rfl⟩) ⁻¹' {V} ∩
        ⋂ k, (fun p : Pre β α i => p.2 k) ⁻¹' S k.val := by
      ext p
      simp [T]
    rw [h]
    exact (he ⟨i, le_rfl⟩ (measurableSet_singleton V)).inter
      (MeasurableSet.iInter fun k => he k (hS k.val))
  have h : ∀ᵐ p ∂(chain K₀ K i V).map (pre i), p ∈ T := by
    refine (ae_map_iff (measurable_pre i).aemeasurable hT).mpr ?_
    filter_upwards [chain_top i V, chain_mem hS hK i V hV] with c h1 h2
    exact ⟨h1, fun k => h2 k.val k.2⟩
  rw [← given_prefix K₀ K μ jd] at h
  have h' := (ae_map_iff (measurable_runPre i).aemeasurable hT).mp h
  exact h'.mono fun r hr => ⟨hr.1, fun k hk => hr.2 ⟨k, hk⟩⟩

theorem given_succ (i : Fin J) (V : α i.succ) :
    (given K₀ K μ jd i.succ V).map (runPre i.castSucc) =
      (given K₀ K μ jd i.castSucc).map (runPre i.castSucc) ∘ₘ K i V := by
  let res : Pre β α i.succ → Pre β α i.castSucc :=
    fun p => (p.1, fun k => p.2 ⟨k.val, k.2.trans i.castSucc_lt_succ.le⟩)
  have hres : Measurable res :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (X := fun j : {j : Fin (J+1) // j ≤ i.succ} => α j.val)
        ⟨k.val, k.2.trans i.castSucc_lt_succ.le⟩).comp measurable_snd)
  have he : runPre (β := β) (Ω := Ω) (α := α) i.castSucc = res ∘ runPre i.succ := rfl
  have h : (given K₀ K μ jd i.castSucc).map (runPre i.castSucc) =
      (chain K₀ K i.castSucc).map (pre i.castSucc) := by
    ext1 x
    rw [Kernel.map_apply _ (measurable_runPre _), Kernel.map_apply _ (measurable_pre _),
      given_prefix]
  have h2 : (given K₀ K μ jd i.succ V).map (runPre i.castSucc) =
      (chain K₀ K i.succ V).map (pre i.castSucc) := by
    rw [he, ← Measure.map_map hres (measurable_runPre _), given_prefix,
      Measure.map_map hres (measurable_pre _)]
    rfl
  rw [h, h2, chain_pre_succ, Measure.map_comp _ _ (measurable_pre _)]

theorem given_zero (V : α 0) :
    (given K₀ K μ jd 0 V).map (fun r => r.1.1) = K₀ V := by
  have he : (fun r : Joint β Ω α => r.1.1) = Prod.fst ∘ runPre 0 := rfl
  have h : Measurable (fun b : β =>
      (b, Function.update (fun k => Classical.arbitrary (α k)) 0 V)) :=
    measurable_prodMk_right
  rw [he, ← Measure.map_map measurable_fst (measurable_runPre _), given_prefix,
    Measure.map_map measurable_fst (measurable_pre _), chain_zero,
    Measure.map_map (measurable_fst.comp (measurable_pre _)) h]
  exact Measure.map_id

variable (hμ : ∀ i : Fin J, K i ∘ₘ μ i.succ = μ i.castSucc)
include hμ

omit [∀ i, StandardBorelSpace (α i)] [StandardBorelSpace β] [StandardBorelSpace Ω] [Nonempty β]
  [Nonempty Ω] in
theorem runLaw_prefix (i : Fin (J+1)) :
    (runLaw K₀ K μ jd).map (runPre i) = (chain K₀ K i ∘ₘ μ i).map (pre i) := by
  have h : (runLaw K₀ K μ jd).map Prod.fst = chain K₀ K (Fin.last J) ∘ₘ μ (Fin.last J) :=
    Measure.fst_compProd _ _
  rw [← chain_prefix_law μ hμ i, ← h, Measure.map_map (measurable_pre i) measurable_fst]
  rfl

omit [StandardBorelSpace β] [StandardBorelSpace Ω] [Nonempty β] [Nonempty Ω] in
/-- The law of level `i` is `μ i`. -/
theorem runLaw_level (i : Fin (J+1)) : (runLaw K₀ K μ jd).map (fun r => r.1.2 i) = μ i := by
  have hev : Measurable (fun p : Pre β α i => p.2 ⟨i, le_rfl⟩) :=
    (measurable_pi_apply (X := fun j : {j : Fin (J+1) // j ≤ i} => α j.val)
      ⟨i, le_rfl⟩).comp measurable_snd
  have he : (fun r : Joint β Ω α => r.1.2 i) = (fun p => p.2 ⟨i, le_rfl⟩) ∘ runPre i := rfl
  have hc : Measurable (fun c : β × ((k : Fin (J+1)) → α k) => c.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  rw [he, ← Measure.map_map hev (measurable_runPre _), runLaw_prefix K₀ K μ jd hμ,
    Measure.map_map hev (measurable_pre _)]
  change (chain K₀ K i ∘ₘ μ i).map (fun c => c.2 i) = μ i
  rw [Measure.map_comp _ _ hc]
  conv_rhs => rw [← Measure.id_comp (μ := μ i)]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall fun V => ?_)
  rw [Kernel.map_apply _ hc, Kernel.id_apply, Measure.map_congr (chain_top i V),
    Measure.map_const, measure_univ, one_smul]

omit [∀ i, StandardBorelSpace (α i)] [StandardBorelSpace β] [StandardBorelSpace Ω] [Nonempty β]
  [Nonempty Ω] in
/-- The law of the further variable. -/
theorem runLaw_base : (runLaw K₀ K μ jd).map (fun r => r.1.1) = K₀ ∘ₘ μ 0 := by
  have he : (fun r : Joint β Ω α => r.1.1) = Prod.fst ∘ runPre 0 := rfl
  rw [he, ← Measure.map_map measurable_fst (measurable_runPre _), runLaw_prefix K₀ K μ jd hμ,
    Measure.map_map measurable_fst (measurable_pre _),
    Measure.map_comp _ _ (measurable_fst.comp (measurable_pre _))]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall fun V => ?_)
  have h : Measurable (fun b : β =>
      (b, Function.update (fun k => Classical.arbitrary (α k)) 0 V)) :=
    measurable_prodMk_right
  rw [Kernel.map_apply _ (measurable_fst.comp (measurable_pre _)), chain_zero,
    Measure.map_map (measurable_fst.comp (measurable_pre _)) h]
  exact Measure.map_id

/-- The conditional laws disintegrate the law of the run over each level. -/
theorem runLaw_disintegrates (i : Fin (J+1)) :
    (runLaw K₀ K μ jd).map (fun r => (r.1.2 i, r)) = μ i ⊗ₘ given K₀ K μ jd i := by
  have hev : Measurable (fun p : Pre β α i => p.2 ⟨i, le_rfl⟩) :=
    (measurable_pi_apply (X := fun j : {j : Fin (J+1) // j ≤ i} => α j.val)
      ⟨i, le_rfl⟩).comp measurable_snd
  have hF : Measurable (fun x : Pre β α i × Joint β Ω α => (x.1.2 ⟨i, le_rfl⟩, x.2)) :=
    (hev.comp measurable_fst).prodMk measurable_snd
  have he : (fun r : Joint β Ω α => (r.1.2 i, r)) =
      (fun x : Pre β α i × Joint β Ω α => (x.1.2 ⟨i, le_rfl⟩, x.2)) ∘
        (fun r => (runPre i r, r)) := rfl
  have hpair : Measurable (fun r : Joint β Ω α => (runPre i r, r)) :=
    (measurable_runPre i).prodMk measurable_id
  rw [he, ← Measure.map_map hF hpair, rest_disintegrates, runLaw_prefix K₀ K μ jd hμ]
  ext T hT
  have hG : Measurable (fun p : Pre β α i =>
      rest K₀ K μ jd i p (Prod.mk (p.2 ⟨i, le_rfl⟩) ⁻¹' T)) :=
    Kernel.measurable_kernel_prodMk_left
      (κ := rest K₀ K μ jd i)
      (t := {x : Pre β α i × Joint β Ω α | (x.1.2 ⟨i, le_rfl⟩, x.2) ∈ T}) (hF hT)
  rw [Measure.map_apply hF hT, Measure.compProd_apply (hF hT), Measure.compProd_apply hT,
    lintegral_map
      (Kernel.measurable_kernel_prodMk_left (κ := rest K₀ K μ jd i) (hF hT))
      (measurable_pre i)]
  refine (Measure.lintegral_bind (Kernel.aemeasurable _)
    (hG.comp (measurable_pre i)).aemeasurable).trans (lintegral_congr fun V => ?_)
  have hT' : MeasurableSet (Prod.mk V ⁻¹' T : Set (Joint β Ω α)) := measurable_prodMk_left hT
  rw [given, Kernel.comp_apply, Measure.bind_apply hT' (Kernel.aemeasurable _),
    Kernel.map_apply _ (measurable_pre i),
    lintegral_map (Kernel.measurable_coe _ hT') (measurable_pre i)]
  refine lintegral_congr_ae ((chain_top i V).mono fun c hc => ?_)
  change rest K₀ K μ jd i (pre i c) (Prod.mk (c.2 i) ⁻¹' T) = _
  rw [hc]

end SigmaModel.CalReferenceSpine
