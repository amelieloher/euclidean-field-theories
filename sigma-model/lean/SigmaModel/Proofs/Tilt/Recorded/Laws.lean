module

public import SigmaModel.Proofs.Tilt.Recorded.Chain
import SigmaModel.Proofs.Tilt.Recorded.Forward

/-!
# The three laws of a record of a backward chain, for `TiltRecordedReference`
(P2:L5534–5538, L5554–5563)

For the chain of `Chain.lean` whose levels have the marginal laws `μ`: the record of step `i`
lies above its two levels (`ae_record`), it has the law `K i` given everything coarser
(`coarse_record`), and the law `Q i` given everything finer (`finer_record`), where `Q i` is the
disintegration of the joint law of the step over the fine level.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltRecordedReference

variable {J : ℕ} {X : Fin (J+1) → Type*} {Z : Fin J → Type*}
  [∀ k, MeasurableSpace (X k)] [∀ i, MeasurableSpace (Z i)]
  [∀ k, Nonempty (X k)] [∀ i, Nonempty (Z i)]
  {K : ∀ i : Fin J, Kernel (X i.succ) (Z i)} [∀ i, IsMarkovKernel (K i)]
  {u : ∀ i : Fin J, Z i → X i.castSucc}
  (hu : ∀ i, Measurable (u i))
  (μ : (k : Fin (J+1)) → Measure (X k)) [∀ k, IsProbabilityMeasure (μ k)]
  (hμ : ∀ i : Fin J, (K i ∘ₘ μ i.succ).map (u i) = μ i.castSucc)

include hu

omit [∀ k, IsProbabilityMeasure (μ k)] in
/-- The chain with its draw at level `0` is the chain below the top level, averaged over the
law of the top level. -/
theorem lintegral_chain {Y : Type*} [MeasurableSpace Y] (init : Kernel (X 0) Y)
    [IsMarkovKernel init] (h0 : Measurable fun ω : ChainState X Z => ω.2 0)
    [IsProbabilityMeasure (μ (Fin.last J))]
    {g : ChainState X Z × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂(chainLaw K u μ ⊗ₘ init.comap (fun ω : ChainState X Z => ω.2 0) h0) =
      ∫⁻ v, ∫⁻ p, g p ∂tailKernel K u init (Fin.last J) v ∂μ (Fin.last J) := by
  have := isMarkov_below (K := K) hu J
  have := isProbability_chainLaw (K := K) hu μ
  have hG := measurable_tail_integrand init hg
  rw [Measure.lintegral_compProd hg]
  change ∫⁻ x, ∫⁻ y, g (x,y) ∂init (x.2 0) ∂chainLaw K u μ = _
  unfold chainLaw
  rw [Measure.lintegral_bind (below K u J).aemeasurable hG.aemeasurable,
    lintegral_map hG.lintegral_kernel (measurable_atLevel _)]
  exact lintegral_congr fun v => (lintegral_tailKernel init hu (Fin.last J) v hg).symm

include hμ

/-- The chain cut just after the step `i`. -/
private theorem exists_step (i : Fin J) :
    ∃ A : Measure (ChainState X Z), IsProbabilityMeasure A ∧
      A.map (fun ω => ω.2 i.succ) = μ i.succ ∧
      chainLaw K u μ = below K u i.val ∘ₘ (stepKernel K u i ∘ₘ A) := by
  obtain ⟨A, hA, hcut, hlev⟩ := exists_cut (K := K) hu μ hμ i.succ
  refine ⟨A, hA, hlev, hcut.trans ?_⟩
  change below K u (i.val+1) ∘ₘ A = _
  rw [below_succ i.isLt, ← Measure.comp_assoc]

/-- A property of the record of a step and its two levels which holds for the draw of the step
holds in the chain. -/
theorem ae_record (i : Fin J) {T : Set (X i.succ)} (hT : ∀ᵐ V ∂μ i.succ, V ∈ T)
    {G : Set (X i.succ × Z i × X i.castSucc)} (hG : MeasurableSet G)
    (hfib : ∀ V ∈ T, ∀ᵐ z ∂K i V, (V, z, u i z) ∈ G) :
    ∀ᵐ ω ∂chainLaw K u μ, (ω.2 i.succ, ω.1 i, ω.2 i.castSucc) ∈ G := by
  obtain ⟨A, hA, hlev, hcut⟩ := exists_step hu μ hμ i
  let f : ChainState X Z → X i.succ × Z i × X i.castSucc :=
    fun ω => (ω.2 i.succ, ω.1 i, ω.2 i.castSucc)
  have hf : Measurable f :=
    ((measurable_pi_apply _).comp measurable_snd).prodMk
      (((measurable_pi_apply _).comp measurable_fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd))
  have hstep : ∀ᵐ ω ∂(stepKernel K u i ∘ₘ A), f ω ∈ G := by
    have hb : MeasurableSet (f ⁻¹' G)ᶜ := (hf hG).compl
    have hsupp : ∀ᵐ ω ∂A, ω.2 i.succ ∈ T := by
      have hm : Measurable fun ω : ChainState X Z => ω.2 i.succ :=
        (measurable_pi_apply _).comp measurable_snd
      refine ae_of_ae_map (p := fun V => V ∈ T) hm.aemeasurable ?_
      rw [hlev]
      exact hT
    rw [ae_iff]
    change (stepKernel K u i ∘ₘ A) (f ⁻¹' G)ᶜ = 0
    rw [← lintegral_indicator_one hb, lintegral_step hu i A (measurable_one.indicator hb)]
    refine lintegral_eq_zero_of_ae_eq_zero (hsupp.mono fun ω hω => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero ((hfib _ hω).mono fun z hz => ?_)
    have hmem : setStep u i ω z ∉ (f ⁻¹' G)ᶜ := by
      refine Set.notMem_compl_iff.mpr ?_
      have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
      have e : f (setStep u i ω z) = (ω.2 i.succ, z, u i z) := by
        simp [f, setStep, Function.update_of_ne hne]
      rw [Set.mem_preimage, e]
      exact hz
    exact Set.indicator_of_notMem hmem _
  have hfm : (chainLaw K u μ).map f = (stepKernel K u i ∘ₘ A).map f := by
    rw [hcut]
    refine map_comp_upper hu i.isLt.le _ hf fun ω x => ?_
    simp [f, merge]
  have hΛ : ∀ᵐ t ∂(chainLaw K u μ).map f, t ∈ G := by
    rw [hfm]
    exact (ae_map_iff hf.aemeasurable hG).2 hstep
  exact (ae_map_iff hf.aemeasurable hG).1 hΛ

/-- The record of a step given everything coarser. -/
theorem coarse_record (i : Fin J)
    (c : ChainState X Z →
      ((k : {k : Fin (J+1) // i.succ ≤ k}) → X k.val) × ((k : {k : Fin J // i < k}) → Z k.val))
    (hc : c = fun ω => (fun k => ω.2 k.val, fun k => ω.1 k.val))
    (r : ((k : {k : Fin (J+1) // i.succ ≤ k}) → X k.val) ×
      ((k : {k : Fin J // i < k}) → Z k.val) → X i.succ)
    (hr : Measurable r) (hrc : ∀ ω, r (c ω) = ω.2 i.succ) :
    (chainLaw K u μ).map (fun ω => (c ω, ω.1 i)) =
      ((chainLaw K u μ).map c) ⊗ₘ (K i).comap r hr := by
  obtain ⟨A, hA, -, hcut⟩ := exists_step hu μ hμ i
  have hcm : Measurable c := by
    rw [hc]
    exact (Measurable.of_eval fun k => (measurable_pi_apply k.val).comp measurable_snd).prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply k.val).comp measurable_fst)
  have hpm : Measurable fun ω : ChainState X Z => (c ω, ω.1 i) :=
    hcm.prodMk ((measurable_pi_apply i).comp measurable_fst)
  have := isMarkov_stepKernel (K := K) hu i
  have h1 : (stepKernel K u i ∘ₘ A).map (fun ω => (c ω, ω.1 i)) =
      (A.map c) ⊗ₘ (K i).comap r hr := by
    refine map_step_record hu i A hcm r hr (fun ω z => ?_) hrc
    rw [hc]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · have hne : k.val ≠ i.castSucc := (lt_of_lt_of_le (Fin.castSucc_lt_succ (i := i)) k.2).ne'
      exact Function.update_of_ne hne _ _
    · exact Function.update_of_ne k.2.ne' _ _
  have hcU : ∀ ω x : ChainState X Z, c (merge i.val ω x) = c ω := fun ω x => by
    rw [hc]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · have hk : i.val + 1 ≤ k.val.val := k.2
      have hn : ¬k.val.val < i.val := by omega
      exact ite_eq_right hn
    · have hk : i.val < k.val.val := k.2
      have hn : ¬k.val.val < i.val := by omega
      exact ite_eq_right hn
  have h2 : (chainLaw K u μ).map c = A.map c := by
    have h := congrArg (Measure.map Prod.fst) h1
    rw [Measure.map_map measurable_fst hpm] at h
    rw [hcut, map_comp_upper hu i.isLt.le _ hcm hcU]
    exact h.trans (Measure.fst_compProd _ _)
  rw [h2, ← h1, hcut]
  refine map_comp_upper hu i.isLt.le _ hpm fun ω x => Prod.ext (hcU ω x) ?_
  exact ite_eq_right (lt_irrefl _)

/-- The record of a step given everything finer. -/
theorem finer_record [∀ k, MeasurableSingletonClass (X k)] {Y : Type*} [MeasurableSpace Y]
    (init : Kernel (X 0) Y) [IsMarkovKernel init]
    (h0 : Measurable fun ω : ChainState X Z => ω.2 0)
    (i : Fin J) (Q : Kernel (X i.castSucc) (Z i)) [IsMarkovKernel Q]
    (hQ : (K i ∘ₘ μ i.succ).map (fun z => (u i z, z)) = μ i.castSucc ⊗ₘ Q)
    (F : ChainState X Z × Y →
      (Y × ((k : {k : Fin (J+1) // k ≤ i.castSucc}) → X k.val)) ×
        ((k : {k : Fin J // k < i}) → Z k.val))
    (hF : F = fun p => ((p.2, fun k => p.1.2 k.val), fun k => p.1.1 k.val))
    (r : (Y × ((k : {k : Fin (J+1) // k ≤ i.castSucc}) → X k.val)) ×
      ((k : {k : Fin J // k < i}) → Z k.val) → X i.castSucc)
    (hr : Measurable r) (hrF : ∀ x y, r (F (x,y)) = x.2 i.castSucc) :
    (chainLaw K u μ ⊗ₘ init.comap (fun ω : ChainState X Z => ω.2 0) h0).map
        (fun p => (F p, p.1.1 i)) =
      ((chainLaw K u μ ⊗ₘ init.comap (fun ω : ChainState X Z => ω.2 0) h0).map F) ⊗ₘ
        Q.comap r hr := by
  obtain ⟨A, hA, hlev, hcut⟩ := exists_step hu μ hμ i
  have := isMarkov_stepKernel (K := K) hu i
  have hS : (stepKernel K u i ∘ₘ A).map (fun ω => (ω.2 i.castSucc, ω.1 i)) =
      μ i.castSucc ⊗ₘ Q := by
    have h := map_step_level (K := K) hu i A
    rw [hlev] at h
    exact h.trans hQ
  have hFm : Measurable F := by
    rw [hF]
    exact (measurable_snd.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply k.val).comp measurable_fst.snd)).prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply k.val).comp measurable_fst.fst)
  rw [hcut]
  refine map_finer_record (K := K) (u := u) (init := init) hu i _ hFm (fun ω x y hx => ?_)
    r hr hrF (μ i.castSucc) Q hS
  rw [hF]
  refine Prod.ext (Prod.ext rfl (funext fun k => ?_)) (funext fun k => ?_)
  · change (merge i.val ω x).2 k.val = x.2 k.val
    rcases lt_or_eq_of_le k.2 with hlt | heq
    · have hlt' : k.val.val < i.val := hlt
      exact ite_eq_left hlt'
    · have hn : ¬k.val.val < i.val := by rw [heq]; simp
      refine (ite_eq_right hn).trans ?_
      rw [heq]
      exact hx.symm
  · have hk : k.val.val < i.val := k.2
    exact ite_eq_left hk

end SigmaModel.TiltRecordedReference
