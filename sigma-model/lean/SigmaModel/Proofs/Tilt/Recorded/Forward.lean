module

public import SigmaModel.Proofs.Tilt.Recorded.Chain

/-!
# The record of a step given everything finer, for `TiltRecordedReference` (P2:L5534–5538)

If the record of step `i` and the level below it have law `ν ⊗ₘ Q`, then, after the steps below `i`
and the draw at level `0`, the record is drawn by `Q` given any function of the finer side which
determines the level `i`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltRecordedReference

variable {J : ℕ} {X : Fin (J+1) → Type*} {Z : Fin J → Type*}
  [∀ k, MeasurableSpace (X k)] [∀ i, MeasurableSpace (Z i)]
  [∀ k, Nonempty (X k)] [∀ i, Nonempty (Z i)] [∀ k, MeasurableSingletonClass (X k)]
  {K : ∀ i : Fin J, Kernel (X i.succ) (Z i)} [∀ i, IsMarkovKernel (K i)]
  {u : ∀ i : Fin J, Z i → X i.castSucc}
  {Q : Type*} [MeasurableSpace Q] {init : Kernel (X 0) Q} [IsMarkovKernel init]
  {Φ : Type*} [MeasurableSpace Φ]

theorem ae_tailKernel_level (hu : ∀ i, Measurable (u i)) (k : Fin (J+1)) (v : X k) :
    ∀ᵐ p ∂tailKernel K u init k v, p.1.2 k = v := by
  have hm : Measurable fun x : ChainState X Z => x.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have hs : MeasurableSet {p : ChainState X Z × Q | p.1.2 k = v}ᶜ :=
    ((hm.comp measurable_fst) (measurableSet_singleton v)).compl
  rw [ae_iff]
  change tailKernel K u init k v {p : ChainState X Z × Q | p.1.2 k = v}ᶜ = 0
  rw [← lintegral_indicator_one hs, lintegral_tailKernel init hu k v
    (measurable_one.indicator hs)]
  have h := ae_below_level (K := K) hu k (atLevel (Z := Z) k v)
  rw [atLevel_self] at h
  refine (lintegral_congr_ae (h.mono fun x hx => ?_)).trans lintegral_zero
  refine (lintegral_congr fun q => ?_).trans lintegral_zero
  have h : (x,q) ∉ {p : ChainState X Z × Q | p.1.2 k = v}ᶜ := Set.notMem_compl_iff.mpr hx
  exact Set.indicator_of_notMem h _

/-- After the steps below `i`, a function of the finer side and the record of step `i` are read
through the level `i`. -/
theorem lintegral_finer (hu : ∀ i, Measurable (u i)) (i : Fin J) (S : Measure (ChainState X Z))
    [SFinite S] {F : ChainState X Z × Q → Φ} (hF : Measurable F)
    (hFm : ∀ ω x q, x.2 i.castSucc = ω.2 i.castSucc → F (merge i.val ω x, q) = F (x,q))
    {s : Φ × Z i → ℝ≥0∞} (hs : Measurable s) :
    ∫⁻ p, s (F p, p.1.1 i) ∂((below K u i.val ∘ₘ S) ⊗ₘ
        init.comap (fun x : ChainState X Z => x.2 0)
          ((measurable_pi_apply _).comp measurable_snd)) =
      ∫⁻ ω, ∫⁻ f, s (f, ω.1 i) ∂((tailKernel K u init i.castSucc).map F) (ω.2 i.castSucc) ∂S := by
  have := isMarkov_below (K := K) hu i.val
  have hg : Measurable fun p : ChainState X Z × Q => s (F p, p.1.1 i) :=
    hs.comp (hF.prodMk ((measurable_pi_apply i).comp measurable_fst.fst))
  have hG := measurable_tail_integrand init hg
  rw [Measure.lintegral_compProd hg]
  change ∫⁻ x, ∫⁻ q, s (F (x,q), x.1 i) ∂init (x.2 0) ∂(below K u i.val ∘ₘ S) = _
  rw [Measure.lintegral_bind (below K u i.val).aemeasurable hG.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hsz : Measurable fun f => s (f, ω.1 i) := hs.comp measurable_prodMk_right
  have hsF : Measurable fun p : ChainState X Z × Q => s (F p, ω.1 i) := hsz.comp hF
  have hlev : ω.2 i.castSucc =
      (atLevel (Z := Z) i.castSucc (ω.2 i.castSucc)).2 i.castSucc := by simp
  have hb : below K u i.val ω =
      (below K u i.val (atLevel i.castSucc (ω.2 i.castSucc))).map (merge i.val ω) :=
    below_merge hu i.val i.isLt.le ω _ hlev
  rw [Kernel.map_apply _ hF, lintegral_map hsz hF,
    lintegral_tailKernel init hu i.castSucc _ hsF, hb,
    lintegral_map hG (measurable_merge _ _)]
  have h := ae_below_level (K := K) hu i.castSucc
    (atLevel (Z := Z) i.castSucc (ω.2 i.castSucc))
  rw [atLevel_self] at h
  refine lintegral_congr_ae (h.mono fun x hx => ?_)
  have h0 : (merge i.val ω x).2 0 = x.2 0 := merge_zero i.castSucc hx
  have h1 : (merge i.val ω x).1 i = ω.1 i := by simp [merge]
  dsimp only
  rw [h0, h1]
  exact lintegral_congr fun q => by rw [hFm ω x q hx]

/-- The record of step `i` given the finer side. -/
theorem map_finer_record (hu : ∀ i, Measurable (u i)) (i : Fin J) (S : Measure (ChainState X Z))
    [SFinite S] {F : ChainState X Z × Q → Φ} (hF : Measurable F)
    (hFm : ∀ ω x q, x.2 i.castSucc = ω.2 i.castSucc → F (merge i.val ω x, q) = F (x,q))
    (r : Φ → X i.castSucc) (hr : Measurable r) (hrF : ∀ x q, r (F (x,q)) = x.2 i.castSucc)
    (ν : Measure (X i.castSucc)) [SFinite ν] (W : Kernel (X i.castSucc) (Z i))
    [IsMarkovKernel W] (hS : S.map (fun ω => (ω.2 i.castSucc, ω.1 i)) = ν ⊗ₘ W) :
    let P := (below K u i.val ∘ₘ S) ⊗ₘ init.comap (fun x : ChainState X Z => x.2 0)
      ((measurable_pi_apply _).comp measurable_snd)
    P.map (fun p => (F p, p.1.1 i)) = (P.map F) ⊗ₘ W.comap r hr := by
  intro P
  have := isMarkov_below (K := K) hu i.val
  have := isMarkov_tailKernel (K := K) init hu i.castSucc
  set H := (tailKernel K u init i.castSucc).map F with hH
  have : IsMarkovKernel H := Kernel.IsMarkovKernel.map _ hF
  have hpair : Measurable fun ω : ChainState X Z => (ω.2 i.castSucc, ω.1 i) :=
    ((measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hrec : Measurable fun p : ChainState X Z × Q => (F p, p.1.1 i) :=
    hF.prodMk ((measurable_pi_apply i).comp measurable_fst.fst)
  have hlevel : S.map (fun ω => ω.2 i.castSucc) = ν := by
    have h := congrArg (Measure.map Prod.fst) hS
    rw [Measure.map_map measurable_fst hpair] at h
    exact h.trans (Measure.fst_compProd ν W)
  refine Measure.ext_of_lintegral _ fun s hs => ?_
  have hG : Measurable fun f => ∫⁻ z, s (f,z) ∂W (r f) := by
    have h := hs.lintegral_kernel_prod_right' (κ := W.comap r hr)
    exact h
  have hΨ : Measurable fun p : X i.castSucc × Z i => ∫⁻ f, s (f,p.2) ∂H p.1 := by
    have h : Measurable fun q : (X i.castSucc × Z i) × Φ => s (q.2, q.1.2) :=
      hs.comp (measurable_snd.prodMk measurable_fst.snd)
    exact h.lintegral_kernel_prod_right' (κ := H.comap Prod.fst measurable_fst)
  have h1 : ∫⁻ y, s y ∂P.map (fun p => (F p, p.1.1 i)) =
      ∫⁻ v, ∫⁻ z, ∫⁻ f, s (f,z) ∂H v ∂W v ∂ν := by
    rw [lintegral_map hs hrec, lintegral_finer hu i S hF hFm hs, ← hH,
      ← Measure.lintegral_compProd hΨ, ← hS, lintegral_map hΨ hpair]
  have h2 : ∫⁻ y, s y ∂(P.map F) ⊗ₘ W.comap r hr =
      ∫⁻ v, ∫⁻ f, ∫⁻ z, s (f,z) ∂W (r f) ∂H v ∂ν := by
    have hs' : Measurable fun p : Φ × Z i => ∫⁻ z, s (p.1,z) ∂W (r p.1) := hG.comp measurable_fst
    have h := lintegral_finer (K := K) (u := u) (init := init) hu i S hF hFm hs'
    rw [Measure.lintegral_compProd hs]
    change ∫⁻ f, ∫⁻ z, s (f,z) ∂W (r f) ∂P.map F = _
    rw [lintegral_map hG hF, h, ← hlevel, lintegral_map]
    · exact hG.lintegral_kernel
    · exact (measurable_pi_apply _).comp measurable_snd
  rw [h1, h2]
  refine lintegral_congr fun v => ?_
  have hsw : Measurable (Function.uncurry fun z f => s (f,z)) := hs.comp measurable_swap
  rw [lintegral_lintegral_swap hsw.aemeasurable]
  have hae : ∀ᵐ f ∂H v, r f = v := by
    rw [hH, Kernel.map_apply _ hF]
    refine (ae_map_iff hF.aemeasurable (hr (measurableSet_singleton v))).mpr ?_
    exact (ae_tailKernel_level hu i.castSucc v).mono fun p hp => (hrF p.1 p.2).trans hp
  refine lintegral_congr_ae (hae.mono fun f hf => ?_)
  dsimp only
  rw [hf]

end SigmaModel.TiltRecordedReference
