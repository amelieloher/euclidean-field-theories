module

public import SigmaModel.Proofs.Lift.ResampleInitial.Iteration
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Statements.Lift.History

/-! Initial resampling of a microscopic block union, L3813 and L3826.
The conditional mean of the second history is the exterior average. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LiftInitial

open Bg

variable {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)

include hn hr in
theorem full_forward_kernel :
    ∃ K : Kernel (Config (X.Grp 0) n) (X.LocHistory J n), IsMarkovKernel K ∧
      (∀ q, K q = forwardHist X g b q) ∧
      ((X.locMarginal g b β 0) ⊗ₘ K).map Prod.snd = X.locHistoryLaw g b β J := by
  obtain ⟨κ, hκ, he, hmap⟩ := Tools.liftFutureLaw_kernel (n := n) (J := J) X g b A hn β hr
  let f := fun z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val + 1)) n) =>
    (Fin.cases z.1 z.2 : X.LocHistory J n)
  have hf : Measurable f := measurable_cases X
  let K := (Kernel.id ×ₖ κ).map f
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hf
  have hK (q : Config (X.Grp 0) n) : K q = forwardHist X g b q := by
    rw [show K q = ((Kernel.id ×ₖ κ).map f) q from rfl, Kernel.map_apply _ hf,
      Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hf measurable_prodMk_left, he]
    rfl
  refine ⟨K, inferInstance, hK, ?_⟩
  let μ := X.locMarginal (n := n) g b β 0
  have : IsProbabilityMeasure μ := ⟨by
    unfold μ TorusChain.locMarginal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (LocHistoryProof.density_zero (n := n) X g b β (by omega)).2.2⟩
  apply Measure.ext_of_lintegral
  intro F hF
  have htest : Measurable (fun z : Config (X.Grp 0) n × X.LocHistory J n => F z.2) :=
    hF.comp measurable_snd
  rw [lintegral_map hF measurable_snd, Measure.lintegral_compProd htest, ← hmap,
    lintegral_map hF hf, Measure.lintegral_compProd (show Measurable (fun z => F (f z)) from
      hF.comp hf)]
  apply lintegral_congr
  intro q
  rw [hK, forwardHist, lintegral_map hF]
  · rw [he]
  · exact hf.comp (measurable_const.prodMk measurable_id)

theorem forward_zero_ae (K : Kernel (Config (X.Grp 0) n) (X.LocHistory J n))
    (hK : ∀ q, K q = forwardHist X g b q) (q : Config (X.Grp 0) n) :
    ∀ᵐ h ∂K q, h 0 = q := by
  rw [hK, forwardHist]
  apply (ae_map_iff ((measurable_cases X).comp
    (measurable_const.prodMk measurable_id)).aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2
  exact ae_of_all _ fun _ => rfl

/-- The update kernel has the original microscopic law as its invariant law,
and preserves the exterior spins almost surely. -/
theorem initial_update (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (hn : 0 < n) (D : Finset (Site (t 0) (w 0))) :
    let X := rectChain t w
    let μ := X.locMarginal (n := n) g b β 0
    ∃ U : Kernel (Config (X.Grp 0) n) (Config (X.Grp 0) n), IsMarkovKernel U ∧
      (∀ q, U q = condUpdate β D q) ∧
      (μ ⊗ₘ U).map Prod.fst = μ ∧ (μ ⊗ₘ U).map Prod.snd = μ ∧
      ∀ᵐ z ∂μ ⊗ₘ U, ∀ x ∉ D, z.1 x = z.2 x := by
  intro X μ
  classical
  obtain ⟨U, hU, he⟩ := Bg.CondUpdateKernel.proof n (t 0) (w 0) hn β D
  have hμ : μ = torusLaw β (t 0) (w 0) n :=
    LocReflectionProof.rectangular_marginal_zero t w g b β hn
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    exact isProbabilityMeasure_torusLaw hn β (t 0) (w 0)
  have hG := Bg.TorusDisintegration.proof n hn β (t 0) (w 0)
  refine ⟨U, hU, he, ?_, ?_, ?_⟩
  · exact Measure.fst_compProd μ U
  · rw [show (μ ⊗ₘ U).map Prod.snd = μ.bind U from Measure.snd_compProd μ U]
    rw [show (U : Config (X.Grp 0) n → Measure (Config (X.Grp 0) n)) =
      condUpdate β D from funext he, hμ]
    exact hG.2 D
  · have hm : MeasurableSet {z : QPair (n := n) X 0 | ∀ x ∉ D, z.1 x = z.2 x} := by
      rw [show {z : QPair (n := n) X 0 | ∀ x ∉ D, z.1 x = z.2 x} =
        ⋂ x : (Dᶜ : Finset (Site (t 0) (w 0))), {z | z.1 x.val = z.2 x.val} from by
          ext z; simp]
      exact MeasurableSet.iInter fun x => measurableSet_eq_fun
        ((measurable_pi_apply x.val).comp measurable_fst)
        ((measurable_pi_apply x.val).comp measurable_snd)
    apply Measure.ae_compProd_of_ae_ae hm
    apply ae_of_all
    intro q
    rw [he, condUpdate]
    apply (ae_map_iff (continuous_glue D q).measurable.aemeasurable
      (measurable_prodMk_left hm)).2
    exact ae_of_all _ fun v x hx => by simp [glue, hx]

/-- Marginal projection of the history pair when the initial spin marginal is fixed. -/
theorem pair_marginal {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
    (ρ : Measure E) [IsProbabilityMeasure ρ] (κ : Kernel E V) [IsMarkovKernel κ]
    (K : Kernel (Config (X.Grp 0) n) (X.LocHistory J n)) [IsMarkovKernel K]
    (p : E → Config (X.Grp 0) n) (r : V → X.LocHistory J n)
    (hp : Measurable p) (hr : Measurable r)
    (hρ : ρ.map p = X.locMarginal g b β 0)
    (hK : (X.locMarginal g b β 0 ⊗ₘ K).map Prod.snd = X.locHistoryLaw g b β J)
    (hκ : ∀ᵐ z ∂ρ, (κ z).map r = K (p z)) :
    ((ρ ⊗ₘ κ).map Prod.snd).map r = X.locHistoryLaw g b β J := by
  have hz := compProd_project ρ κ K p r hp hr hκ
  rw [hρ] at hz
  rw [Measure.map_map hr measurable_snd]
  have hm : Measurable (fun z : E × V => (p z.1, r z.2)) :=
    (hp.comp measurable_fst).prodMk (hr.comp measurable_snd)
  have he : r ∘ Prod.snd = Prod.snd ∘ (fun z : E × V => (p z.1, r z.2)) := rfl
  rw [he, ← Measure.map_map measurable_snd hm, hz, hK]

theorem forward_mean_ae
    (K : Kernel (Config (X.Grp 0) n) (X.LocHistory J n)) [IsMarkovKernel K]
    (hK : ∀ q, K q = forwardHist X g b q)
    (hm : ((X.locMarginal g b β 0) ⊗ₘ K).map Prod.snd = X.locHistoryLaw g b β J)
    (f : X.LocHistory J n → ℝ) (hf : Integrable f (X.locHistoryLaw g b β J))
    [IsProbabilityMeasure (X.locMarginal (n := n) g b β 0)] :
    let H := fun q => ∫ h, f h ∂K q
    Integrable H (X.locMarginal g b β 0) ∧
      H =ᵐ[X.locMarginal g b β 0] X.liftHat g b f := by
  intro H
  have hf' : Integrable (fun z : Config (X.Grp 0) n × X.LocHistory J n => f z.2)
      (X.locMarginal g b β 0 ⊗ₘ K) := by
    apply Integrable.comp_measurable (μ := X.locMarginal g b β 0 ⊗ₘ K) _ measurable_snd
    rw [hm]
    exact hf
  obtain ⟨ha, hb⟩ := Tools.compProd_integrable_mean (X.locMarginal g b β 0) K
    (fun z => f z.2) hf'
  refine ⟨hb, ?_⟩
  filter_upwards [ha] with q hq
  have hF : Measurable (fun V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n =>
      (Fin.cases q V : X.LocHistory J n)) :=
    (measurable_cases X).comp (measurable_const.prodMk measurable_id)
  change (∫ h, f h ∂K q) = _
  rw [hK, forwardHist, integral_map hF.aemeasurable]
  · rfl
  · rw [hK, forwardHist] at hq
    exact hq.aestronglyMeasurable

/-- The exterior average can be computed using any almost everywhere version of
the forward mean. -/
theorem exterior_mean (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (D : Finset (Site (t 0) (w 0)))
    (μ : Measure (Config (Site (t 0) (w 0)) n)) [IsProbabilityMeasure μ]
    (U : Kernel (Config (Site (t 0) (w 0)) n) (Config (Site (t 0) (w 0)) n))
    [IsMarkovKernel U] (he : ∀ q, U q = condUpdate β D q)
    (hm : (μ ⊗ₘ U).map Prod.snd = μ)
    (H F : Config (Site (t 0) (w 0)) n → ℝ) (hH : Integrable H μ)
    (hF : H =ᵐ[μ] F) :
    Integrable (liftExteriorAvg β D F) μ ∧
      ∀ S : Set (Config (Site (t 0) (w 0)) n), MeasurableSet S →
      (∫ z in Prod.fst ⁻¹' S, H z.2 ∂μ ⊗ₘ U) =
        ∫ q in S, liftExteriorAvg β D F q ∂μ := by
  have hH' : Integrable (fun z : QPair (n := n) (rectChain t w) 0 => H z.2) (μ ⊗ₘ U) := by
    apply Integrable.comp_measurable _ measurable_snd
    rw [hm]
    exact hH
  obtain ⟨ha, hb⟩ := Tools.compProd_integrable_mean μ U (fun z => H z.2) hH'
  have hcongr : ∀ᵐ z ∂μ ⊗ₘ U, H z.2 = F z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hm]; exact hF)
  have hcongr' := Measure.ae_ae_of_ae_compProd hcongr
  have hmean : (fun q => ∫ v, H v ∂U q) =ᵐ[μ] liftExteriorAvg β D F := by
    filter_upwards [ha, hcongr'] with q hq hc
    have hFi : Integrable F (U q) := hq.congr hc
    rw [integral_congr_ae hc, he, condUpdate, integral_map
      (continuous_glue D q).measurable.aemeasurable]
    · rfl
    · rw [he, condUpdate] at hFi
      exact hFi.aestronglyMeasurable
  refine ⟨hb.congr hmean, fun S hS => ?_⟩
  rw [← Tools.compProd_setIntegral_fst μ U (fun z => H z.2) hH' S hS]
  exact setIntegral_congr_ae hS (hmean.mono fun _ h _ => h)

/-- Attach the same future law to a Gibbs resampling pair, sharing the
designated unaffected observations at every level. -/
theorem initial_pair (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (hn : 2 ≤ n) (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ) (β : ℝ)
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (D : Finset (Site (t 0) (w 0))) (U : ∀ i, Finset ((rectChain t w).Grp i))
    (hU₀ : ∀ x ∈ U 0, x ∉ D)
    (hU : ∀ i < J, ∀ Y ∈ U (i + 1), ∀ k ∈ (g i).block,
      ((rectChain t w).per i).siteOf (g i) ((rectChain t w).per (i + 1)) Y k ∈ U i) :
    let X := rectChain t w
    ∃ ν : Measure (HPair (n := n) X J), LiftResamplePair X g b β ν
      (fun f => liftExteriorAvg β D (X.liftHat g b f)) ∧
      ∀ᵐ v ∂ν, ∀ j : Fin (J + 1), ∀ x ∈ U j.val, v.1 j x = v.2 j x := by
  classical
  intro X
  let μ₀ := X.locMarginal (n := n) g b β 0
  let μ := X.locHistoryLaw (n := n) g b β J
  have : IsProbabilityMeasure μ₀ := by
    change IsProbabilityMeasure ((rectChain t w).locMarginal (n := n) g b β 0)
    rw [LocReflectionProof.rectangular_marginal_zero t w g b β (by omega)]
    exact isProbabilityMeasure_torusLaw (by omega : 0 < n) β (t 0) (w 0)
  obtain ⟨R, hR, hRe, hRf, hRs, hRa⟩ := initial_update (n := n) g b β t w (by omega) D
  let ρ := μ₀ ⊗ₘ R
  obtain ⟨κ, hκ, hprop⟩ := coupled_history (n := n) X g b A hn J hr U hU
  obtain ⟨K, hK, hKe, hKm⟩ := full_forward_kernel (n := n) (J := J) X g b A hn β hr
  have hg : ∀ᵐ z ∂ρ, (κ z).map Prod.fst = K z.1 ∧ (κ z).map Prod.snd = K z.2 ∧
      ∀ᵐ v ∂κ z, ∀ j : Fin (J + 1), ∀ x ∈ U j.val, v.1 j x = v.2 j x := by
    filter_upwards [hRa] with z hz
    obtain ⟨h₁, h₂, h₃⟩ := hprop z (fun x hx => hz x (hU₀ x hx))
    exact ⟨h₁.trans (hKe z.1).symm, h₂.trans (hKe z.2).symm, h₃⟩
  let σ := ρ ⊗ₘ κ
  let ν := σ.map Prod.snd
  have hνf : ν.map Prod.fst = μ := pair_marginal X g b β ρ κ K Prod.fst Prod.fst
    measurable_fst measurable_fst hRf hKm (hg.mono fun _ h => h.1)
  have hνs : ν.map Prod.snd = μ := pair_marginal X g b β ρ κ K Prod.snd Prod.snd
    measurable_snd measurable_snd hRs hKm (hg.mono fun _ h => h.2.1)
  refine ⟨ν, ⟨hνf, hνs, ?_⟩, ?_⟩
  · let L : Kernel (QPair (n := n) X 0) (X.LocHistory J n) :=
      K.comap Prod.snd measurable_snd
    have : IsMarkovKernel L := by dsimp [L]; infer_instance
    let ξ := ρ ⊗ₘ L
    let π (z : QPair (n := n) X 0 × HPair (n := n) X J) := (z.1, z.2.2)
    have hπ : Measurable π := measurable_fst.prodMk measurable_snd.snd
    have hξ : σ.map π = ξ := by
      have h := compProd_project ρ κ L id Prod.snd measurable_id measurable_snd
        (hg.mono fun _ h => h.2.1)
      simpa only [id_eq, Measure.map_id, π, σ, ξ] using h
    have hs : ∀ᵐ z ∂σ, z.2.1 0 = z.1.1 := by
      have hm₁ : Measurable (fun z : QPair (n := n) X 0 × HPair (n := n) X J =>
          z.2.1 0) := (measurable_pi_apply 0).comp measurable_snd.fst
      have hm₂ : Measurable (fun z : QPair (n := n) X 0 × HPair (n := n) X J =>
          z.1.1) := measurable_fst.fst
      apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun hm₁ hm₂)
      filter_upwards [hg] with z hz
      have h := forward_zero_ae X g b K hKe z.1
      rw [← hz.1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    intro f hf
    let H := fun q => ∫ h, f h ∂K q
    obtain ⟨hH, hHe⟩ := forward_mean_ae X g b β K hKe hKm f hf
    obtain ⟨hAvg, hAvgEq⟩ := exterior_mean β t w D μ₀ R hRe hRs H
      (X.liftHat g b f) hH hHe
    refine ⟨hAvg, fun S hS => ?_⟩
    have hfa : Integrable (fun v : HPair (n := n) X J => f v.2) ν := by
      apply Integrable.comp_measurable _ measurable_snd
      rwa [hνs]
    have hfξ : Integrable (fun z : QPair (n := n) X 0 × X.LocHistory J n => f z.2) ξ := by
      apply Integrable.comp_measurable _ measurable_snd
      rw [← hξ, Measure.map_map measurable_snd hπ]
      change Integrable f (σ.map (Prod.snd ∘ Prod.snd))
      rw [← Measure.map_map measurable_snd measurable_snd]
      rwa [hνs]
    have hS₁ : MeasurableSet ((fun v : HPair (n := n) X J => v.1 0) ⁻¹' S) :=
      ((measurable_pi_apply 0).comp measurable_fst) hS
    have hS₂ : MeasurableSet ((fun z : QPair (n := n) X 0 × X.LocHistory J n =>
        z.1.1) ⁻¹' S) := measurable_fst.fst hS
    calc
      (∫ v in (fun v : HPair (n := n) X J => v.1 0) ⁻¹' S, f v.2 ∂ν) =
          ∫ z in (fun z : QPair (n := n) X 0 × HPair (n := n) X J => z.2.1 0) ⁻¹' S,
            f z.2.2 ∂σ :=
        setIntegral_map hS₁ hfa.aestronglyMeasurable measurable_snd.aemeasurable
      _ = ∫ z in (fun z : QPair (n := n) X 0 × HPair (n := n) X J => z.1.1) ⁻¹' S,
            f z.2.2 ∂σ := by
        have ht₁ : MeasurableSet
            ((fun z : QPair (n := n) X 0 × HPair (n := n) X J => z.2.1 0) ⁻¹' S) :=
          measurable_snd hS₁
        have ht₂ : MeasurableSet
            ((fun z : QPair (n := n) X 0 × HPair (n := n) X J => z.1.1) ⁻¹' S) :=
          hπ hS₂
        rw [← integral_indicator ht₁, ← integral_indicator ht₂]
        apply integral_congr_ae
        filter_upwards [hs] with z hz
        change z.2.1 0 = z.1.1 at hz
        change (if z.2.1 0 ∈ S then f z.2.2 else 0) =
          if z.1.1 ∈ S then f z.2.2 else 0
        rw [hz]
        split <;> simp_all
      _ = ∫ z in (fun z : QPair (n := n) X 0 × X.LocHistory J n => z.1.1) ⁻¹' S,
            f z.2 ∂ξ := by
        rw [← hξ]
        exact (setIntegral_map hS₂ (hξ.symm ▸ hfξ.aestronglyMeasurable)
          hπ.aemeasurable).symm
      _ = ∫ z in Prod.fst ⁻¹' S, H z.2 ∂ρ := by
        exact (Tools.compProd_setIntegral_fst ρ L (fun z => f z.2) hfξ
          (Prod.fst ⁻¹' S) (measurable_fst hS)).symm
      _ = _ := hAvgEq S hS
  · have hm : MeasurableSet {v : HPair (n := n) X J |
        ∀ j : Fin (J + 1), ∀ x ∈ U j.val, v.1 j x = v.2 j x} := by
      rw [show {v : HPair (n := n) X J |
        ∀ j : Fin (J + 1), ∀ x ∈ U j.val, v.1 j x = v.2 j x} =
        ⋂ j : Fin (J + 1), ⋂ x : U j.val, {z | z.1 j x.val = z.2 j x.val} from by
          ext z; simp]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun x => measurableSet_eq_fun
        ((measurable_pi_apply x.val).comp ((measurable_pi_apply j).comp measurable_fst))
        ((measurable_pi_apply x.val).comp ((measurable_pi_apply j).comp measurable_snd))
    apply (ae_map_iff measurable_snd.aemeasurable hm).2
    exact Measure.ae_compProd_of_ae_ae (measurable_snd hm) (hg.mono fun _ h => h.2.2)

end SigmaModel.LiftInitial
