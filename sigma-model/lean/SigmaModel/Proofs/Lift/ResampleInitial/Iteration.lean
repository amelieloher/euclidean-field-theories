module

public import SigmaModel.Proofs.Lift.ResampleInitial.Product
public import SigmaModel.Proofs.Lift.ResampleInitial.Forward
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Iteration of coupled block observations (L3826). Both coordinate histories
have the forward laws at their respective starting configurations. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LiftInitial

/-- Project the two variables of a composition-product when the conditional
projected law depends only on the projected first variable. -/
theorem compProd_project {E F U V : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure E) [IsFiniteMeasure μ] (K : Kernel E F) [IsMarkovKernel K]
    (L : Kernel U V) [IsMarkovKernel L]
    (p : E → U) (q : F → V) (hp : Measurable p) (hq : Measurable q)
    (h : ∀ᵐ e ∂μ, (K e).map q = L (p e)) :
    (μ ⊗ₘ K).map (fun z => (p z.1, q z.2)) = μ.map p ⊗ₘ L := by
  apply Measure.ext_of_lintegral
  intro H hH
  have hz : Measurable (fun z : E × F => (p z.1, q z.2)) :=
    (hp.comp measurable_fst).prodMk (hq.comp measurable_snd)
  have hHF : Measurable (fun z : E × F => H (p z.1, q z.2)) := hH.comp hz
  rw [lintegral_map hH hz, Measure.lintegral_compProd hHF,
    Measure.lintegral_compProd hH, lintegral_map hH.lintegral_kernel_prod_right' hp]
  apply lintegral_congr_ae
  filter_upwards [h] with e he
  have htest : Measurable (fun v => H (p e, v)) :=
    hH.comp (measurable_const.prodMk measurable_id)
  rw [← he, lintegral_map htest hq]

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (A : ℕ → ℝ) (hn : 2 ≤ n)

abbrev HPair (J : ℕ) := X.LocHistory J n × X.LocHistory J n

abbrev QPair (J : ℕ) := Config (X.Grp J) n × Config (X.Grp J) n

private def lastPair {J : ℕ} (z : HPair (n := n) X J) : QPair (n := n) X J :=
  (z.1 (Fin.last J), z.2 (Fin.last J))

private theorem measurable_lastPair {J : ℕ} : Measurable (lastPair (n := n) X (J := J)) :=
  ((measurable_pi_apply (Fin.last J)).comp measurable_fst).prodMk
    ((measurable_pi_apply (Fin.last J)).comp measurable_snd)

private def appendPair {J : ℕ} (z : HPair (n := n) X J × QPair (n := n) X (J + 1)) :
    HPair (n := n) X (J + 1) :=
  (Fin.snoc z.1.1 z.2.1, Fin.snoc z.1.2 z.2.2)

private theorem measurable_appendPair {J : ℕ} :
    Measurable (appendPair (n := n) X (J := J)) :=
  ((LocHistoryProof.measurable_snoc X).comp
    (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((LocHistoryProof.measurable_snoc X).comp
      (measurable_fst.snd.prodMk measurable_snd.snd))

private def agree {J : ℕ} (U : ∀ i, Finset (X.Grp i)) (z : HPair (n := n) X J) : Prop :=
  ∀ j : Fin (J + 1), ∀ x ∈ U j.val, z.1 j x = z.2 j x

private theorem measurable_agree {J : ℕ} (U : ∀ i, Finset (X.Grp i)) :
    MeasurableSet {z : HPair (n := n) X J | agree X U z} := by
  classical
  have hs : {z : HPair (n := n) X J | agree X U z} =
      ⋂ j : Fin (J + 1), ⋂ x : U j.val, {z | z.1 j x.val = z.2 j x.val} := by
    ext z
    simp [agree]
  rw [hs]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun x => measurableSet_eq_fun
    ((measurable_pi_apply x.val).comp ((measurable_pi_apply j).comp measurable_fst))
    ((measurable_pi_apply x.val).comp ((measurable_pi_apply j).comp measurable_snd))

include hn in
private theorem forward_append {J : ℕ} (hr : ∀ k < J + 1, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) :
    let L := (stepKernel (n := n) X g b hn J).comap
      (fun p : X.LocHistory J n => p (Fin.last J)) (measurable_pi_apply _)
    ((forwardHist (J := J) X g b q) ⊗ₘ L).map
      (fun z => Fin.snoc z.1 z.2) = forwardHist (J := J + 1) X g b q := by
  intro L
  have := Tools.liftFutureLaw_probability (J := J) X g b A hn
    (fun k hk => hr k (by omega)) q
  have : IsProbabilityMeasure (forwardHist (J := J) X g b q) := by
    unfold forwardHist
    have hm : Measurable (fun V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n =>
        (Fin.cases q V : X.LocHistory J n)) :=
      (measurable_cases (n := n) (J := J) X).comp
        (measurable_const.prodMk measurable_id)
    refine ⟨?_⟩
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have := stepKernel_markov (n := n) X g b A hn J (hr J (by omega)).1 (hr J (by omega)).2
  have : IsMarkovKernel L := by dsimp [L]; infer_instance
  apply Measure.ext_of_lintegral
  intro F hF
  have hFs : Measurable (fun p : X.LocHistory J n × Config (X.Grp (J + 1)) n =>
      F (Fin.snoc p.1 p.2)) := hF.comp (LocHistoryProof.measurable_snoc X)
  rw [lintegral_map hF (LocHistoryProof.measurable_snoc X),
    Measure.lintegral_compProd hFs, forwardHist_succ X g b A hn hr q F hF]
  apply lintegral_congr
  intro p
  dsimp [L]
  rw [stepKernel_apply X g b A hn J (hr J (by omega)).1 (hr J (by omega)).2]
  have ht := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof A hn J
    (hr J (by omega)).1 (hr J (by omega)).2
  have hd : Measurable (fun v => ENNReal.ofReal (X.locTransition g b J (p (Fin.last J)) v)) :=
    (ht.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hF' : Measurable (fun v : Config (X.Grp (J + 1)) n => F (Fin.snoc p v)) :=
    hFs.comp (measurable_const.prodMk measurable_id)
  exact lintegral_withDensity_eq_lintegral_mul _ hd hF'

include hn in
private theorem append_project {J : ℕ} (hr : ∀ k < J + 1, (g k).IsRegular A ∧ 0 < b k)
    (U : Finset (X.Grp (J + 1))) (μ : Measure (HPair (n := n) X J))
    [IsProbabilityMeasure μ] (q₀ : Config (X.Grp 0) n)
    (p : HPair (n := n) X J → X.LocHistory J n)
    (r : QPair (n := n) X (J + 1) → Config (X.Grp (J + 1)) n)
    (s : HPair (n := n) X (J + 1) → X.LocHistory (J + 1) n)
    (hp : Measurable p) (hr' : Measurable r) (hs : Measurable s)
    (hS : ∀ z, s (appendPair X z) = Fin.snoc (p z.1) (r z.2))
    (hμ : μ.map p = forwardHist X g b q₀)
    (hLaw : ∀ᵐ z ∂μ, (pairStep X g b hn J U (lastPair X z)).map r =
      stepKernel X g b hn J (p z (Fin.last J))) :
    let K := (pairStep (n := n) X g b hn J U).comap
      (lastPair X) (measurable_lastPair X)
    ((μ ⊗ₘ K).map (appendPair X)).map s = forwardHist X g b q₀ := by
  intro K
  have := pairStep_markov (n := n) X g b A hn J (hr J (by omega)).1 (hr J (by omega)).2 U
  have := stepKernel_markov (n := n) X g b A hn J (hr J (by omega)).1 (hr J (by omega)).2
  have : IsMarkovKernel K := by dsimp [K]; infer_instance
  let L := (stepKernel (n := n) X g b hn J).comap
    (fun p : X.LocHistory J n => p (Fin.last J)) (measurable_pi_apply _)
  have : IsMarkovKernel L := by dsimp [L]; infer_instance
  have h := compProd_project μ K L p r hp hr' hLaw
  rw [Measure.map_map hs (measurable_appendPair X)]
  simp only [Function.comp_def, hS]
  have hmap : Measurable (fun z : HPair (n := n) X J × QPair (n := n) X (J + 1) =>
      (p z.1, r z.2)) := (hp.comp measurable_fst).prodMk (hr'.comp measurable_snd)
  erw [← Measure.map_map (LocHistoryProof.measurable_snoc X) hmap, h, hμ]
  exact forward_append X g b A hn hr q₀

include hn in
private theorem append_agree {J : ℕ} (hr : (g J).IsRegular A ∧ 0 < b J)
    (U : ∀ i, Finset (X.Grp i)) (μ : Measure (HPair (n := n) X J))
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, agree X U z) :
    let K := (pairStep (n := n) X g b hn J (U (J + 1))).comap
      (lastPair X) (measurable_lastPair X)
    ∀ᵐ z ∂(μ ⊗ₘ K).map (appendPair X), agree X U z := by
  intro K
  have := pairStep_markov (n := n) X g b A hn J hr.1 hr.2 (U (J + 1))
  have : IsMarkovKernel K := by dsimp [K]; infer_instance
  apply (ae_map_iff (measurable_appendPair X).aemeasurable (measurable_agree X U)).2
  apply Measure.ae_compProd_of_ae_ae ((measurable_agree X U).preimage (measurable_appendPair X))
  filter_upwards [hμ] with z hz
  have hnew := pairStep_agree X g b A hn J hr.1 hr.2 (U (J + 1)) (lastPair X z)
  filter_upwards [hnew] with v hv
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · intro x hx
    change (Fin.snoc z.1 v.1 : X.LocHistory (J + 1) n) (Fin.last (J + 1)) x =
      (Fin.snoc z.2 v.2 : X.LocHistory (J + 1) n) (Fin.last (J + 1)) x
    simpa only [Fin.snoc_last] using hv x hx
  · intro x hx
    change (Fin.snoc z.1 v.1 : X.LocHistory (J + 1) n) k.castSucc x =
      (Fin.snoc z.2 v.2 : X.LocHistory (J + 1) n) k.castSucc x
    simpa only [Fin.snoc_castSucc] using hz k x hx

include hn in
/-- A Markov kernel of paired histories conditioned on both starting spins.
The designated unchanged sets must be closed under taking children. -/
theorem coupled_history (J : ℕ) (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (U : ∀ i, Finset (X.Grp i))
    (hU : ∀ i < J, ∀ Y ∈ U (i + 1), ∀ k ∈ (g i).block,
      (X.per i).siteOf (g i) (X.per (i + 1)) Y k ∈ U i) :
    ∃ κ : Kernel (QPair (n := n) X 0) (HPair (n := n) X J),
      IsMarkovKernel κ ∧ ∀ z, (∀ x ∈ U 0, z.1 x = z.2 x) →
        (κ z).map Prod.fst = forwardHist X g b z.1 ∧
        (κ z).map Prod.snd = forwardHist X g b z.2 ∧
        ∀ᵐ v ∂κ z, ∀ j : Fin (J + 1), ∀ x ∈ U j.val, v.1 j x = v.2 j x := by
  induction J with
  | zero =>
    let f (z : QPair (n := n) X 0) : HPair (n := n) X 0 :=
      (Fin.cases z.1 (fun i : Fin 0 => i.elim0), Fin.cases z.2 (fun i : Fin 0 => i.elim0))
    have hf : Measurable f := by
      apply Measurable.prodMk
      · apply Measurable.of_eval
        intro j
        have hj : j = 0 := Fin.ext (by omega)
        subst j
        exact measurable_fst
      · apply Measurable.of_eval
        intro j
        have hj : j = 0 := Fin.ext (by omega)
        subst j
        exact measurable_snd
    refine ⟨Kernel.deterministic f hf, inferInstance, fun z hz => ?_⟩
    rw [Kernel.deterministic_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Measure.map_dirac' measurable_fst, forwardHist_zero X g b A hn]
    · rw [Measure.map_dirac' measurable_snd, forwardHist_zero X g b A hn]
    · apply (ae_dirac_iff (measurable_agree X U)).2
      intro j
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      exact hz
  | succ J ih =>
    obtain ⟨κ, hκ, hprop⟩ := ih (fun i hi => hr i (by omega))
      (fun i hi => hU i (by omega))
    let K := (pairStep (n := n) X g b hn J (U (J + 1))).comap
      (lastPair X) (measurable_lastPair X)
    have := pairStep_markov (n := n) X g b A hn J (hr J (by omega)).1 (hr J (by omega)).2
      (U (J + 1))
    have : IsMarkovKernel K := by dsimp [K]; infer_instance
    let η := (κ ⊗ₖ Kernel.prodMkLeft _ K).map (appendPair X)
    have : IsMarkovKernel η :=
      Kernel.IsMarkovKernel.map _ (measurable_appendPair X)
    refine ⟨η, inferInstance, fun z hz => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hprop z hz
    have he : η z = ((κ z) ⊗ₘ K).map (appendPair X) := by
      rw [show η z = ((κ ⊗ₖ Kernel.prodMkLeft _ K).map (appendPair X)) z from rfl,
        Kernel.map_apply _ (measurable_appendPair X), Kernel.compProd_apply_eq_compProd_sectR]
      rfl
    rw [he]
    refine ⟨?_, ?_, append_agree X g b A hn (hr J (by omega)) U (κ z) h₃⟩
    · apply append_project X g b A hn hr (U (J + 1)) (κ z) z.1
        Prod.fst Prod.fst Prod.fst measurable_fst measurable_fst measurable_fst
        (fun _ => rfl) h₁
      exact ae_of_all _ fun v => pairStep_fst X g b A hn J
        (hr J (by omega)).1 (hr J (by omega)).2 _ _
    · apply append_project X g b A hn hr (U (J + 1)) (κ z) z.2
        Prod.snd Prod.snd Prod.snd measurable_snd measurable_snd measurable_snd
        (fun _ => rfl) h₂
      filter_upwards [h₃] with v hv
      apply pairStep_snd X g b A hn J (hr J (by omega)).1 (hr J (by omega)).2
      intro Y hY k hk
      exact hv (Fin.last J) _ (hU J (by omega) Y hY k hk)

end SigmaModel.LiftInitial
