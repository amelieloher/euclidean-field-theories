module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Proofs.Gap.CutJensen.Mixture
public import SigmaModel.Proofs.Gap.Annulus.Mass
public import SigmaModel.Proofs.Gap.GoodRing.Disintegrate
public import SigmaModel.Proofs.Gap.ConditionalDensity.Proof
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal

/-!
# GapCutJensen

Entropy of a factorised cut, P2:L5869–5885.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapCutJensen

open Gap

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

private def observe (A U : v.Sites) (z : v.Array) : (A → X) × (U → X) :=
  (A.restrict z, U.restrict z)

private theorem measurable_observe (A U : v.Sites) : Measurable (observe A U : v.Array → _) :=
  (Finset.measurable_restrict A).prodMk (Finset.measurable_restrict U)

private def fill (A U : v.Sites) (q : v.Array) (p : (A → X) × (U → X)) : v.Array :=
  fun i => if hA : i ∈ A then p.1 ⟨i, hA⟩ else if hU : i ∈ U then p.2 ⟨i, hU⟩ else q i

private theorem measurable_fill (A U : v.Sites) (q : v.Array) : Measurable (fill A U q) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hA : i ∈ A
  · simp only [fill, dite_eq_left hA]
    exact (measurable_pi_apply (X := fun _ : A => X) ⟨i, hA⟩).comp measurable_fst
  by_cases hU : i ∈ U
  · simp only [fill, dite_eq_right hA, dite_eq_left hU]
    exact (measurable_pi_apply (X := fun _ : U => X) ⟨i, hU⟩).comp measurable_snd
  · simp only [fill, dite_eq_right hA, dite_eq_right hU]
    exact measurable_const

private theorem observe_patch {A U : v.Sites} (hAU : Disjoint A U) (y w : v.Array) :
    observe A U (probPatch A y w) = (A.restrict y, U.restrict w) := by
  ext i
  · simp [observe, Finset.restrict, probPatch, i.property]
  · simp [observe, Finset.restrict, probPatch, Finset.disjoint_right.mp hAU i.property]

private theorem fill_observe {A U : v.Sites} (hAU : Disjoint A U) (q z : v.Array) :
    ∀ i ∈ A ∪ U, fill A U q (observe A U z) i = z i := by
  intro i hi
  rcases Finset.mem_union.mp hi with hiA | hiU
  · simp [fill, observe, hiA]
  · simp [fill, observe, hiU, Finset.disjoint_right.mp hAU hiU]

private theorem conditionalDensity_congr {A U : v.Sites} {z z' : v.Array}
    (h : ∀ i ∈ A ∪ U, z i = z' i) :
    v.conditionalDensity A U z = v.conditionalDensity A U z' := by
  unfold VertexLaw.conditionalDensity
  rw [GapAnnulus.mass_congr v h,
    GapAnnulus.mass_congr v (fun i hi => h i (Finset.mem_union_right A hi))]

private theorem measurable_conditionalDensity (A U : v.Sites) :
    Measurable (v.conditionalDensity A U) :=
  (GapAnnulus.measurable_mass v _).div (GapAnnulus.measurable_mass v _)

private theorem joint_density (h : v.increments C c) {A U P : v.Sites}
    (hAU : Disjoint A U) (hPU : P ⊆ U) (q q₀ : v.Array) :
    (v.given P q).map (observe A U) =
      ((Measure.pi fun _ : A => v.base).prod (marginal (v.given P q) U)).withDensity
        (fun p => ENNReal.ofReal (v.conditionalDensity A U (fill A U q₀ p))) := by
  let μ := v.given P q
  have : IsProbabilityMeasure μ := GapGoodRing.isProbabilityMeasure_given h P q
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable (fun z => f (observe A U z)) := hf.comp (measurable_observe A U)
  rw [lintegral_map hf (measurable_observe A U),
    GapGoodRing.lintegral_given_eq_condE h hAU hPU q hf' ?_]
  · let k (p : (A → X) × (U → X)) := ENNReal.ofReal (v.conditionalDensity A U (fill A U q₀ p))
    have hk : Measurable k :=
      ((measurable_conditionalDensity A U).comp (measurable_fill A U q₀)).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hk hf]
    change _ = ∫⁻ p, k p * f p ∂(Measure.pi fun _ : A => v.base).prod (μ.map U.restrict)
    have htest : Measurable (fun p => k p * f p) := hk.mul hf
    rw [← GapAnnulus.map_restrict_base v A,
      Measure.map_prod_map _ _ (Finset.measurable_restrict A) (Finset.measurable_restrict U),
      lintegral_map htest
        ((Finset.measurable_restrict A).prodMap (Finset.measurable_restrict U))]
    have hm : Measurable (fun p : v.Array × v.Array =>
        k (A.restrict p.1, U.restrict p.2) * f (A.restrict p.1, U.restrict p.2)) :=
      (hk.mul hf).comp ((Finset.measurable_restrict A).prodMap (Finset.measurable_restrict U))
    simp only [Prod.map]
    rw [lintegral_prod_symm _ hm.aemeasurable]
    refine lintegral_congr fun w => lintegral_congr fun y => ?_
    have hobs := observe_patch hAU y w
    rw [← GapGoodRing.ofReal_conditionalDensity h, ← hobs, mul_comm]
    unfold k
    rw [conditionalDensity_congr (fill_observe hAU q₀ (probPatch A y w))]
  · intro z z' hz
    congr 1
    exact Prod.ext (funext fun i => hz i (Finset.mem_union_left U i.property))
      (funext fun i => hz i (Finset.mem_union_right A i.property))

private theorem map_probability {D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
    (μ : Measure D) [IsProbabilityMeasure μ] {f : D → E} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

private theorem marginal_probability (μ : Measure v.Array) [IsProbabilityMeasure μ] (A : v.Sites) :
    IsProbabilityMeasure (marginal μ A) :=
  map_probability μ (Finset.measurable_restrict A)

private theorem fst_observe (μ : Measure v.Array) (A U : v.Sites) :
    (μ.map (observe A U)).map Prod.fst = marginal μ A :=
  Measure.map_map measurable_fst (measurable_observe A U)

private theorem cut_jensen (hC : 0 < C) (hc : 0 < c) (h : v.increments C c)
    {A U P P' : v.Sites} (hAU : Disjoint A U) (hPU : P ⊆ U) (hP'U : P' ⊆ U)
    (q q' : v.Array) :
    entropy (marginal (v.given P q) A) (marginal (v.given P' q') A) ≤
      ENNReal.ofReal
        ((∫ p, Real.log (v.conditionalDensity A U (fill A U q p))
            ∂(v.given P q).map (observe A U)) -
         ∫ p, Real.log (v.conditionalDensity A U (fill A U q p))
            ∂(marginal (v.given P q) A).prod (marginal (v.given P' q') U)) := by
  let μ := v.given P q
  let ν := v.given P' q'
  have : IsProbabilityMeasure μ := GapGoodRing.isProbabilityMeasure_given h P q
  have : IsProbabilityMeasure ν := GapGoodRing.isProbabilityMeasure_given h P' q'
  have := marginal_probability μ U
  have := marginal_probability ν U
  have := map_probability μ (measurable_observe A U)
  have := map_probability ν (measurable_observe A U)
  let k (p : (A → X) × (U → X)) := v.conditionalDensity A U (fill A U q p)
  have hk : Measurable k := (measurable_conditionalDensity A U).comp (measurable_fill A U q)
  obtain ⟨_, hd, hp, _⟩ := ((GapConditionalDensity.proof X v C c hC hc h).2.2 A U hAU).2 q
  have hb p : Real.exp (- (C * A.card)) ≤ k p ∧ k p ≤ Real.exp (C * A.card) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hd (fill A U q p))
    exact ⟨(Real.le_log_iff_exp_le (hp _)).mp hl, (Real.log_le_iff_le_exp (hp _)).mp hu⟩
  have hj := klDiv_fst_le_log_density (Measure.pi fun _ : A => v.base)
    (marginal μ U) (marginal ν U) (μ.map (observe A U)) (ν.map (observe A U))
    hk (Real.exp_pos _) hb (joint_density h hAU hPU q q) (joint_density h hAU hP'U q' q)
  change klDiv (marginal μ A) (marginal ν A) ≤
    ENNReal.ofReal ((∫ p, Real.log (k p) ∂μ.map (observe A U)) -
      ∫ p, Real.log (k p) ∂(marginal μ A).prod (marginal ν U))
  rw [fst_observe, fst_observe] at hj
  exact hj

private def restrictAlong {S T : v.Sites} (h : S ⊆ T) (z : T → X) (i : S) : X :=
  z ⟨i, h i.property⟩

private theorem measurable_restrictAlong {S T : v.Sites} (h : S ⊆ T) :
    Measurable (restrictAlong h : (T → X) → (S → X)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private theorem map_marginal (μ : Measure v.Array) {S T : v.Sites} (h : S ⊆ T) :
    (marginal μ T).map (restrictAlong h) = marginal μ S :=
  Measure.map_map (measurable_restrictAlong h) (Finset.measurable_restrict T)

private theorem tv_marginal_le (μ ν : Measure v.Array) {S T : v.Sites} (h : S ⊆ T) :
    Bg.tv (marginal μ S) (marginal ν S) ≤ Bg.tv (marginal μ T) (marginal ν T) := by
  rw [← map_marginal μ h, ← map_marginal ν h]
  exact Bg.TotalVariation.map _ _ (measurable_restrictAlong h)

private theorem tv_observe_le (μ ν : Measure v.Array) (S T : v.Sites) :
    Bg.tv (μ.map (observe S T)) (ν.map (observe S T)) ≤
      Bg.tv (marginal μ (S ∪ T)) (marginal ν (S ∪ T)) := by
  let f (z : (S ∪ T : v.Sites) → X) :=
    (restrictAlong Finset.subset_union_left z, restrictAlong Finset.subset_union_right z)
  have hf : Measurable f :=
    (measurable_restrictAlong _).prodMk (measurable_restrictAlong _)
  have hm (η : Measure v.Array) : (marginal η (S ∪ T)).map f = η.map (observe S T) :=
    Measure.map_map hf (Finset.measurable_restrict (S ∪ T))
  rw [← hm μ, ← hm ν]
  exact Bg.TotalVariation.map _ _ hf

private theorem tv_ne_top {D : Type*} [MeasurableSpace D] (μ ν : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Bg.tv μ ν ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  exact Bg.TotalVariation.le_iff_event.mpr fun _ _ =>
    ⟨prob_le_one.trans (by simp), prob_le_one.trans (by simp)⟩

private theorem piece_tv (μ ν ρ : Measure v.Array)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (S T : v.Sites) :
    Bg.tv (μ.map (observe S T)) ((marginal μ S).prod (marginal ν T)) ≤
      ENNReal.ofReal (2 * (Bg.tv (marginal μ (S ∪ T)) (marginal ρ (S ∪ T))).toReal +
        (Bg.tv (marginal ν (S ∪ T)) (marginal ρ (S ∪ T))).toReal + (jointTV ρ S T).toReal) := by
  have := marginal_probability μ S
  have := marginal_probability ν T
  have := marginal_probability ρ S
  have := marginal_probability ρ T
  have := marginal_probability μ (S ∪ T)
  have := marginal_probability ν (S ∪ T)
  have := marginal_probability ρ (S ∪ T)
  have := map_probability ρ (measurable_observe S T)
  let a := Bg.tv (marginal μ (S ∪ T)) (marginal ρ (S ∪ T))
  let b := Bg.tv (marginal ν (S ∪ T)) (marginal ρ (S ∪ T))
  let j := jointTV ρ S T
  have ha : a ≠ ∞ := tv_ne_top _ _
  have hb : b ≠ ∞ := tv_ne_top _ _
  have hj : j ≠ ∞ := tv_ne_top (ρ.map (observe S T)) ((marginal ρ S).prod (marginal ρ T))
  have hs := tv_marginal_le μ ρ (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have ht := tv_marginal_le ν ρ (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have hprod := (Bg.TotalVariation.prod (marginal μ S) (marginal ρ S)
    (marginal ν T) (marginal ρ T)).trans (add_le_add hs ht)
  have hchain : Bg.tv (μ.map (observe S T)) ((marginal μ S).prod (marginal ν T)) ≤
      a + (j + (a + b)) :=
    (Bg.TotalVariation.triangle _ (ρ.map (observe S T)) _).trans <|
      add_le_add (tv_observe_le μ ρ S T) <|
        (Bg.TotalVariation.triangle _ ((marginal ρ S).prod (marginal ρ T)) _).trans <|
          add_le_add le_rfl ((Bg.TotalVariation.symm _ _).le.trans hprod)
  change _ ≤ ENNReal.ofReal (2 * a.toReal + b.toReal + j.toReal)
  apply hchain.trans_eq
  rw [two_mul, ENNReal.ofReal_add (add_nonneg (add_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
    ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb, ENNReal.ofReal_toReal hj]
  ac_rfl

private theorem piece_integral_le (μ ν ρ : Measure v.Array)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {S T A U : v.Sites} (hAU : Disjoint A U) (hST : Disjoint S T)
    (hS : S ⊆ A) (hT : T ⊆ U) (q : v.Array) {M : ℝ}
    (hM : ∀ z, |Real.log (v.conditionalDensity S T z)| ≤ M) :
    ((∫ p, Real.log (v.conditionalDensity S T (fill A U q p)) ∂μ.map (observe A U)) -
      ∫ p, Real.log (v.conditionalDensity S T (fill A U q p))
        ∂(marginal μ A).prod (marginal ν U)) ≤
      2 * M * (2 * (Bg.tv (marginal μ (S ∪ T)) (marginal ρ (S ∪ T))).toReal +
        (Bg.tv (marginal ν (S ∪ T)) (marginal ρ (S ∪ T))).toReal + (jointTV ρ S T).toReal) := by
  let f := Prod.map (restrictAlong hS) (restrictAlong hT)
  have hf : Measurable f :=
    (measurable_restrictAlong hS).prodMap (measurable_restrictAlong hT)
  let g (p : (S → X) × (T → X)) := Real.log (v.conditionalDensity S T (fill S T q p))
  have hg : Measurable g :=
    ((measurable_conditionalDensity S T).comp (measurable_fill S T q)).log
  have he (p : (A → X) × (U → X)) :
      Real.log (v.conditionalDensity S T (fill A U q p)) = g (f p) := by
    unfold g
    congr 1
    refine conditionalDensity_congr fun i hi => ?_
    rcases Finset.mem_union.mp hi with hiS | hiT
    · simp [fill, f, restrictAlong, hiS, hS hiS]
    · simp [fill, f, restrictAlong, hiT, hT hiT, Finset.disjoint_right.mp hAU (hT hiT),
        Finset.disjoint_right.mp hST hiT]
  let μ₁ := μ.map (observe S T)
  let μ₂ := (marginal μ S).prod (marginal ν T)
  have : IsProbabilityMeasure μ₁ := map_probability μ (measurable_observe S T)
  have := marginal_probability μ S
  have := marginal_probability ν T
  have := marginal_probability μ A
  have := marginal_probability ν U
  have : IsProbabilityMeasure μ₂ := inferInstanceAs
    (IsProbabilityMeasure ((marginal μ S).prod (marginal ν T)))
  have hm₁ : (μ.map (observe A U)).map f = μ₁ :=
    Measure.map_map hf (measurable_observe A U)
  have hm₂ : ((marginal μ A).prod (marginal ν U)).map f = μ₂ := by
    rw [show f = Prod.map (restrictAlong hS) (restrictAlong hT) from rfl,
      ← Measure.map_prod_map _ _ (measurable_restrictAlong hS) (measurable_restrictAlong hT),
      map_marginal μ hS, map_marginal ν hT]
  simp_rw [he]
  rw [← integral_map hf.aemeasurable hg.aestronglyMeasurable, hm₁,
    ← integral_map hf.aemeasurable hg.aestronglyMeasurable, hm₂]
  let δ := 2 * (Bg.tv (marginal μ (S ∪ T)) (marginal ρ (S ∪ T))).toReal +
    (Bg.tv (marginal ν (S ∪ T)) (marginal ρ (S ∪ T))).toReal + (jointTV ρ S T).toReal
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have htv := (Bg.TotalVariationReal.proof _ ⟨μ₁, inferInstance⟩ ⟨μ₂, inferInstance⟩ δ hδ).2
    (piece_tv μ ν ρ S T) ℝ g M hg.stronglyMeasurable fun p => by
      simpa only [Real.norm_eq_abs] using hM (fill S T q p)
  exact (le_abs_self _).trans htv

private theorem corner_integral_eq (μ ν : Measure v.Array) [IsProbabilityMeasure ν]
    {V A U : v.Sites} (hV : V ⊆ A) (q : v.Array) :
    (∫ p, Real.log (v.density V (fill A U q p)) ∂μ.map (observe A U)) =
      ∫ p, Real.log (v.density V (fill A U q p)) ∂(marginal μ A).prod (marginal ν U) := by
  let g (x : A → X) := Real.log (v.density V (fill A U q (x, U.restrict q)))
  have hd : Measurable (v.density V) :=
    (GapAnnulus.measurable_mass v V).div (GapAnnulus.measurable_mass v ∅)
  have hg : Measurable g :=
    (hd.comp ((measurable_fill A U q).comp
      (measurable_prodMk_right (y := U.restrict q)))).log
  have he (p : (A → X) × (U → X)) : Real.log (v.density V (fill A U q p)) = g p.1 := by
    unfold g VertexLaw.density
    have hnum := GapAnnulus.mass_congr v (S := V)
      (x := fill A U q p) (y := fill A U q (p.1, U.restrict q))
      (fun i hi => by simp [fill, hV hi])
    have hden := GapAnnulus.mass_congr v (S := ∅)
      (x := fill A U q p) (y := fill A U q (p.1, U.restrict q))
      (fun i hi => (Finset.notMem_empty i hi).elim)
    rw [hnum, hden]
  have := marginal_probability ν U
  simp_rw [he]
  rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, fst_observe,
    ← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, Measure.map_fst_prod]
  simp

private theorem integral_sub_le_two_mul {D : Type*} [MeasurableSpace D] (μ ν : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : D → ℝ} {M : ℝ} (hf : ∀ d, |f d| ≤ M) :
    ((∫ d, f d ∂μ) - ∫ d, f d ∂ν) ≤ 2 * M := by
  have hm := norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ fun d => (Real.norm_eq_abs (f d)).symm ▸ hf d)
  have hn := norm_integral_le_of_norm_le_const (μ := ν)
    (ae_of_all _ fun d => (Real.norm_eq_abs (f d)).symm ▸ hf d)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hm hn
  linarith [(le_abs_self _).trans hm, (neg_le_abs _).trans hn]

private theorem integral_cut_difference {m : ℕ} (Y U₀ : Fin m → v.Sites)
    {A U V : v.Sites} (hAU : Disjoint A U) (hVA : V ⊆ A)
    (hY : ∀ i, Y i ⊆ A) (hU : ∀ i, U₀ i ⊆ U)
    (μ ν ρ : Measure v.Array)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (q : v.Array) {err : ℝ}
    (hfac : ∀ z : v.Array, |Real.log (v.conditionalDensity A U z /
      (v.density V z * ∏ i, v.conditionalDensity (Y i) (U₀ i) z))| ≤ err)
    (hmass : ∀ S z, 0 < v.mass S z)
    (hbound : ∀ S T : v.Sites, Disjoint S T →
      ∀ z, |Real.log (v.conditionalDensity S T z)| ≤ C * S.card) :
    ((∫ p, Real.log (v.conditionalDensity A U (fill A U q p)) ∂μ.map (observe A U)) -
      ∫ p, Real.log (v.conditionalDensity A U (fill A U q p))
        ∂(marginal μ A).prod (marginal ν U)) ≤
      2 * err + ∑ i, 2 * C * (Y i).card *
        (2 * (Bg.tv (marginal μ (Y i ∪ U₀ i)) (marginal ρ (Y i ∪ U₀ i))).toReal +
          (Bg.tv (marginal ν (Y i ∪ U₀ i)) (marginal ρ (Y i ∪ U₀ i))).toReal +
          (jointTV ρ (Y i) (U₀ i)).toReal) := by
  let z := fill A U q
  let F p := Real.log (v.conditionalDensity A U (z p))
  let G p := Real.log (v.density V (z p))
  let L (i : Fin m) p := Real.log (v.conditionalDensity (Y i) (U₀ i) (z p))
  let R p := F p - (G p + ∑ i, L i p)
  let π := μ.map (observe A U)
  let κ := (marginal μ A).prod (marginal ν U)
  have : IsProbabilityMeasure π := map_probability μ (measurable_observe A U)
  have := marginal_probability μ A
  have := marginal_probability ν U
  have : IsProbabilityMeasure κ :=
    inferInstanceAs (IsProbabilityMeasure ((marginal μ A).prod (marginal ν U)))
  have hdis i : Disjoint (Y i) (U₀ i) := (hAU.mono_left (hY i)).mono_right (hU i)
  have hpos S T x : 0 < v.conditionalDensity S T x := div_pos (hmass _ _) (hmass _ _)
  have hR p : |R p| ≤ err := by
    have hd : 0 < v.density V (z p) := div_pos (hmass _ _) (hmass _ _)
    have hp : 0 < ∏ i, v.conditionalDensity (Y i) (U₀ i) (z p) :=
      Finset.prod_pos fun i _ => hpos (Y i) (U₀ i) (z p)
    have he := hfac (z p)
    rwa [Real.log_div (hpos A U (z p)).ne' (mul_pos hd hp).ne',
      Real.log_mul hd.ne' hp.ne', Real.log_prod (fun i _ => (hpos (Y i) (U₀ i) (z p)).ne')] at he
  have hmF : Measurable F :=
    ((measurable_conditionalDensity A U).comp (measurable_fill A U q)).log
  have hmG : Measurable G := (((GapAnnulus.measurable_mass v V).div
    (GapAnnulus.measurable_mass v ∅)).comp (measurable_fill A U q)).log
  have hmL i : Measurable (L i) :=
    ((measurable_conditionalDensity (Y i) (U₀ i)).comp (measurable_fill A U q)).log
  have hmR : Measurable R := hmF.sub (hmG.add (Finset.measurable_sum _ fun i _ => hmL i))
  have hrewrite (η : Measure ((A → X) × (U → X))) [IsProbabilityMeasure η] :
      (∫ p, F p ∂η) = (∫ p, R p ∂η) + ((∫ p, G p ∂η) + ∑ i, ∫ p, L i p ∂η) := by
    have hG : Integrable G η := EntropyKL.integrable_bounded η hmG fun p => by
      simpa only [G, VertexLaw.density, VertexLaw.conditionalDensity, Finset.union_empty] using
        hbound V ∅ (Finset.disjoint_empty_right V) (z p)
    have hL i : Integrable (L i) η :=
      EntropyKL.integrable_bounded η (hmL i) fun p => hbound _ _ (hdis i) (z p)
    have hsum := integrable_finsetSum (μ := η) Finset.univ (fun i _ => hL i)
    have hF p : F p = R p + (G p + ∑ i, L i p) := (sub_add_cancel _ _).symm
    simp_rw [hF]
    have hGS : Integrable (fun p => G p + ∑ i, L i p) η := hG.add hsum
    rw [integral_add (EntropyKL.integrable_bounded η hmR hR) hGS,
      integral_add hG hsum, integral_finsetSum _ fun i _ => hL i]
  have hg : (∫ p, G p ∂π) = ∫ p, G p ∂κ := corner_integral_eq μ ν hVA q
  change (∫ p, F p ∂π) - (∫ p, F p ∂κ) ≤ _
  rw [hrewrite π, hrewrite κ, hg]
  have he :
      ((∫ p, R p ∂π) + ((∫ p, G p ∂κ) + ∑ i, ∫ p, L i p ∂π)) -
        ((∫ p, R p ∂κ) + ((∫ p, G p ∂κ) + ∑ i, ∫ p, L i p ∂κ)) =
      ((∫ p, R p ∂π) - ∫ p, R p ∂κ) + ∑ i, ((∫ p, L i p ∂π) - ∫ p, L i p ∂κ) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  refine add_le_add (integral_sub_le_two_mul π κ hR) (Finset.sum_le_sum fun i _ => ?_)
  rw [show 2 * C * ((Y i).card : ℝ) = 2 * (C * (Y i).card) by rw [mul_assoc]]
  exact piece_integral_le μ ν ρ hAU (hdis i) (hY i) (hU i) q (hbound _ _ (hdis i))

end SigmaModel.GapCutJensen

namespace SigmaModel

open Gap GapCutJensen

theorem GapCutJensen.proof : GapCutJensen.Stmt := by
  intro X _ _ v C c hC hc hinc m Y U₀ V U A hAU hpieces _ err hfac P P' hPU hP'U q q' e
  obtain ⟨hmass, hlaw, hconditional⟩ := GapConditionalDensity.proof X v C c hC hc hinc
  have := GapGoodRing.isProbabilityMeasure_given hinc P q
  have := GapGoodRing.isProbabilityMeasure_given hinc P' q'
  have hY (i : Fin m) : Y i ⊆ A := by
    intro x hx
    exact Finset.mem_union_right V (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  refine (cut_jensen hC hc hinc hAU hPU hP'U q q').trans (ENNReal.ofReal_le_ofReal ?_)
  exact integral_cut_difference Y U₀ hAU Finset.subset_union_left hY
    (fun i => (hpieces i).1) (v.given P q) (v.given P' q') v.law q hfac
    (fun S => (hmass S).2) (fun S T hST => ((hconditional S T hST).2 q).2.1)

end SigmaModel
