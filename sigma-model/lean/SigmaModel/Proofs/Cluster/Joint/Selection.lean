module

public import SigmaModel.Proofs.Cluster.Joint.Shift
public import SigmaModel.Proofs.Cluster.Grid.LabelAction
public import SigmaModel.Proofs.Cluster.Grid.LogWeightMeasurable
public import SigmaModel.Proofs.Cluster.Selection.SelectionMeasurable
public import SigmaModel.Proofs.Cluster.Selection.SelectionWeight
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# ScreenJointSelection
The density change at L6151 and the selection slices at L6169–L6175.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

-- The full-volume change of index follows the proof in Bg/Laws/Tower/Tower.lean.
private theorem joint_update_univ {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (η : Config (Site t w) n) :
    Bg.condUpdate β Finset.univ η = torusLaw β t w n := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let e := Equiv.subtypeUnivEquiv (fun x : Site t w => Finset.mem_univ x)
  let E := MeasurableEquiv.piCongrLeft (fun _ => Sph n) e
  have hE : MeasurePreserving E (productUnif (Finset.univ : Finset (Site t w)) n)
      (productUnif (Site t w) n) := measurePreserving_piCongrLeft (fun _ => sphUnif n) e
  have he : (fun q => glue Finset.univ q η) = ⇑E := by
    funext q x
    rw [glue_of_mem _ _ (Finset.mem_univ x)]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
      e q ⟨x, Finset.mem_univ x⟩).symm
  let F (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hw : Measurable F := by
    have hc : Continuous (torusEnergy (n := n) (t := t) (w := w) β) := continuous_energyOn β _
    exact (Real.continuous_exp.comp hc.neg).measurable.ennreal_ofReal
  unfold Bg.condUpdate condLaw torusLaw
  have hfun : (fun q => ENNReal.ofReal (Real.exp (-energyOn β Finset.univ
      (glue Finset.univ q η)))) = F ∘ E := by
    rw [← he]
    rfl
  rw [hfun, he, Bg.LawTower.normalize_map _ hE.measurable]
  exact congrArg normalize (Bg.LawTower.map_withDensity_comp hE hw)

private theorem joint_restrict_measurable {n t w : ℕ} (G : Finset (Site t w)) :
    Measurable (G.restrict : Config (Site t w) n → Config G n) :=
  Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)

private theorem joint_grid_map {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (G : Finset (Site t w)) (η : Config (Site t w) n) :
    (torusLaw β t w n).map G.restrict = (productUnif G n).withDensity
      (fun σ => ENNReal.ofReal (screenGridDensity β Finset.univ G η σ)) := by
  rw [← joint_update_univ β η, Bg.condUpdate,
    Measure.map_map (joint_restrict_measurable G) (continuous_glue _ _).measurable]
  exact ((ScreenGridMarginal.proof n t w hn β Finset.univ G
    (Finset.subset_univ G)).2 η).2.2

private theorem joint_rotated_grid_map {n a b t w S : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w) (G : Finset (Site t w))
    (η : Config (Site t w) n) (g : ScreenLabels (Site a b)) :
    let base := screenRotate hn o S G g true ∘ G.restrict
    let d := fun σ => screenGridDensity β Finset.univ G η (screenRotate hn o S G g false σ)
    (torusLaw β t w n).map base = (productUnif G n).withDensity (ENNReal.ofReal ∘ d) := by
  intro base d
  obtain ⟨hp, _, hinv⟩ := ScreenLabelAction.proof.2 n a b t w S hn o G g
  let density (p : Config (Site t w) n × Config G n) :=
    screenGridDensity β Finset.univ G p.1 p.2
  have hm : Measurable density :=
    (ScreenGridMarginal.proof n t w hn β Finset.univ G (Finset.subset_univ G)).1
  have hpair : Measurable (fun σ : Config G n => (η, screenRotate hn o S G g false σ)) :=
    measurable_const.prodMk (hp false).measurable
  have hd : Measurable d := by
    simpa only [Function.comp_def, density, d] using hm.comp hpair
  change (torusLaw β t w n).map (screenRotate hn o S G g true ∘ G.restrict) = _
  rw [← Measure.map_map (hp true).measurable (joint_restrict_measurable G),
    joint_grid_map hn β G η]
  have hcomp : (fun σ => ENNReal.ofReal (screenGridDensity β Finset.univ G η σ)) =
      (ENNReal.ofReal ∘ d) ∘ screenRotate hn o S G g true := by
    funext σ
    change ENNReal.ofReal (screenGridDensity β Finset.univ G η σ) =
      ENNReal.ofReal (screenGridDensity β Finset.univ G η
        (screenRotate hn o S G g false (screenRotate hn o S G g true σ)))
    rw [hinv σ]
  calc
    _ = ((productUnif G n).withDensity
        ((ENNReal.ofReal ∘ d) ∘ screenRotate hn o S G g true)).map
          (screenRotate hn o S G g true) :=
      congrArg (fun D => ((productUnif G n).withDensity D).map
        (screenRotate hn o S G g true)) hcomp
    _ = _ := Bg.LawTower.map_withDensity_comp (hp true) hd.ennreal_ofReal

private theorem joint_integrable_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM x)

private theorem joint_integrate_uniforms {X Y U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (μ : Measure X) (ν : Measure U) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {base : X → Y} (hb : Measurable base) {E : Set (Y × U)} (hE : MeasurableSet E)
    {A : Set Y} (hA : MeasurableSet A) {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    let B := {p : X × U | base p.1 ∈ A ∧ (base p.1, p.2) ∈ E}
    let p := fun y => (ν (Prod.mk y ⁻¹' E)).toReal
    MeasurableSet B ∧ Measurable p ∧ (∀ y, |p y| ≤ 1) ∧
      (∫ z, B.indicator (fun z => f z.1) z ∂(μ.prod ν)) =
        ∫ x, A.indicator p (base x) * f x ∂μ := by
  classical
  intro B p
  have hB : MeasurableSet B :=
    (hA.preimage (hb.comp measurable_fst)).inter
      (hE.preimage ((hb.comp measurable_fst).prodMk measurable_snd))
  have hp : Measurable p := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hp1 (y : Y) : |p y| ≤ 1 := by
    change |(ν (Prod.mk y ⁻¹' E)).toReal| ≤ 1
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : ν (Prod.mk y ⁻¹' E) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  refine ⟨hB, hp, hp1, ?_⟩
  have hfi : Integrable (fun z : X × U => f z.1) (μ.prod ν) :=
    joint_integrable_bounded (hf.comp measurable_fst) (fun z => hM z.1)
  rw [integral_prod _ (hfi.indicator hB)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hsec : MeasurableSet (Prod.mk (base x) ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  by_cases hx : base x ∈ A
  · have heq (u : U) : B.indicator (fun z => f z.1) (x, u) =
        (Prod.mk (base x) ⁻¹' E).indicator (fun _ => f x) u := by
      simp [B, hx, Set.indicator_apply]
    simp only [heq, integral_indicator_const (f x) hsec, Set.indicator_of_mem hx]
    rfl
  · have heq (u : U) : B.indicator (fun z => f z.1) (x, u) = 0 := by
      simp [B, hx]
    simp [heq, Set.indicator_of_notMem hx]

private theorem joint_update_exterior {n t w : ℕ} (β : ℝ)
    (I : Finset (Site t w)) (q r : Config (Site t w) n) (h : Set.EqOn q r (Iᶜ : Set _)) :
    Bg.condUpdate β I q = Bg.condUpdate β I r := by
  have hg (z : Config I n) : glue I z q = glue I z r := by
    funext x
    by_cases hx : x ∈ I
    · simp [glue, hx]
    · simp [glue, hx, h hx]
  simp only [Bg.condUpdate, condLaw, hg]

private theorem joint_restrict_glue_compl {n t w : ℕ} [NeZero t] [NeZero w]
    (G : Finset (Site t w)) (q : Config (Site t w) n)
    (z : Config (Finset.univ \ G : Finset (Site t w)) n) :
    G.restrict (glue (Finset.univ \ G) z q) = G.restrict q := by
  funext x
  exact glue_of_notMem _ _ (by simp [x.property])

private theorem joint_fiber_at_base {n a b t w S : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
    (g : ScreenLabels (Site a b)) (q : Config (Site t w) n) :
    let G := screenGrid o S Finset.univ
    let base := screenRotate hn o S G g true ∘ G.restrict
    screenSpinFiber hn β o S η (base q) g =
      Bg.condUpdate β (Finset.univ \ G) q := by
  intro G base
  have hinv := (ScreenLabelAction.proof.2 n a b t w S hn o G g).2.2
  change Bg.condUpdate β (Finset.univ \ G)
    (glue G (screenRotate hn o S G g false
      (screenRotate hn o S G g true (G.restrict q))) η) = _
  rw [hinv (G.restrict q)]
  apply joint_update_exterior
  intro x hx
  have hxG : x ∈ G := by simpa using hx
  rw [glue_of_mem _ _ hxG]
  rfl

private theorem joint_integrate_update {n t w : ℕ} [NeZero t] [NeZero w]
    {μ : Measure (Config (Site t w) n)} {β : ℝ} (G : Finset (Site t w))
    {K : Kernel (Config (Site t w) n) (Config (Site t w) n)}
    (hK : ∀ q, K q = Bg.condUpdate β (Finset.univ \ G) q)
    (hμ : μ.bind (Bg.condUpdate β (Finset.univ \ G)) = μ)
    (b : Config G n → ℝ) (f : Config (Site t w) n → ℝ)
    (hfi : Integrable (fun q => b (G.restrict q) * f q) μ) :
    (∫ q, b (G.restrict q) * f q ∂μ) =
      ∫ q, b (G.restrict q) * (∫ r, f r ∂K q) ∂μ := by
  have hcomp : K ∘ₘ μ = μ := by
    change μ.bind (fun q => K q) = μ
    simpa only [hK] using hμ
  have hconst : Integrable (fun q => b (G.restrict q) * f q)
      ((K ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hcomp]
  have hform : (∫ q, b (G.restrict q) * f q ∂μ) =
      ∫ q, ∫ r, b (G.restrict r) * f r ∂K q ∂μ := by
    simpa only [← Measure.comp_eq_comp_const_apply, hcomp, Kernel.const_apply] using
      Kernel.integral_comp hconst
  rw [hform]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hglue : ∀ᵐ r ∂K q, G.restrict r = G.restrict q := by
    rw [hK, Bg.condUpdate]
    refine (ae_map_iff (continuous_glue _ q).measurable.aemeasurable ?_).2 ?_
    · exact measurableSet_eq_fun (joint_restrict_measurable G) measurable_const
    · exact Filter.Eventually.of_forall (joint_restrict_glue_compl G q)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (hglue.mono fun r hr => by simp only [hr])

private theorem joint_density_integral {Y : Type*} [MeasurableSpace Y]
    (ρ : Measure Y) {d p H : Y → ℝ} (hd : Measurable d) (hd0 : ∀ y, 0 ≤ d y)
    {A : Set Y} (hA : MeasurableSet A)
    (hB : Integrable (fun y => p y * H y) (ρ.withDensity (ENNReal.ofReal ∘ d))) :
    Integrable (fun y => d y * (p y * H y)) ρ ∧
      (∫ y, A.indicator p y * H y ∂ρ.withDensity (ENNReal.ofReal ∘ d)) =
        ∫ y in A, d y * (p y * H y) ∂ρ := by
  classical
  have hfin : ∀ᵐ y ∂ρ, (ENNReal.ofReal ∘ d) y < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hdm : Measurable (ENNReal.ofReal ∘ d) := hd.ennreal_ofReal
  have hreal (y : Y) : ((ENNReal.ofReal ∘ d) y).toReal = d y := ENNReal.toReal_ofReal (hd0 y)
  refine ⟨?_, ?_⟩
  · have hi := (integrable_withDensity_iff_integrable_smul' hdm hfin).1 hB
    simpa only [hreal, smul_eq_mul] using hi
  · refine (integral_withDensity_eq_integral_toReal_smul (f := ENNReal.ofReal ∘ d)
      hdm hfin (fun y => A.indicator p y * H y)).trans ?_
    rw [← integral_indicator hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ A <;> simp [hd0 y, hy]

private theorem joint_fiber_test {n a b t w S : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
    (g : ScreenLabels (Site a b)) {f : Config (Site t w) n → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ q, |f q| ≤ M) :
    let H := fun σ => ∫ q, f q ∂screenSpinFiber hn β o S η σ g
    Measurable H ∧ ∀ σ, |H σ| ≤ M := by
  intro H
  let G := screenGrid o S Finset.univ
  obtain ⟨K, hK, hKe⟩ := Bg.CondUpdateKernel.proof n t w (by omega) β (Finset.univ \ G)
  let R := screenRotate hn o S G g false
  have hR : Measurable R := ((ScreenLabelAction.proof.2 n a b t w S hn o G g).1 false).measurable
  let input : Config G n → Config (Site t w) n := fun σ => glue G (R σ) η
  have hi : Measurable input := (continuous_glue G η).measurable.comp hR
  have hH (σ : Config G n) : H σ = ∫ q, f q ∂K (input σ) := by
    simp only [H, screenSpinFiber, hKe, input, G, R]
  constructor
  · have hk : Measurable (fun η => ∫ q, f q ∂K η) :=
      hf.stronglyMeasurable.integral_kernel.measurable
    simpa only [Function.comp_def, ← hH] using hk.comp hi
  · intro σ
    rw [hH, ← Real.norm_eq_abs]
    have hnorm : ∀ᵐ q ∂K (input σ), ‖f q‖ ≤ M :=
      Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hM q
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const hnorm

private theorem joint_condition_to_grid {n a b t w S : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
    (g : ScreenLabels (Site a b)) {f : Config (Site t w) n → ℝ}
    {cut : Config (screenGrid o S Finset.univ) n → ℝ}
    (hb : Measurable cut) (hf : Measurable f)
    {M : ℝ} (hM : ∀ q, |f q| ≤ M) (hb1 : ∀ σ, |cut σ| ≤ 1) :
    let G := screenGrid o S Finset.univ
    let base := screenRotate hn o S G g true ∘ G.restrict
    let μ := torusLaw β t w n
    let H := fun σ => ∫ q, f q ∂screenSpinFiber hn β o S η σ g
    (∫ q, cut (base q) * f q ∂μ) = ∫ σ, cut σ * H σ ∂μ.map base := by
  intro G base μ H
  let R := screenRotate hn o S G g true
  have hn' : 0 < n := by omega
  have hR : Measurable R := ((ScreenLabelAction.proof.2 n a b t w S hn o G g).1 true).measurable
  have hbase : Measurable base := hR.comp (joint_restrict_measurable G)
  have htorus : Bg.IsGibbsLaw β μ := Bg.TorusDisintegration.proof n hn' β t w
  have : IsProbabilityMeasure μ := htorus.1
  obtain ⟨K, _, hKe⟩ := Bg.CondUpdateKernel.proof n t w hn' β (Finset.univ \ G)
  have hfi : Integrable (fun q => cut (base q) * f q) μ :=
    joint_integrable_bounded ((hb.comp hbase).mul hf) fun q => by
      rw [abs_mul]
      calc
        _ ≤ 1 * |f q| := mul_le_mul_of_nonneg_right (hb1 _) (abs_nonneg _)
        _ ≤ M := by simpa only [one_mul] using hM q
  have hmid := joint_integrate_update G hKe (htorus.2 _) (cut ∘ R) f hfi
  refine hmid.trans ?_
  have hHm : Measurable H := (joint_fiber_test hn β o η g hf hM).1
  refine Eq.trans ?_ (integral_map hbase.aemeasurable (hb.mul hHm).aestronglyMeasurable).symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have he : screenSpinFiber hn β o S η (base q) g = K q :=
    (joint_fiber_at_base hn β o η g q).trans (hKe q).symm
  change cut (base q) * (∫ r, f r ∂K q) =
    cut (base q) * (∫ r, f r ∂screenSpinFiber hn β o S η (base q) g)
  rw [he]

private theorem joint_exp_weight {V : Type} [Fintype V] [DecidableEq V]
    (W : V → ScreenLabels V → ℝ) (F : ScreenLabels V → ℝ)
    (J : Finset V) (g : ScreenLabels V) (hsum : ∑ v, W v g = F g - F 0) :
    Real.exp (F g) *
      ((screenUniforms V) {U | screenSelected (screenSelectProb W g) U = J}).toReal =
      Real.exp (F 0) * screenPosteriorWeight W J g := by
  have hw := (ScreenSelectionWeight.proof W).2.2 J g |>.2
  rw [← hw, ← mul_assoc, ← Real.exp_add, hsum, add_comm (F 0), sub_add_cancel]

theorem ScreenJointSelection.proof : ScreenJointSelection.Stmt := by
  classical
  intro n a b t w S _ _ _ _ hn _ β o η e G F W g J A f hA hf ⟨M, hM⟩ base μ D slice
  let μ₀ := torusLaw β t w n
  let ρ := productUnif G n
  let ν := screenUniforms (Site a b)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_torusLaw (by omega) β t w
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi fun _ : Site a b => volume.restrict (Set.Icc 0 1))
    infer_instance
  have hR := (ScreenLabelAction.proof.2 n a b t w S hn o G g).1
  have hb : Measurable base := (hR true).measurable.comp (joint_restrict_measurable G)
  let F₀ (p : Config (Site t w) n × Config G n) (l : ScreenLabels (Site a b)) :=
    screenLogWeight hn β o S p.1 p.2 l
  have hF (l : ScreenLabels (Site a b)) : Measurable fun σ => F σ l := by
    let : MeasurableSpace (ScreenLabels (Site a b)) := ⊤
    have hp : Measurable (fun σ : Config G n => ((η, σ), l)) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    have hlog : Measurable (fun p : (Config (Site t w) n × Config G n) ×
        ScreenLabels (Site a b) => F₀ p.1 p.2) :=
      ScreenLogWeightMeasurable.proof n a b t w S hn β o
    simpa only [Function.comp_def, F₀, F] using hlog.comp hp
  have hW (v : Site a b) (l : ScreenLabels (Site a b)) : Measurable fun σ => W σ v l := by
    change Measurable (fun σ => screenIncrement e (F σ) v l)
    unfold screenIncrement
    exact (Finset.measurable_sum _ fun k _ => (hF _).sub (hF _)).div_const _
  let E := {p : Config G n × (Site a b → ℝ) |
    screenSelected (screenSelectProb (W p.1) g) p.2 = J}
  have hE : MeasurableSet E := (ScreenSelectionMeasurable.proof W hW).2.1 g J
  let fD := fun q => f q / D
  have hfD : Measurable fD := hf.div_const D
  have hMD (q) : |fD q| ≤ M / |D| := by
    change |f q / D| ≤ M / |D|
    rw [abs_div]
    exact div_le_div_of_nonneg_right (hM q) (abs_nonneg _)
  let p := fun σ => (ν (Prod.mk σ ⁻¹' E)).toReal
  obtain ⟨hset, hp, hp1, hfirst⟩ :=
    joint_integrate_uniforms μ₀ ν hb hE hA hfD hMD
  let H := fun σ => ∫ q, fD q ∂screenSpinFiber hn β o S η σ g
  obtain ⟨hH, hHM⟩ := joint_fiber_test hn β o η g hfD hMD
  have hcut (σ : Config G n) : |A.indicator p σ| ≤ 1 := by
    by_cases hs : σ ∈ A
    · simpa only [Set.indicator_of_mem hs] using hp1 σ
    · simp [Set.indicator_of_notMem hs]
  have hcond := joint_condition_to_grid hn β o η g (hp.indicator hA) hfD hMD hcut
  let d := fun σ => Real.exp (F σ g)
  have hd : Measurable d := (hF g).exp
  have hmap : μ₀.map base = ρ.withDensity (ENNReal.ofReal ∘ d) := by
    refine (joint_rotated_grid_map hn β o G η g).trans ?_
    have hpos := ((ScreenGridMarginal.proof n t w hn β Finset.univ G
      (Finset.subset_univ G)).2 η).1
    congr 1
    funext σ
    change ENNReal.ofReal (screenGridDensity β Finset.univ G η (screenRotate hn o S G g false σ)) =
      ENNReal.ofReal (Real.exp
        (Real.log (screenGridDensity β Finset.univ G η (screenRotate hn o S G g false σ))))
    rw [Real.exp_log (hpos _)]
  have hB : Integrable (fun σ => p σ * H σ) (ρ.withDensity (ENNReal.ofReal ∘ d)) := by
    rw [← hmap]
    exact joint_integrable_bounded (hp.mul hH) fun σ => by
      rw [abs_mul]
      calc
        _ ≤ 1 * |H σ| := mul_le_mul_of_nonneg_right (hp1 σ) (abs_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hHM σ
  obtain ⟨hInt, heq⟩ := joint_density_integral ρ hd (fun σ => (Real.exp_pos (F σ g)).le) hA hB
  have hs (σ : Config G n) : d σ * (p σ * H σ) = slice σ := by
    have hsum : ∑ v, W σ v g = F σ g - F σ 0 :=
      ScreenJoint.logWeight_increment_sum hn β o S η e σ g
    have hw : d σ * p σ = Real.exp (F σ 0) * screenPosteriorWeight (W σ) J g :=
      joint_exp_weight (W σ) (F σ) J g hsum
    rw [← mul_assoc, hw]
    change (Real.exp (F σ 0) * screenPosteriorWeight (W σ) J g) *
      (∫ q, f q / D ∂screenSpinFiber hn β o S η σ g) = _
    rw [integral_div]
    change _ = Real.exp (F σ 0) / D * screenPosteriorWeight (W σ) J g *
      (∫ q, f q ∂screenSpinFiber hn β o S η σ g)
    ring
  have htransport :
      (∫ q, A.indicator p (base q) * fD q ∂μ₀) =
        ∫ σ, A.indicator p σ * H σ ∂ρ.withDensity (ENNReal.ofReal ∘ d) :=
    hcond.trans (congrArg (fun m => ∫ σ, A.indicator p σ * H σ ∂m) hmap)
  refine ⟨hset, hInt.congr (Filter.Eventually.of_forall hs), ?_⟩
  exact hfirst.trans (htransport.trans
    (heq.trans (integral_congr_ae (Filter.Eventually.of_forall hs))))

end SigmaModel
