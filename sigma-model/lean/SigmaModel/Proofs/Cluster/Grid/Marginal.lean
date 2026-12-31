module

public import SigmaModel.Statements.Cluster.Grid
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# ScreenGridMarginal
The finite grid density at fixed exterior from L6083, with the regularity
used in L6095–L6096 and the integration over off-grid spins in L6151.
The local domination argument follows `SigmaModel/Proofs/Model/Level/LevelDensitySmooth.lean`
in this repository. The product split follows the same construction as
`SigmaModel/Proofs/Bg/Laws/Tower/Tower.lean`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private noncomputable def gridWeight {n t w : ℕ} (β : ℝ) (X G : Finset (Site t w))
    (η : Config (Site t w) n) (σ : Config G n) (q : Config (X \ G : Finset (Site t w)) n) :
    ℝ := Real.exp (-energyOn β X (glue (X \ G) q (glue G σ η)))

private theorem continuous_gridWeight {n t w : ℕ} (β : ℝ) (X G : Finset (Site t w)) :
    Continuous (fun p : (Config (Site t w) n × Config G n) × Config (X \ G : Finset _) n =>
      gridWeight β X G p.1.1 p.1.2 p.2) := by
  let Ω := (Config (Site t w) n × Config G n) × Config (X \ G : Finset (Site t w)) n
  have hc : Continuous (fun p : Ω => glue G p.1.2 p.1.1) :=
    (Bg.LawKernel.continuous_glue_joint G).comp continuous_fst
  have hg : Continuous (fun p : Ω => glue (X \ G) p.2 (glue G p.1.2 p.1.1)) :=
    (Bg.LawKernel.continuous_glue_joint (X \ G)).comp (hc.prodMk continuous_snd)
  exact Real.continuous_exp.comp (((continuous_energyOn β X).comp hg).neg)

private theorem continuous_gridWeight_fiber {n t w : ℕ} (β : ℝ) (X G : Finset (Site t w))
    (η : Config (Site t w) n) (σ : Config G n) : Continuous (gridWeight β X G η σ) := by
  unfold gridWeight
  exact Real.continuous_exp.comp
    (((continuous_energyOn β X).comp (continuous_glue (X \ G) (glue G σ η))).neg)

private theorem integrable_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_pos_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) (hp : ∀ z, 0 < f z) : 0 < ∫ z, f z ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (hp z).le) (integrable_compact μ hf)]
  have hs : Function.support f = Set.univ := Set.eq_univ_of_forall fun z => (hp z).ne'
  simp [hs]

private theorem gridNumerator_measurable {n t w : ℕ} (hn : 0 < n)
    (β : ℝ) (X G : Finset (Site t w)) :
    Measurable (fun p : Config (Site t w) n × Config G n =>
      ∫ q, gridWeight β X G p.1 p.2 q ∂productUnif (X \ G : Finset (Site t w)) n) := by
  have := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X \ G : Finset (Site t w)) n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : (X \ G : Finset _) => sphUnif n))
  exact ((continuous_gridWeight β X G).measurable.stronglyMeasurable.integral_prod_right'
    (ν := productUnif (X \ G : Finset (Site t w)) n)).measurable

private theorem gridDensity_measurable {n t w : ℕ} (hn : 0 < n)
    (β : ℝ) (X G : Finset (Site t w)) :
    Measurable (fun p : Config (Site t w) n × Config G n => screenGridDensity β X G p.1 p.2) := by
  have := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif X n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : X => sphUnif n))
  exact (gridNumerator_measurable hn β X G).div
    (((Bg.LawKernel.continuous_weight β X).measurable.stronglyMeasurable.integral_prod_right'
      (ν := productUnif X n)).measurable.comp measurable_fst)

private theorem continuous_gridJet {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] {F : E × D → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {g : Ω → D} (hg : Continuous g) (j : ℕ) :
    Continuous fun p : E × Ω => iteratedFDeriv ℝ j (fun x => F (x, g p.2)) p.1 := by
  let A := ContinuousLinearMap.inl ℝ E D
  have he (x : E) (z : Ω) :
      iteratedFDeriv ℝ j (fun y => F (y, g z)) x =
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => A)
          (iteratedFDeriv ℝ j F (x, g z)) := by
    let G := fun p : E × D => F (p + (0, g z))
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := hF.comp (contDiff_id.add contDiff_const)
    have heq : (fun y => F (y, g z)) = G ∘ A := by ext y; simp [G, A]
    rw [heq, A.iteratedFDeriv_comp_right hG x (by simp)]
    change ContinuousMultilinearMap.compContinuousLinearMap
      (iteratedFDeriv ℝ j (fun p => F (p + (0, g z))) (A x)) (fun _ => A) = _
    rw [iteratedFDeriv_comp_add_right]
    simp [A, ContinuousMultilinearMap.compContinuousLinearMapL]
  simp_rw [he]
  exact (ContinuousLinearMap.continuous _).comp
    ((hF.continuous_iteratedFDeriv (by simp)).comp
      (continuous_fst.prodMk (hg.comp continuous_snd)))

private theorem smooth_gridIntegral {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : E × D → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {g : Ω → D} (hg : Continuous g) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => ∫ z, F (x, g z) ∂μ := by
  classical
  refine contDiff_infty.mpr fun r => contDiff_iff_contDiffAt.mpr fun x => ?_
  let H (y : E) (z : Ω) := F (y, g z)
  have hc (j : ℕ) : Continuous fun p : E × Ω => iteratedFDeriv ℝ j (H · p.2) p.1 :=
    continuous_gridJet hF hg j
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ (Set.univ : Set Ω)) :=
    (isCompact_closedBall x 1).prod isCompact_univ
  choose C hC using fun j : ℕ => hK.exists_bound_of_continuousOn (hc j).continuousOn
  let B : ℝ := ∑ j ∈ Finset.range (r + 1), max (C j) 0
  have hb (y : E) (hy : y ∈ Metric.ball x 1) (z : Ω) (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (H · z) y‖ ≤ B :=
    (hC j (y, z) ⟨Metric.ball_subset_closedBall hy, Set.mem_univ z⟩).trans
      ((le_max_left _ _).trans (Finset.single_le_sum
        (fun i _ => le_max_right (C i) 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
  have hs (z : Ω) : ContDiffOn ℝ r (H · z) (Metric.ball x 1) :=
    ((contDiff_infty.mp hF r).comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hm := Bg.IteratedFDerivMeasurable.proof μ r (Metric.ball x 1) H Metric.isOpen_ball
    (fun y _ => (hF.continuous.comp (continuous_const.prodMk hg)).aestronglyMeasurable)
    (Filter.Eventually.of_forall hs)
  have h := Bg.ParametricIntegralJet.proof μ r (Metric.ball x 1) H (fun _ => B)
    Metric.isOpen_ball (integrable_const B) hm
    (Filter.Eventually.of_forall fun z => ⟨hs z, fun y hy j hj => hb y hy z j hj⟩)
  exact h.1.contDiffAt (Metric.ball_mem_nhds x zero_lt_one)

private def ambientGridSpin {n t w : ℕ} (X G : Finset (Site t w))
    (η : Config (Site t w) n) (x : Site t w)
    (p : (G → Amb n) × ((X \ G : Finset (Site t w)) → Amb n)) : Amb n :=
  if h : x ∈ X \ G then p.2 ⟨x, h⟩ else if h : x ∈ G then p.1 ⟨x, h⟩ else η x

private theorem ambientGridSpin_smooth {n t w : ℕ} (X G : Finset (Site t w))
    (η : Config (Site t w) n) (x : Site t w) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientGridSpin X G η x) := by
  let D := ((X \ G : Finset (Site t w)) → Amb n)
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : (G → Amb n) × D => ambientGridSpin X G η x p)
  by_cases h : x ∈ X \ G
  · simp only [ambientGridSpin, dite_eq_left h]
    exact (contDiff_apply ℝ (Amb n) (⟨x, h⟩ : (X \ G : Finset (Site t w)))).comp contDiff_snd
  by_cases hx : x ∈ G
  · simp only [ambientGridSpin, dite_eq_right h, dite_eq_left hx]
    exact (contDiff_apply ℝ (Amb n) (⟨x, hx⟩ : G)).comp contDiff_fst
  · simp only [ambientGridSpin, dite_eq_right h, dite_eq_right hx]
    exact contDiff_const

private noncomputable def ambientGridWeight {n t w : ℕ} (β : ℝ)
    (X G : Finset (Site t w)) (η : Config (Site t w) n)
    (p : (G → Amb n) × ((X \ G : Finset (Site t w)) → Amb n)) : ℝ :=
  Real.exp (-∑ i : Fin 2, ∑ x ∈ bondsMeeting X i,
    β / 2 * ‖ambientGridSpin X G η x p - ambientGridSpin X G η (x + step t w i) p‖ ^ 2)

private theorem ambientGridWeight_smooth {n t w : ℕ} (β : ℝ) (X G : Finset (Site t w))
    (η : Config (Site t w) n) : ContDiff ℝ (⊤ : ℕ∞) (ambientGridWeight β X G η) := by
  unfold ambientGridWeight
  refine (ContDiff.sum fun i _ => ContDiff.sum fun x _ => ?_).neg.exp
  exact contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp
      ((ambientGridSpin_smooth X G η x).sub (ambientGridSpin_smooth X G η _)))

private theorem ambientGridWeight_on_spheres {n t w : ℕ} (β : ℝ) (X G : Finset (Site t w))
    (η : Config (Site t w) n) (σ : Config G n) (q : Config (X \ G : Finset (Site t w)) n) :
    ambientGridWeight β X G η (Bg.ambientConfig σ, Bg.ambientConfig q) =
      gridWeight β X G η σ q := by
  have he (x : Site t w) :
      ambientGridSpin X G η x (Bg.ambientConfig σ, Bg.ambientConfig q) =
        (glue (X \ G) q (glue G σ η) x : Amb n) := by
    by_cases h : x ∈ X \ G <;> by_cases hx : x ∈ G <;>
      simp [ambientGridSpin, Bg.ambientConfig, glue, h, hx]
  simp only [ambientGridWeight, gridWeight, energyOn, bondEnergy, he]

private theorem gridDensity_smooth_extension {n t w : ℕ} (hn : 0 < n)
    (β : ℝ) (X G : Finset (Site t w)) (η : Config (Site t w) n) :
    ∃ P : (G → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) P ∧
      ∀ σ : Config G n, P (Bg.ambientConfig σ) = screenGridDensity β X G η σ := by
  have := isProbabilityMeasure_sphUnif hn
  let μ := productUnif (X \ G : Finset (Site t w)) n
  let : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : (X \ G : Finset _) => sphUnif n))
  have hg : Continuous (Bg.ambientConfig (ι := (X \ G : Finset (Site t w))) (n := n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  let Z := ∫ q, Real.exp (-energyOn β X (glue X q η)) ∂productUnif X n
  refine ⟨fun u => (∫ q, ambientGridWeight β X G η (u, Bg.ambientConfig q) ∂μ) / Z,
    (smooth_gridIntegral μ (ambientGridWeight_smooth β X G η) hg).div_const Z, ?_⟩
  intro σ
  simp only [ambientGridWeight_on_spheres]
  rfl

private def gridIndex {t w : ℕ} {X G : Finset (Site t w)} (hG : G ⊆ X) :
    G ≃ {x : X // (x : Site t w) ∈ G} where
  toFun x := ⟨⟨x, hG x.property⟩, x.property⟩
  invFun x := ⟨x.1, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def offGridIndex {t w : ℕ} (X G : Finset (Site t w)) :
    (X \ G : Finset (Site t w)) ≃ {x : X // ¬ ((x : Site t w) ∈ G)} where
  toFun x := ⟨⟨x, (Finset.mem_sdiff.mp x.property).1⟩, (Finset.mem_sdiff.mp x.property).2⟩
  invFun x := ⟨x.1, Finset.mem_sdiff.mpr ⟨x.1.property, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def splitGrid {t w : ℕ} (n : ℕ) {X G : Finset (Site t w)}
    (hG : G ⊆ X) : Config G n × Config (X \ G : Finset (Site t w)) n ≃ᵐ Config X n :=
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (gridIndex hG))
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (offGridIndex X G))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => Sph n)
      (fun x : X => (x : Site t w) ∈ G)).symm

private theorem splitGrid_preserving {n t w : ℕ} {X G : Finset (Site t w)} (hG : G ⊆ X) :
    MeasurePreserving (splitGrid n hG)
      ((productUnif G n).prod (productUnif (X \ G : Finset (Site t w)) n))
      (productUnif X n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  unfold productUnif
  exact (MeasurePreserving.symm _
    (measurePreserving_piEquivPiSubtypeProd (fun _ : X => sphUnif n)
      (fun x : X => (x : Site t w) ∈ G))).comp
      ((measurePreserving_piCongrLeft (fun _ => sphUnif n) (gridIndex hG)).prod
        (measurePreserving_piCongrLeft (fun _ => sphUnif n) (offGridIndex X G)))

private theorem splitGrid_glue {n t w : ℕ} {X G : Finset (Site t w)} (hG : G ⊆ X)
    (η : Config (Site t w) n) (p : Config G n × Config (X \ G : Finset (Site t w)) n) :
    glue X (splitGrid n hG p) η = glue (X \ G) p.2 (glue G p.1 η) := by
  funext x
  by_cases hx : x ∈ X
  · rw [glue_of_mem _ _ hx]
    change (if h : x ∈ G then
      MeasurableEquiv.piCongrLeft (fun _ => Sph n) (gridIndex hG) p.1 ⟨⟨x, hx⟩, h⟩
      else MeasurableEquiv.piCongrLeft (fun _ => Sph n) (offGridIndex X G) p.2
        ⟨⟨x, hx⟩, h⟩) = _
    by_cases hg : x ∈ G
    · rw [dite_eq_left hg, glue_of_notMem _ _ (fun h => (Finset.mem_sdiff.mp h).2 hg),
        glue_of_mem _ _ hg]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
        (gridIndex hG) p.1 ⟨x, hg⟩
    · have hB : x ∈ X \ G := Finset.mem_sdiff.mpr ⟨hx, hg⟩
      rw [dite_eq_right hg, glue_of_mem _ _ hB]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
        (offGridIndex X G) p.2 ⟨x, hB⟩
  · have hB : x ∉ X \ G := fun h => hx (Finset.mem_sdiff.mp h).1
    have hg : x ∉ G := fun h => hx (hG h)
    rw [glue_of_notMem _ _ hx, glue_of_notMem _ _ hB, glue_of_notMem _ _ hg]

private theorem map_fst_weight {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] {f : A × B → ℝ≥0∞} (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, f (x, y) ∂ν) := by
  ext s hs
  have ht : MeasurableSet (Prod.fst ⁻¹' s : Set (A × B)) := measurable_fst hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ ht, withDensity_apply _ hs,
    ← lintegral_indicator ht, ← lintegral_indicator hs,
    lintegral_prod _ (hf.indicator ht).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

private theorem gridWeight_pushforward {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    {X G : Finset (Site t w)} (hG : G ⊆ X) (η : Config (Site t w) n) :
    let F := fun q : Config X n => ENNReal.ofReal (Real.exp (-energyOn β X (glue X q η)))
    let D := fun σ : Config G n =>
      ENNReal.ofReal (∫ q, gridWeight β X G η σ q
        ∂productUnif (X \ G : Finset (Site t w)) n)
    ((productUnif X n).withDensity F).map (fun q => G.restrict (glue X q η)) =
      (productUnif G n).withDensity D := by
  dsimp only
  have := isProbabilityMeasure_sphUnif hn
  let ν := productUnif (X \ G : Finset (Site t w)) n
  let : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : (X \ G : Finset _) => sphUnif n))
  let T (q : Config X n) : Config G n := fun x => glue X q η x
  have hT : Measurable T :=
    Measurable.of_eval fun x => (measurable_pi_apply (x : Site t w)).comp
      (continuous_glue X η).measurable
  let F (q : Config X n) := ENNReal.ofReal (Real.exp (-energyOn β X (glue X q η)))
  have hF : Measurable F :=
    (Real.continuous_exp.comp
      (((continuous_energyOn β X).comp (continuous_glue X η)).neg)).measurable.ennreal_ofReal
  let e := splitGrid n hG
  have he : T ∘ e = Prod.fst := by
    funext p x
    change glue X (e p) η x = p.1 x
    rw [splitGrid_glue hG]
    exact (glue_of_notMem _ _ (fun h => (Finset.mem_sdiff.mp h).2 x.property)).trans
      (glue_of_mem _ _ x.property)
  have hη : F ∘ e = fun p => ENNReal.ofReal (gridWeight β X G η p.1 p.2) := by
    funext p
    change ENNReal.ofReal (Real.exp (-energyOn β X (glue X (e p) η))) = _
    rw [splitGrid_glue hG]
    rfl
  change ((productUnif X n).withDensity F).map T = _
  rw [← Bg.LawTower.map_withDensity_comp (splitGrid_preserving (n := n) hG) hF,
    Measure.map_map hT e.measurable, he, map_fst_weight _ _ (hF.comp e.measurable)]
  congr 1
  funext σ
  simp only [hη]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_compact ν (continuous_gridWeight_fiber β X G η σ))
    (Filter.Eventually.of_forall fun q => (Real.exp_pos _).le)).symm

private theorem map_normalized_weight {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) {T : A → B} (hT : Measurable T)
    {f : A → ℝ} {d : B → ℝ} (hf : Integrable f μ) (hpos : 0 ≤ᵐ[μ] f)
    (hZ : 0 < ∫ x, f x ∂μ) (hd : Measurable d)
    (hmap : (μ.withDensity (ENNReal.ofReal ∘ f)).map T =
      ν.withDensity (ENNReal.ofReal ∘ d)) :
    (normalize (μ.withDensity (ENNReal.ofReal ∘ f))).map T =
      ν.withDensity (fun y => ENNReal.ofReal (d y / (∫ x, f x ∂μ))) := by
  have hmass : (ν.withDensity (ENNReal.ofReal ∘ d)) Set.univ = ENNReal.ofReal (∫ x, f x ∂μ) := by
    rw [← hmap, Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hf hpos]
    rfl
  rw [Bg.LawTower.normalize_map _ hT, hmap, normalize, hmass]
  change _ • ν.withDensity (fun y => ENNReal.ofReal (d y)) = _
  rw [← withDensity_smul _ hd.ennreal_ofReal]
  congr 1
  funext y
  change _ * ENNReal.ofReal (d y) = _
  rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]

private theorem gridDensity_map {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    {X G : Finset (Site t w)} (hG : G ⊆ X) (η : Config (Site t w) n) :
    (condLaw β X η).map (fun q => G.restrict (glue X q η)) =
      (productUnif G n).withDensity (fun σ => ENNReal.ofReal (screenGridDensity β X G η σ)) := by
  have := isProbabilityMeasure_sphUnif hn
  let μ := productUnif X n
  let : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : X => sphUnif n))
  let T (q : Config X n) := G.restrict (glue X q η)
  have hT : Measurable T := Measurable.of_eval fun x =>
    (measurable_pi_apply (x : Site t w)).comp (continuous_glue X η).measurable
  let f (q : Config X n) := Real.exp (-energyOn β X (glue X q η))
  have hf : Continuous f :=
    Real.continuous_exp.comp (((continuous_energyOn β X).comp (continuous_glue X η)).neg)
  let I (p : Config (Site t w) n × Config G n) :=
    ∫ q, gridWeight β X G p.1 p.2 q ∂productUnif (X \ G : Finset (Site t w)) n
  let insertExterior (σ : Config G n) : Config (Site t w) n × Config G n := (η, σ)
  let d := I ∘ insertExterior
  have hI : Measurable I := gridNumerator_measurable hn β X G
  have hi : Measurable insertExterior := measurable_const.prodMk measurable_id
  have hd : Measurable d := hI.comp hi
  have hmap : (μ.withDensity (ENNReal.ofReal ∘ f)).map T =
      (productUnif G n).withDensity (ENNReal.ofReal ∘ d) :=
    gridWeight_pushforward hn β hG η
  have hf_int : Integrable f μ := integrable_compact μ hf
  have hf_nonneg : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hZ : 0 < ∫ q, f q ∂μ := integral_pos_compact μ hf (fun _ => Real.exp_pos _)
  have hm :
      (normalize (μ.withDensity (ENNReal.ofReal ∘ f))).map T =
        (productUnif G n).withDensity (fun σ => ENNReal.ofReal (d σ / (∫ q, f q ∂μ))) :=
    map_normalized_weight μ (productUnif G n) (T := T) hT (f := f) (d := d)
      hf_int hf_nonneg hZ hd hmap
  simpa only [condLaw, screenGridDensity, gridWeight, f, d, I, insertExterior, μ, T,
    Function.comp_def] using hm

theorem ScreenGridMarginal.proof : ScreenGridMarginal.Stmt := by
  intro n t w hn β X G hG
  have hn' : 0 < n := by omega
  refine ⟨gridDensity_measurable hn' β X G, fun η => ⟨?_, ?_, gridDensity_map hn' β hG η⟩⟩
  · have := isProbabilityMeasure_sphUnif hn'
    let μ := productUnif X n
    let ν := productUnif (X \ G : Finset (Site t w)) n
    let : IsProbabilityMeasure μ :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : X => sphUnif n))
    let : IsProbabilityMeasure ν :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : (X \ G : Finset _) => sphUnif n))
    intro σ
    exact div_pos
      (integral_pos_compact ν (continuous_gridWeight_fiber β X G η σ) (fun _ => Real.exp_pos _))
      (integral_pos_compact μ
        (Real.continuous_exp.comp (((continuous_energyOn β X).comp (continuous_glue X η)).neg))
        (fun _ => Real.exp_pos _))
  · exact gridDensity_smooth_extension hn' β X G η

end SigmaModel
