module

public import SigmaModel.Proofs.Point.Limit.Relabel
public import SigmaModel.Proofs.Point.Limit.Geometry
public import SigmaModel.Proofs.Point.FreeHeat.Marginal
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientGraph
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential

/-! Free-square law and graph under a fixed patch identification, L7458–L7463.
The exponential-law closedness proof adapts this project's
Point/ConditionalWave/ConditionalWave.lean. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.PointLimit

open FormCalc Bg Bg.CostSmooth

theorem free_probability {n t w : ℕ} (hn : 0 < n) (β : ℝ) (I : Finset (Site t w)) :
    IsProbabilityMeasure (rangeFreeLaw (n := n) β I) := by
  rw [FreeHeat.freeLaw_eq hn]
  apply normalizedLaw_probability hn
  unfold pairPotential
  fun_prop

private theorem closed_of_expLaw {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) :
    Spectrum.IsClosedGraph (gradGraph (expLaw U)) := by
  let ν := expLaw U
  let : IsFiniteMeasure ν := Codifferential.finite_expLaw hU.continuous
  obtain ⟨hsingle, hdense, _⟩ := ExtGraphClosed.proof ℂ ι n 0 U hU (fun _ => 1)
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_, ?_⟩
  · intro d hd
    obtain ⟨T, rfl, hT⟩ := (Penalty.gradient_mem_iff (μ := ν) 0 d).mp hd
    rw [map_zero] at hT
    rw [hsingle T hT, map_zero]
  · let J : FunL2 ν ≃ₗᵢ[ℂ] FormSp ℂ ν 0 := Penalty.functionIso
    apply (J.toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr hdense).mono
    rintro f ⟨T, hT⟩
    exact ⟨Penalty.siteEmbedding T, (Penalty.gradient_mem_iff f _).mpr ⟨T, rfl, hT⟩⟩

theorem free_closed {n t w : ℕ} (hn : 0 < n) (β : ℝ) (I : Finset (Site t w)) :
    Spectrum.IsClosedGraph (gradGraph (rangeFreeLaw (n := n) β I)) := by
  rw [FreeHeat.freeLaw_eq hn]
  apply closed_of_expLaw
  unfold normalizedPotential
  exact (Tools.pairPotential_contDiff _ _ _).add contDiff_const

theorem normalize_map {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} {f : α → γ} (h : MeasurePreserving f μ ν)
    {ρ : γ → ENNReal} (hρ : Measurable ρ) :
    MeasurePreserving f (normalize (μ.withDensity (ρ ∘ f)))
      (normalize (ν.withDensity ρ)) := by
  refine ⟨h.measurable, ?_⟩
  have hMap : (μ.withDensity (ρ ∘ f)).map f = ν.withDensity ρ := by
    ext s hs
    rw [Measure.map_apply h.measurable hs, withDensity_apply _ (h.measurable hs),
      withDensity_apply _ hs]
    exact h.setLIntegral_comp_preimage hs hρ
  unfold normalize
  rw [Measure.map_smul _ h.measurable.aemeasurable, ← hMap,
    Measure.map_apply h.measurable MeasurableSet.univ, Set.preimage_univ]

private theorem pairPotential_relabel {n t w t' w' : ℕ} (β : ℝ)
    {I : Finset (Site t w)} {J : Finset (Site t' w')} (e : I ≃ J)
    (hb : ∀ x y : I, bondCount (Subtype.val : I → Site t w) x y =
      bondCount (Subtype.val : J → Site t' w') (e x) (e y)) (q : Config I n) :
    pairPotential β (bondCount (Subtype.val : I → Site t w)) (fun _ => 0) (ambient q) =
      pairPotential β (bondCount (Subtype.val : J → Site t' w')) (fun _ => 0)
        (ambient (configEquiv e q)) := by
  unfold pairPotential
  simp only [inner_zero_left, Finset.sum_const_zero, add_zero, ambient, configEquiv_apply]
  congr 3
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hb]

private theorem product_relabel {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (hn : 0 < n) (e : ι ≃ κ) :
    MeasurePreserving (configEquiv (n := n) e) (productUnif ι n) (productUnif κ n) := by
  let := isProbabilityMeasure_sphUnif hn
  have hprod := measurePreserving_piCongrLeft (fun _ : κ => sphUnif n) e
  have he : (configEquiv (n := n) e : Config ι n → Config κ n) =
      MeasurableEquiv.piCongrLeft (fun _ : κ => Sph n) e := by
    funext q y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [configEquiv_apply, MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  rw [he]
  exact hprod

private theorem expLaw_relabel {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (hn : 0 < n) (e : ι ≃ κ) (U : (κ → Amb n) → ℝ) (V : (ι → Amb n) → ℝ)
    (hU : Continuous U) (hv : ∀ q : Config ι n, V (ambient q) = U (ambient (configEquiv e q))) :
    MeasurePreserving (configEquiv e) (normalize (expLaw V)) (normalize (expLaw U)) := by
  let ρ (q : Config κ n) := ENNReal.ofReal (Real.exp (-U (ambient q)))
  have hρ : Measurable ρ :=
    (Real.continuous_exp.comp
      (hU.comp Codifferential.continuous_ambient).neg).measurable.ennreal_ofReal
  have he : expLaw V = (productUnif ι n).withDensity (ρ ∘ configEquiv e) := by
    unfold expLaw
    congr 1
    funext q
    simp [ρ, hv]
  rw [he]
  exact normalize_map (product_relabel hn e) hρ

theorem free_relabel {n t w t' w' : ℕ} (hn : 0 < n) (β : ℝ)
    {I : Finset (Site t w)} {J : Finset (Site t' w')} (e : I ≃ J)
    (hb : ∀ x y : I, bondCount (Subtype.val : I → Site t w) x y =
      bondCount (Subtype.val : J → Site t' w') (e x) (e y)) :
    MeasurePreserving (configEquiv e) (rangeFreeLaw (n := n) β I) (rangeFreeLaw β J) := by
  unfold rangeFreeLaw
  apply expLaw_relabel hn e
  · unfold pairPotential
    fun_prop
  · exact pairPotential_relabel β e hb

/-- Relabel the square by the quotient projection. -/
@[expose] noncomputable def squareEquiv (o : Site 0 0) (m R : ℕ)
    (h : Set.InjOn (toTorus R) (neighbourPatch (square o m) : Set (Site 0 0))) :
    square o m ≃ square (toTorus R o) m :=
  Equiv.ofBijective (fun x => ⟨toTorus R x, by
    rw [← square_image]
    exact Finset.mem_image_of_mem _ x.2⟩) (by
    constructor
    · intro x y he
      exact Subtype.ext (h (mem_neighbourPatch x.2) (mem_neighbourPatch y.2)
        (congrArg Subtype.val he))
    · intro y
      have hy : (y : Site R R) ∈ (square o m).image (toTorus R) := by
        rw [square_image]
        exact y.2
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

theorem squareEquiv_apply (o : Site 0 0) (m R : ℕ)
    (h : Set.InjOn (toTorus R) (neighbourPatch (square o m) : Set (Site 0 0)))
    (x : square o m) : (squareEquiv o m R h x : Site R R) = toTorus R x := rfl

theorem square_free_relabel {n : ℕ} (hn : 0 < n) (β : ℝ)
    (o : Site 0 0) (m R : ℕ)
    (h : Set.InjOn (toTorus R) (neighbourPatch (square o m) : Set (Site 0 0))) :
    MeasurePreserving (configEquiv (n := n) (squareEquiv o m R h))
      (rangeFreeLaw β (square o m)) (rangeFreeLaw β (square (toTorus R o) m)) := by
  apply free_relabel hn
  intro x y
  unfold bondCount
  apply Finset.sum_congr rfl
  intro i _
  simp only [squareEquiv_apply]
  simp only [← toTorus_step R i, ← toTorus_add]
  simp only [show toTorus R y = toTorus R (x.val + step 0 0 i) ↔
      y.val = x.val + step 0 0 i from
    ⟨fun he => h (mem_neighbourPatch y.property) (add_mem_neighbourPatch x.property i) he,
      congrArg (toTorus R)⟩,
    show toTorus R x = toTorus R (y.val + step 0 0 i) ↔
      x.val = y.val + step 0 0 i from
    ⟨fun he => h (mem_neighbourPatch x.property) (add_mem_neighbourPatch y.property i) he,
      congrArg (toTorus R)⟩]

end SigmaModel.PointLimit



