module

public import SigmaModel.Statements.Point.Limit
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Bg.Oper.Spectrum.Continuous
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Relabeling the scalar heat graph for the free square at L7458–L7463.
The functional-calculus step adapts this project's Bg/Forms/Penalty/LinkGradient.lean. -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace SigmaModel.PointLimit

variable {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
variable {μ : Measure α} {ν : Measure γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pullback by a measure preserving measurable equivalence on complex L². -/
noncomputable def lpPull (e : α ≃ᵐ γ) (h : MeasurePreserving e μ ν) :
    Lp E 2 ν ≃ₗᵢ[ℂ] Lp E 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e h) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm (h.symm e) f, ?_⟩
    change Lp.compMeasurePreserving e h (Lp.compMeasurePreserving e.symm (h.symm e) f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (e.symm : γ → α) ∘ e = id := funext e.symm_apply_apply
    simp [he, Lp.compMeasurePreserving_id])

theorem lpPull_ae (e : α ≃ᵐ γ) (h : MeasurePreserving e μ ν) (f : Lp E 2 ν) :
    lpPull e h f =ᵐ[μ] fun x => f (e x) :=
  Lp.coeFn_compMeasurePreserving f h

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [MeasurableSpace ι] [MeasurableSpace κ]
variable [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] {n : ℕ}

/-- Coordinate relabeling, from configurations indexed by ι to configurations indexed by κ. -/
noncomputable def configEquiv (e : ι ≃ κ) : Config ι n ≃ᵐ Config κ n :=
  MeasurableEquiv.piCongrLeft (fun _ => Sph n) e

omit [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
theorem configEquiv_apply (e : ι ≃ κ) (q : Config ι n) (x : κ) :
    configEquiv e q x = q (e.symm x) := by
  obtain ⟨y, rfl⟩ := e.surjective x
  simp [configEquiv, MeasurableEquiv.piCongrLeft_apply_apply]

private theorem count_preserving (e : ι ≃ κ) :
    MeasurePreserving e (Measure.count : Measure ι) (Measure.count : Measure κ) := by
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x)]
  have he : e ⁻¹' {x} = {e.symm x} := by ext y; simp [← Equiv.eq_symm_apply]
  rw [he]
  simp

private def siteEquiv (e : ι ≃ κ) : ι ≃ᵐ κ :=
  ⟨e, measurable_of_countable _, measurable_of_countable _⟩

private noncomputable def formEquiv (e : ι ≃ κ) : Config ι n × ι ≃ᵐ Config κ n × κ :=
  (configEquiv e).prodCongr (siteEquiv e)

private theorem form_preserving (e : ι ≃ κ) {μ : Measure (Config ι n)}
    {ν : Measure (Config κ n)} [IsFiniteMeasure μ]
    (h : MeasurePreserving (configEquiv e) μ ν) :
    MeasurePreserving (formEquiv e) (μ.prod Measure.count) (ν.prod Measure.count) :=
  h.prod (count_preserving e)

open Classical in
private noncomputable def relabelFun (e : ι ≃ κ) (F : LocalFun κ n) : LocalFun ι n where
  sites := F.sites.image e.symm
  toFun := fun u => F.toFun (fun x => u ⟨e.symm x, Finset.mem_image_of_mem _ x.2⟩)
  smooth := F.smooth.comp (contDiff_pi.mpr fun _ => contDiff_apply ℝ (Amb n) _)

omit [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
private theorem relabel_val (e : ι ≃ κ) (F : LocalFun κ n) (q : Config ι n) :
    (relabelFun e F).val q = F.val (configEquiv e q) := by
  simp only [LocalFun.val, relabelFun, configEquiv_apply]

omit [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
private theorem relabel_ambGrad (e : ι ≃ κ) (F : LocalFun κ n) (q : Config ι n)
    (x : ι) (k : Fin n) :
    (relabelFun e F).ambGrad q x k = F.ambGrad (configEquiv e q) (e x) k := by
  classical
  have hx : x ∈ (relabelFun e F).sites ↔ e x ∈ F.sites := by
    simp [relabelFun, Finset.mem_image, Equiv.symm_apply_eq]
  by_cases h : e x ∈ F.sites
  · let L : ((relabelFun e F).sites → Amb n) →L[ℝ] (F.sites → Amb n) :=
      ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj
        ⟨e.symm y, Finset.mem_image_of_mem _ y.2⟩
    have he : L (fun y => (q y : Amb n)) = fun y : F.sites => (configEquiv e q y : Amb n) := by
      funext y
      simp [L, configEquiv_apply]
    rw [LocalFun.ambGrad, dite_eq_left (hx.mpr h), LocalFun.ambGrad, dite_eq_left h]
    change fderiv ℝ (F.toFun ∘ L) _ _ = _
    rw [fderiv_comp _ (F.smooth.differentiable (by simp) _) L.differentiableAt]
    rw [ContinuousLinearMap.comp_apply, L.fderiv, he]
    congr 1
    funext y
    have hy : e.symm (y : κ) = x ↔ y = ⟨e x, h⟩ := by
      rw [Equiv.symm_apply_eq]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [L, Pi.single_apply, Subtype.ext_iff, Equiv.symm_apply_eq]
  · rw [LocalFun.ambGrad, dite_eq_right (fun he => h (hx.mp he)), LocalFun.ambGrad, dite_eq_right h]

omit [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
private theorem relabel_grad (e : ι ≃ κ) (F : LocalFun κ n) (q : Config ι n) (x : ι) :
    (relabelFun e F).grad q x = F.grad (configEquiv e q) (e x) := by
  simp only [LocalFun.grad, relabel_ambGrad, configEquiv_apply, Equiv.symm_apply_apply]

variable {μ : Measure (Config ι n)} {ν : Measure (Config κ n)}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private noncomputable def pairIso {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (a : A ≃ₗᵢ[ℂ] C) (b : B ≃ₗᵢ[ℂ] D) :
    WithLp 2 (A × B) ≃ₗᵢ[ℂ] WithLp 2 (C × D) where
  __ := WithLp.congr 2 (a.toEquiv.prodCongr b.toEquiv)
  map_add' x y := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_add a x.fst y.fst) (map_add b x.snd y.snd)
  map_smul' c x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_smul a c x.fst) (map_smul b c x.snd)
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖a z.fst‖ ^ 2 + ‖b z.snd‖ ^ 2 = _
    simp

private noncomputable def pairPull (e : ι ≃ κ)
    (h : MeasurePreserving (configEquiv e) μ ν) :
    RangeState ν ≃ₗᵢ[ℂ] RangeState μ :=
  pairIso (lpPull (configEquiv e) h) (lpPull (formEquiv e) (form_preserving e h))

omit [IsFiniteMeasure ν] in
private theorem pull_mem (e : ι ≃ κ) (h : MeasurePreserving (configEquiv e) μ ν)
    (z : RangeState ν) (hz : z ∈ gradGraph ν) : pairPull e h z ∈ gradGraph μ := by
  let J := pairPull e h
  let K := (gradGraph μ).comap J.toLinearEquiv.toLinearMap
  have hK : IsClosed (K : Set (RangeState ν)) :=
    (Submodule.isClosed_topologicalClosure _).preimage J.continuous
  suffices gradGraph ν ≤ K from this hz
  apply Submodule.topologicalClosure_minimal _ _ hK
  apply Submodule.span_le.mpr
  rintro z ⟨F, hf, hd⟩
  change J z ∈ gradGraph μ
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨relabelFun e F, ?_, ?_⟩
  · refine (lpPull_ae (configEquiv e) h z.fst).trans ?_
    filter_upwards [hf.comp_tendsto h.quasiMeasurePreserving.tendsto_ae] with q hq
    exact hq.trans (relabel_val e F q).symm
  · refine (lpPull_ae (formEquiv e) (form_preserving e h) z.snd).trans ?_
    filter_upwards [hd.comp_tendsto
      (form_preserving e h).quasiMeasurePreserving.tendsto_ae] with q hq
    exact hq.trans (relabel_grad e F q.1 q.2).symm

omit [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
private theorem configEquiv_symm (e : ι ≃ κ) :
    (configEquiv (n := n) e).symm = configEquiv e.symm := by
  apply MeasurableEquiv.ext
  funext q
  funext x
  change (configEquiv e).symm q x = configEquiv e.symm q x
  rw [configEquiv_apply]
  have hh := congrFun ((configEquiv (n := n) e).apply_symm_apply q) (e x)
  rwa [configEquiv_apply, Equiv.symm_apply_apply] at hh

private theorem formEquiv_symm (e : ι ≃ κ) :
    (formEquiv (n := n) e).symm = formEquiv e.symm := by
  apply MeasurableEquiv.ext
  funext q
  apply Prod.ext
  · change (configEquiv e).symm q.1 = configEquiv e.symm q.1
    rw [configEquiv_symm]
  · rfl

private theorem pairPull_inverse (e : ι ≃ κ) (h : MeasurePreserving (configEquiv e) μ ν)
    (z : RangeState μ) :
    pairPull e h (pairPull e.symm (configEquiv_symm e ▸ h.symm (configEquiv e)) z) = z := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply Lp.ext
    refine (lpPull_ae (configEquiv e) h _).trans ?_
    have h' : MeasurePreserving (configEquiv e.symm) ν μ :=
      configEquiv_symm e ▸ h.symm (configEquiv e)
    filter_upwards [(lpPull_ae (configEquiv e.symm) h' z.fst).comp_tendsto
      h.quasiMeasurePreserving.tendsto_ae] with q hq
    change lpPull (configEquiv e.symm) h' z.fst (configEquiv e q) = z.fst q
    change lpPull (configEquiv e.symm) h' z.fst (configEquiv e q) =
      z.fst (configEquiv e.symm (configEquiv e q)) at hq
    rw [hq, ← configEquiv_symm, MeasurableEquiv.symm_apply_apply]
  · apply Lp.ext
    refine (lpPull_ae (formEquiv e) (form_preserving e h) _).trans ?_
    have h' : MeasurePreserving (configEquiv e.symm) ν μ :=
      configEquiv_symm e ▸ h.symm (configEquiv e)
    filter_upwards [(lpPull_ae (formEquiv e.symm) (form_preserving e.symm h') z.snd).comp_tendsto
      (form_preserving e h).quasiMeasurePreserving.tendsto_ae] with q hq
    change lpPull (formEquiv e.symm) (form_preserving e.symm h') z.snd
      (formEquiv e q) = z.snd q
    change lpPull (formEquiv e.symm) (form_preserving e.symm h') z.snd
      (formEquiv e q) = z.snd (formEquiv e.symm (formEquiv e q)) at hq
    rw [hq, ← formEquiv_symm, MeasurableEquiv.symm_apply_apply]

private theorem map_graph (e : ι ≃ κ) (h : MeasurePreserving (configEquiv e) μ ν) :
    (gradGraph ν).map (pairPull e h).toLinearEquiv.toLinearMap = gradGraph μ := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact pull_mem e h z hz
  · intro z hz
    exact ⟨_, pull_mem e.symm (configEquiv_symm e ▸ h.symm (configEquiv e)) z hz,
      pairPull_inverse e h z⟩

private theorem resolvent_pull (e : ι ≃ κ) (h : MeasurePreserving (configEquiv e) μ ν)
    (f : FunL2 ν) :
    lpPull (configEquiv e) h (graphResolvent (gradGraph ν) f) =
      graphResolvent (gradGraph μ) (lpPull (configEquiv e) h f) := by
  have he := Submodule.starProjection_map_apply (pairPull e h) (gradGraph ν)
    (pairPull e h (inlL2 (FunL2 ν) (FormL2 ν) f))
  rw [(pairPull e h).symm_apply_apply] at he
  simp only [map_graph e h] at he
  have hh := congrArg WithLp.fst he
  exact hh.symm

private theorem heatMultiplier_continuous {t : ℝ} (ht : 0 < t) :
    ContinuousOn (heatSymbol t) (Set.Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx
  · apply ContinuousWithinAt.mono _ (fun _ h => h.1 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
    change ContinuousWithinAt (heatSymbol t) (Set.Ici 0) 0
    rw [← Set.Ioi_insert, continuousWithinAt_insert_self]
    have hi : Tendsto (fun s : ℝ => s⁻¹ - 1) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
    have he := Real.tendsto_exp_atBot.comp (hi.const_mul_atTop_of_neg (neg_neg_of_pos ht))
    have hv : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    change Tendsto (heatSymbol t) (𝓝[>] 0) (𝓝 (heatSymbol t 0))
    rw [show heatSymbol t 0 = 0 by simp [heatSymbol]]
    exact he.congr' (hv.mono fun _ hs => (ite_eq_left hs).symm)
  · apply ContinuousAt.continuousWithinAt
    have he : heatSymbol t =ᶠ[𝓝 x] fun s => Real.exp (-t * (s⁻¹ - 1)) :=
      (lt_mem_nhds hx).mono fun _ hs => ite_eq_left hs
    exact (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul ((continuousAt_inv₀ hx.ne').sub continuousAt_const))).congr he.symm

private theorem cfc_conjugate {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (e : A ≃ₗᵢ[ℂ] B) (R : A →L[ℂ] A) (hR : IsSelfAdjoint R) (a : ℝ → ℝ)
    (ha : ContinuousOn a (spectrum ℝ R)) :
    e.conjStarAlgEquiv (cfc a R) = cfc a (e.conjStarAlgEquiv R) := by
  let φ : (A →L[ℂ] A) →⋆ₐ[ℂ] (B →L[ℂ] B) := e.conjStarAlgEquiv.toStarAlgHom
  have hφ : Continuous φ := by
    change Continuous (fun A => e.conjStarAlgEquiv A)
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    fun_prop
  have hs : IsSelfAdjoint (φ R) := by
    change star (φ R) = φ R
    rw [← map_star φ R, hR.star_eq]
  exact φ.map_cfc a R ha hφ hR hs

/-- Relabeling commutes with heat for a finite spin law with a closed gradient graph. -/
theorem heat_pull (e : ι ≃ κ) (h : MeasurePreserving (configEquiv e) μ ν)
    (hG : Bg.Spectrum.IsClosedGraph (gradGraph ν)) (t : ℝ) (f : FunL2 ν) :
    lpPull (configEquiv e) h (heat ν t f) =
      heat μ t (lpPull (configEquiv e) h f) := by
  by_cases ht : 0 < t
  · let J := lpPull (E := ℂ) (configEquiv e) h
    let R := graphResolvent (gradGraph ν)
    have hconj : J.conjStarAlgEquiv R = graphResolvent (gradGraph μ) := by
      ext1 g
      change J (R (J.symm g)) = _
      rw [resolvent_pull e h, J.apply_symm_apply]
    obtain ⟨P, hP, hR, _⟩ := ModelHeatCalculus.proof ν hG
    obtain ⟨S, hs, hn, _, hsol⟩ := Bg.SpectrumGraphResolvent.proof
      (FunL2 ν) (FormL2 ν) (gradGraph ν) hG
    have hS : S = R := by
      ext1 g
      obtain ⟨u, ⟨hu, huf⟩, _⟩ := hsol g
      obtain ⟨v, ⟨hv, hvf⟩, _⟩ := hP.resolvent 1 one_pos g
      rw [← huf, Bg.Spectrum.solvesGraphForm_unique one_pos hu hv, hvf, ← hR]
    rw [hS] at hs hn
    have hc := cfc_conjugate J R hs.isSelfAdjoint (heatSymbol t)
      ((heatMultiplier_continuous ht).mono (Bg.Spectrum.real_spectrum_subset hs hn))
    rw [hconj] at hc
    have hh := congrArg (fun A : FunL2 μ →L[ℂ] FunL2 μ => A (J f)) hc
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, J.symm_apply_apply] at hh
    simpa only [heat, graphHeat, ite_eq_left ht] using hh
  · simp [heat, graphHeat, ht]

end SigmaModel.PointLimit








