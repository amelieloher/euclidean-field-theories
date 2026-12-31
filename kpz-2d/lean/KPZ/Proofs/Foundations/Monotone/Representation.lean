module

public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Noise.PointwiseConvergence
import KPZ.Proofs.Foundations.Noise.UniformConvergence
import KPZ.Proofs.Foundations.Profile.PathProfile
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Kernel.MeasurableLIntegral
import KPZ.Proofs.Common.Noise

/-! # Countable representation of path mass

Expand the path profile of Section 8.2 in the Hilbert space of functions
supported in the active slab.
Uniform convergence on smooth endpoint families and regularity identify the series
along each centred bridge before integration against the random endpoint law.
-/

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace KPZ

open Foundations.Noise Foundations.Measurability

variable {l : ℝ≥0∞} {S : Set (ℝ × Plane)}

/-- `restrictTest S` as a continuous linear map, for measurable `S`. -/
private noncomputable def restrictCLM (S : Set (ℝ × Plane)) (hS : MeasurableSet S) :
    NoiseSpace l →L[ℝ] NoiseSpace l :=
  LinearMap.mkContinuous
    { toFun := restrictTest S
      map_add' := KPZ.restrictTest_add hS
      map_smul' := KPZ.restrictTest_smul hS } 1 fun h => by
    simpa using KPZ.norm_restrictTest_le hS h

private theorem exists_slab_system (hS : MeasurableSet S) :
    ∃ e : ℕ → NoiseSpace l,
      Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i) ∧
      (∀ k, ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → e k p = 0) ∧
      ∀ h : NoiseSpace l, (∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → h p = 0) →
        HasSum (fun i => ⟪e i, h⟫_ℝ • e i) h := by
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (NoiseSpace l) := Lp.SecondCountableTopology
  let T := restrictCLM (l := l) Sᶜ hS.compl
  let V := T.ker
  let : CompleteSpace V := T.isClosed_ker.completeSpace_coe
  have hV (h : NoiseSpace l) : h ∈ V ↔ ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → h p = 0 := by
    change restrictTest Sᶜ h = 0 ↔ _
    constructor
    · intro he
      filter_upwards [KPZ.restrictTest_ae hS.compl h, Lp.coeFn_zero (E := ℝ)
        (p := 2) (μ := spaceTimeMeasure l)] with p hp hz hout
      rw [he, hz, Set.indicator_of_mem (show p ∈ Sᶜ from hout)] at hp
      exact hp.symm
    · intro hs
      apply Lp.ext
      filter_upwards [KPZ.restrictTest_ae hS.compl h, hs, Lp.coeFn_zero (E := ℝ)
        (p := 2) (μ := spaceTimeMeasure l)] with p hp hh hz
      rw [hp, hz, Pi.zero_apply]
      by_cases hmem : p ∈ Sᶜ
      · rw [Set.indicator_of_mem hmem, hh hmem]
      · rw [Set.indicator_of_notMem hmem]
  obtain ⟨e, he, hd⟩ := exists_dense_orthonormal_nonzero (H := V)
  let a (i : ℕ) : NoiseSpace l := e i
  have ha (i : ℕ) : a i ≠ 0 ↔ e i ≠ 0 := by
    simp [a]
  refine ⟨a, ?_, fun k => (hV (a k)).1 (e k).property, ?_⟩
  · rw [orthonormal_iff_ite]
    rw [orthonormal_iff_ite] at he
    intro i j
    let i' : {i | e i ≠ 0} := ⟨i, (ha i).1 i.property⟩
    let j' : {i | e i ≠ 0} := ⟨j, (ha j).1 j.property⟩
    have hij : (i' = j') ↔ i = j := by
      constructor
      · intro hh
        exact Subtype.ext (congrArg (fun x : {i | e i ≠ 0} => x.val) hh)
      · intro hh
        exact Subtype.ext (congrArg (fun x : {i | a i ≠ 0} => x.val) hh)
    have hh := he i' j'
    simpa only [hij, Submodule.coe_inner V] using hh
  · intro h hh
    let h' : V := ⟨h, (hV h).2 hh⟩
    exact (hasSum_inner_smul_of_dense he hd h').mapL V.subtypeL

private noncomputable def expansion (e : ℕ → NoiseSpace l) (h : NoiseSpace l)
    (c : ℕ → ℝ) : ℝ :=
  open Classical in
  if ∃ a, Tendsto (fun n => seriesPartial e (fun i (c : ℕ → ℝ) => c i) n h c) atTop (𝓝 a)
  then seriesVersion e (fun i (c : ℕ → ℝ) => c i) h c else 0

private theorem expansion_eq {e : ℕ → NoiseSpace l} {h : NoiseSpace l} {c : ℕ → ℝ} {a : ℝ}
    (ha : Tendsto (fun n => seriesPartial e (fun i (c : ℕ → ℝ) => c i) n h c)
      atTop (𝓝 a)) : expansion e h c = a := by
  rw [expansion, ite_eq_left ⟨a, ha⟩, seriesVersion_eq ha]

private theorem measurable_expansion (e : ℕ → NoiseSpace l) :
    Measurable fun p : NoiseSpace l × (ℕ → ℝ) => expansion e p.1 p.2 := by
  classical
  exact Measurable.ite (measurableSet_exists_tendsto
    (measurable_seriesPartial e fun i => measurable_pi_apply i))
    (measurable_seriesVersion e fun i => measurable_pi_apply i) measurable_const

private theorem expansion_shift (e : ℕ → NoiseSpace l) (h f : NoiseSpace l)
    (hs : HasSum (fun i => ⟪e i, h⟫_ℝ • e i) h) (c : ℕ → ℝ)
    (hn : 0 ≤ ⟪f, h⟫_ℝ) :
    expansion e h c ≤ expansion e h (fun i => c i + ⟪f, e i⟫_ℝ) := by
  classical
  let u := fun n => seriesPartial e (fun i (c : ℕ → ℝ) => c i) n h c
  let v := fun n => ∑ i ∈ Finset.range n, ⟪e i, h⟫_ℝ * ⟪f, e i⟫_ℝ
  have hv : Tendsto v atTop (𝓝 ⟪f, h⟫_ℝ) := by
    simpa only [v, map_smul, smul_eq_mul, innerSL_apply_apply] using (hs.mapL (innerSL ℝ f)).tendsto_sum_nat
  have he (n : ℕ) : seriesPartial e (fun i (c : ℕ → ℝ) => c i) n h
      (fun i => c i + ⟪f, e i⟫_ℝ) = u n + v n := by
    simp only [u, v, seriesPartial, mul_add, Finset.sum_add_distrib]
  by_cases hu : ∃ a, Tendsto u atTop (𝓝 a)
  · obtain ⟨a, ha⟩ := hu
    rw [expansion_eq ha, expansion_eq (by simpa only [he] using ha.add hv)]
    exact le_add_of_nonneg_right hn
  · have huv : ¬ ∃ a, Tendsto (fun n => u n + v n) atTop (𝓝 a) := by
      rintro ⟨a, ha⟩
      exact hu ⟨_, by simpa only [add_sub_cancel_right] using ha.sub hv⟩
    unfold u at hu
    simp only [expansion, he, ite_eq_right hu, ite_eq_right huv, le_refl]

private theorem ae_expansion_eq_on_family {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {e : ℕ → NoiseSpace l} (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    {n : ℕ} {g : (Fin n → ℝ) → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : ∀ a, HasSum (fun i => ⟪e i, g a⟫_ℝ • e i) (g a)) :
    ∀ᵐ ω ∂P, ∀ a, expansion e (g a) (fun k => ξ (e k) ω) = ξ (g a) ω := by
  have hpt := ae_all_iff.2 fun k : ℕ =>
    seriesVersion_ae_eq_of_hasSum hξ.toIsWhiteNoise (orthogonal_of_orthonormal_nonzero he)
      (hs (denseSeq (Fin n → ℝ) k))
  filter_upwards [hpt, hξ.continuous_smooth n g hg,
    ae_tendstoLocallyUniformly_seriesPartial hξ.toIsWhiteNoise he hg] with ω hω hcont hlim
  have hc : Continuous fun a => seriesVersion e (ξ ∘ e) (g a) ω := by
    apply hlim.continuous
    apply Eventually.frequently
    exact Eventually.of_forall fun N => by
      unfold seriesPartial
      exact continuous_finsetSum _ fun i _ =>
        ((innerSL ℝ (e i)).continuous.comp hg.continuous).mul continuous_const
  have hd : Set.range (denseSeq (Fin n → ℝ)) ⊆
      {a | seriesVersion e (ξ ∘ e) (g a) ω = ξ (g a) ω} := by
    rintro _ ⟨k, rfl⟩
    exact hω k
  intro a
  have hval := closure_minimal hd (isClosed_eq hc hcont) ((denseRange_denseSeq _) a)
  have ht := (hlim.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ a)
  exact (expansion_eq (show Tendsto
    (fun N => seriesPartial e (fun i (c : ℕ → ℝ) => c i) N (g a) (fun i => ξ (e i) ω))
    atTop (𝓝 (seriesVersion e (ξ ∘ e) (g a) ω)) from ht)).trans hval

private theorem profile_ae {η : Mollifier} {d v : ℝ} {J : Set ℝ} {X : Path}
    (hm : MemLp (pathProfileFun η d v l J X) 2 (spaceTimeMeasure l)) :
    ⇑(pathProfile η d v l J X) =ᵐ[spaceTimeMeasure l] pathProfileFun η d v l J X := by
  classical
  rw [pathProfile, dite_eq_left hm]
  exact MemLp.coeFn_toLp hm

private theorem profile_nonneg (η : Mollifier) (d v : ℝ) (J : Set ℝ) (X : Path) (p : ℝ × Plane) :
    0 ≤ pathProfileFun η d v l J X p := by
  unfold pathProfileFun
  have hi : 0 ≤ J.indicator (1 : ℝ → ℝ) p.1 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hi) ?_
  unfold periodize
  exact tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (η.nonneg _)

private theorem ae_comm_kernel {Ω B Y : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace Y] {P : Measure Ω} [SFinite P] {μ : Measure B} [SFinite μ]
    {κ : Kernel Ω Y} [IsSFiniteKernel κ] {D : (Ω × B) × Y → Prop}
    (hm : MeasurableSet {p | D p})
    (ha : ∀ b, ∀ᵐ ω ∂P, ∀ y, D ((ω, b), y)) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂κ ω, ∀ᵐ b ∂μ, D ((ω, b), y) := by
  let κ' : Kernel (Ω × B) Y := κ.comap Prod.fst measurable_fst
  have hme : MeasurableSet {p : Ω × B | ∀ᵐ y ∂κ p.1, D (p, y)} := by
    have hh := Kernel.measurable_kernel_prodMk_left (κ := κ') hm.compl
    convert hh (measurableSet_singleton (0 : ℝ≥0∞)) using 1
    ext p
    change (∀ᵐ y ∂κ p.1, D (p, y)) ↔ κ' p {y | ¬ D (p, y)} = 0
    rw [Kernel.comap_apply]
    rfl
  have h₁ : ∀ᵐ ω ∂P, ∀ᵐ b ∂μ, ∀ᵐ y ∂κ ω, D ((ω, b), y) :=
    (Measure.ae_ae_comm hme).2 (ae_of_all _ fun b => (ha b).mono fun _ hw => ae_of_all _ hw)
  filter_upwards [h₁] with ω hω
  have hsection : MeasurableSet {p : B × Y | D ((ω, p.1), p.2)} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hm
  exact (Measure.ae_ae_comm hsection).1 hω

private abbrev Coordinates := ℕ → ℝ
private abbrev CenteredPath := C(unitInterval, Plane)
private abbrev Endpoints := Plane × Plane

private theorem ae_expansion_eq_on_endpoints {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {e : ℕ → NoiseSpace l} (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    {g : Endpoints → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : ∀ a, HasSum (fun i => ⟪e i, g a⟫_ℝ • e i) (g a)) :
    ∀ᵐ ω ∂P, ∀ a, expansion e (g a) (fun k => ξ (e k) ω) = ξ (g a) ω := by
  let L : (Fin 4 → ℝ) ≃L[ℝ] Endpoints := ContinuousLinearEquiv.ofFinrankEq (by
    unfold Endpoints
    simp only [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin])
  filter_upwards [ae_expansion_eq_on_family hξ he (hg.comp L.toContinuousLinearMap.contDiff)
    (fun u => hs (L u))] with ω hω
  intro y
  obtain ⟨u, rfl⟩ := L.surjective y
  exact hω u

private theorem measurableSet_evaluations_eq {Ω B Y H C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace H] [MeasurableSpace C]
    {ξ : H × Ω → ℝ} (hξ : Measurable ξ)
    {F : H × C → ℝ} (hF : Measurable F) {c : Ω → C} (hc : Measurable c)
    {g : Y × B → H} (hg : Measurable g) :
    MeasurableSet {p : (Ω × B) × Y |
      F (g (p.2, p.1.2), c p.1.1) = ξ (g (p.2, p.1.2), p.1.1)} := by
  have hq : Measurable (fun p : (Ω × B) × Y => g (p.2, p.1.2)) :=
    hg.comp (measurable_snd.prodMk measurable_fst.snd)
  have hω : Measurable (fun p : (Ω × B) × Y => p.1.1) := measurable_fst.fst
  exact measurableSet_eq_fun (hF.comp (hq.prodMk (hc.comp hω))) (hξ.comp (hq.prodMk hω))

public theorem pathMassRepresentation : PathMassRepresentation.Stmt := by
  classical
  intro η d v l hd hv hdl I s t _ hI hb E _ κ _ G hG
  let J := I ∩ Set.Icc s t
  have hJ : MeasurableSet J := hI.inter measurableSet_Icc
  have hbJ : Bornology.IsBounded J := hb.subset Set.inter_subset_left
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let H := pathProfile η d v l J
  obtain ⟨hm, hc, _, _, hsmooth⟩ := Foundations.pathProfile η d v l hd hv hl J hJ hbJ.measure_lt_top
  obtain ⟨e, he, heS, heSum⟩ := exists_slab_system (l := l) (hJ.prod MeasurableSet.univ)
  have hsum (X : Path) : HasSum (fun i => ⟪e i, H X⟫_ℝ • e i) (H X) := by
    apply heSum
    filter_upwards [profile_ae (hm X)] with p hp hout
    rw [hp]
    have hj : p.1 ∉ J := fun h => hout ⟨h, Set.mem_univ _⟩
    simp only [pathProfileFun, Set.indicator_of_notMem hj, mul_zero, zero_mul]
  let a := pairPotential η d v 0 * (volume J).toReal / 2
  let W : Coordinates × Path → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (expansion e (H p.2) p.1 - a))
  have hW : Measurable W :=
    (((measurable_expansion e).comp ((hc.measurable.comp measurable_snd).prodMk measurable_fst)
      ).sub_const a).exp.ennreal_ofReal
  let φ : E × Coordinates → ℝ≥0∞ := fun p =>
    ∫⁻ y, ∫⁻ X, G (p.1, X) * W (p.2, X) ∂bridge s t y.1 y.2 ∂κ p.1
  let K : Kernel (E × Coordinates) Endpoints := κ.comap Prod.fst measurable_fst
  have hφ : Measurable φ := by
    apply Measurable.lintegral_kernel_prod_right (κ := K)
    have hbody : Measurable fun q : ((Plane × Plane) × (E × Coordinates)) × Path =>
        G (q.1.2.1, q.2) * W (q.1.2.2, q.2) :=
      (hG.comp (measurable_fst.snd.fst.prodMk measurable_snd)).mul
        (hW.comp (measurable_fst.snd.snd.prodMk measurable_snd))
    exact (measurable_lintegral_bridge s t hbody).comp measurable_swap
  refine ⟨e, φ, heS, hφ, ?_, ?_⟩
  · intro z c f hf
    apply lintegral_mono
    intro y
    apply lintegral_mono
    intro X
    have hn : 0 ≤ ⟪f, H X⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_nonneg_of_ae
      filter_upwards [hf, profile_ae (hm X)] with p hp hp'
      rw [hp']
      exact mul_nonneg (profile_nonneg η d v J X p) hp
    have hle : W (c, X) ≤ W ((fun k => c k + ⟪f, e k⟫_ℝ), X) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (sub_le_sub_right (expansion_shift e (H X) f (hsum X) c hn) a))
    change G (z, X) * W (c, X) ≤ G (z, X) * W ((fun k => c k + ⟪f, e k⟫_ℝ), X)
    gcongr
  · intro Ω _ P _ ξ hξ Z hZ
    let X : Endpoints × CenteredPath → Path := fun p => bridgePath s t p.1.1 p.1.2 p.2
    have hX : Measurable X := measurable_bridgePath s t
    let c (ω : Ω) : ℕ → ℝ := fun k => ξ (e k) ω
    let family (p : Endpoints × CenteredPath) := H (X p)
    have hfix (b : CenteredPath) : ∀ᵐ ω ∂P, ∀ y,
        expansion e (family (y, b)) (c ω) = ξ (family (y, b)) ω :=
      ae_expansion_eq_on_endpoints hξ he (g := fun y => family (y, b))
        (hsmooth s t b) (fun y => hsum (X (y, b)))
    have hcm : Measurable c := Measurable.of_eval fun k => measurable_eval hξ.toIsWhiteNoise _
    have hfm : Measurable family := hc.measurable.comp hX
    have hD := measurableSet_evaluations_eq hξ.measurable_uncurry (measurable_expansion e) hcm hfm
    have hall := ae_comm_kernel (κ := κ.comap Z hZ) (μ := KPZ.stdBridge) hD hfix
    filter_upwards [hall] with ω hω
    apply lintegral_congr_ae
    change ∀ᵐ y ∂κ (Z ω), _
    filter_upwards [hω] with y hy
    have hXy : Measurable fun b : CenteredPath => X (y, b) := hX.comp measurable_prodMk_left
    have hleft : Measurable fun X : Path => G (Z ω, X) *
        ENNReal.ofReal (weight η d v ξ J X ω) :=
      (hG.comp measurable_prodMk_left).mul
        (measurable_weight_path η hd hv hl hξ.measurable_uncurry hJ hbJ ω).ennreal_ofReal
    have hright : Measurable fun X : Path => G (Z ω, X) * W (c ω, X) :=
      (hG.comp measurable_prodMk_left).mul (hW.comp measurable_prodMk_left)
    rw [bridge, lintegral_map hleft hXy, lintegral_map hright hXy]
    apply lintegral_congr_ae
    filter_upwards [hy] with b hb
    change _ * ENNReal.ofReal (Real.exp (ξ (H (X (y, b))) ω - a)) =
      _ * ENNReal.ofReal (Real.exp (expansion e (H (X (y, b))) (c ω) - a))
    rw [show expansion e (H (X (y, b))) (c ω) = ξ (H (X (y, b))) ω from hb]

end KPZ
