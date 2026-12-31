module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Range.Local.Average
public import SigmaModel.Proofs.Point.WaveLocal.CountingSlice

/-!
# Averages of functions of finitely many spins (P2:L6525–L6528)

The square integrable functions of the spins in a finite set are a closed subspace, the range of the
isometry from the marginal law. So a time average of such functions is one of them.
-/

public section

open MeasureTheory

namespace SigmaModel.RangeLocal

variable {ι : Type*} {n : ℕ} {μ : Measure (Config ι n)}

/-- Pullback of functions from the marginal law of the spins in `J`. -/
noncomputable def cylinderMap (μ : Measure (Config ι n)) (J : Finset ι) :
    FunL2 (μ.map J.restrict) →ₗᵢ[ℂ] FunL2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ J.restrict (J.measurable_restrict.measurePreserving μ)

theorem cylinderMap_ae (J : Finset ι) (f : FunL2 (μ.map J.restrict)) :
    cylinderMap μ J f =ᵐ[μ] fun q => f (J.restrict q) :=
  Lp.coeFn_compMeasurePreserving f (J.measurable_restrict.measurePreserving μ)

theorem rangeSupported_iff (J : Finset ι) (f : FunL2 μ) :
    RangeSupported J f ↔ f ∈ LinearMap.range (cylinderMap μ J).toLinearMap := by
  constructor
  · rintro ⟨F, hF, hf⟩
    have hm : MemLp F 2 (μ.map J.restrict) :=
      (memLp_map_measure_iff hF.aestronglyMeasurable J.measurable_restrict.aemeasurable).2
        ((memLp_congr_ae hf).1 (Lp.memLp f))
    refine ⟨hm.toLp F, Lp.ext ?_⟩
    refine (cylinderMap_ae J _).trans ?_
    filter_upwards [ae_of_ae_map J.measurable_restrict.aemeasurable hm.coeFn_toLp, hf] with q h1 h2
    rw [h1, h2]
  · rintro ⟨g, rfl⟩
    exact ⟨g, (Lp.stronglyMeasurable g).measurable, cylinderMap_ae J g⟩

theorem rangeSupported_integral {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsFiniteMeasure ρ]
    {J : Finset ι} {f : S → FunL2 μ} (hi : Integrable f ρ) (hf : ∀ᵐ s ∂ρ, RangeSupported J (f s)) :
    RangeSupported J (∫ s, f s ∂ρ) := by
  rw [rangeSupported_iff]
  refine integral_mem_submodule ?_ (hf.mono fun s h => (rangeSupported_iff J _).1 h) hi
  have h : (LinearMap.range (cylinderMap μ J).toLinearMap : Set (FunL2 μ)) = Set.range (cylinderMap μ J) := by
    ext; simp
  rw [h]
  exact (cylinderMap μ J).isometry.isClosedEmbedding.isClosed_range

theorem rangeSupported_smul {J : Finset ι} (c : ℂ) {f : FunL2 μ} (hf : RangeSupported J f) :
    RangeSupported J (c • f) := by
  rw [rangeSupported_iff] at hf ⊢
  exact Submodule.smul_mem _ c hf

theorem rangeSupported_sub {J : Finset ι} {f f' : FunL2 μ} (hf : RangeSupported J f)
    (hf' : RangeSupported J f') : RangeSupported J (f - f') := by
  rw [rangeSupported_iff] at hf hf' ⊢
  exact Submodule.sub_mem _ hf hf'

theorem rangeSupported_mono {I J : Finset ι} (h : I ⊆ J) {f : FunL2 μ} (hf : RangeSupported I f) :
    RangeSupported J f := by
  obtain ⟨F, hF, hf⟩ := hf
  exact ⟨fun q => F fun x => q ⟨x, h x.2⟩,
    hF.comp (measurable_pi_iff.2 fun x => measurable_pi_apply (⟨x, h x.2⟩ : J)), hf⟩

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [SFinite μ]

theorem component_memLp (x : ι) (i : Fin n) (d : FormL2 μ) : MemLp (fun q => d (q, x) i) 2 μ :=
  (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).comp_memLp'
    (countingSlice_memLp x (Lp.memLp d))

omit [MeasurableSingletonClass ι] [SFinite μ] in
/-- An almost sure property of fields holds at every site. -/
theorem ae_site (x : ι) {p : Config ι n × ι → Prop} (h : ∀ᵐ z ∂μ.prod Measure.count, p z) :
    ∀ᵐ q ∂μ, p (q, x) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ hq => Measure.ae_count_iff.1 hq x

/-- The component at a site and a coordinate, as a bounded map. -/
noncomputable def formComponent (μ : Measure (Config ι n)) [SFinite μ] (x : ι) (i : Fin n) :
    FormL2 μ →L[ℂ] FunL2 μ :=
  LinearMap.mkContinuous
    { toFun := fun d => (component_memLp x i d).toLp _
      map_add' := fun d e => by
        apply Lp.ext
        filter_upwards [(component_memLp x i (d + e)).coeFn_toLp, (component_memLp x i d).coeFn_toLp,
          (component_memLp x i e).coeFn_toLp, ae_site x (Lp.coeFn_add d e),
          Lp.coeFn_add ((component_memLp x i d).toLp _) ((component_memLp x i e).toLp _)]
          with q ha hd he hde h
        rw [ha, h, Pi.add_apply, hd, he, hde]
        rfl
      map_smul' := fun c d => by
        apply Lp.ext
        filter_upwards [(component_memLp x i (c • d)).coeFn_toLp, (component_memLp x i d).coeFn_toLp,
          ae_site x (Lp.coeFn_smul c d), Lp.coeFn_smul c ((component_memLp x i d).toLp _)]
          with q hc hd hcd h
        rw [hc, RingHom.id_apply, h, Pi.smul_apply, hd, hcd]
        rfl } 1
    (fun d => by
      change ‖(component_memLp x i d).toLp _‖ ≤ 1 * ‖d‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp d).eLpNorm_ne_top ?_
      have h1 : eLpNorm (fun q => d (q, x) i) 2 μ ≤ eLpNorm (fun q => d (q, x)) 2 μ :=
        eLpNorm_mono (component_memLp x i d).aestronglyMeasurable fun q => PiLp.norm_apply_le _ i
      refine h1.trans ?_
      have hle : μ.prod (Measure.dirac x) ≤ μ.prod Measure.count := by
        apply Measure.prod_mono le_rfl
        have he := Measure.restrict_singleton (Measure.count : Measure ι) x
        rw [Measure.count_singleton, one_smul] at he
        rw [← he]
        exact Measure.restrict_le_self
      have hp : MeasurePreserving (fun q => (q, x)) μ (μ.prod (Measure.dirac x)) :=
        ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac x).symm⟩
      have h2 := eLpNorm_comp_measurePreserving (p := 2)
        ((Lp.aestronglyMeasurable d).mono_measure hle) hp
      exact h2.trans_le (eLpNorm_mono_measure _ hle))

theorem formComponent_ae (x : ι) (i : Fin n) (d : FormL2 μ) :
    formComponent μ x i d =ᵐ[μ] fun q => d (q, x) i :=
  (component_memLp x i d).coeFn_toLp

end SigmaModel.RangeLocal
