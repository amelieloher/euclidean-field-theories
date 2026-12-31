module

public import SigmaModel.Statements.Model.Closable
public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Count

/-!
# The dense domain for ModelClosable

The closed gradient of L213–L226 and L7400 starts from ambient-smooth
cylinder functions. Spin polynomials give a dense domain.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ModelClosable

variable {ι : Type*} {n : ℕ}

/-- A cylinder with smooth ambient extension is continuous on the spin product. -/
theorem continuous_val (F : LocalFun ι n) : Continuous F.val :=
  F.smooth.continuous.comp (continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply (x : ι)))

/-- The projected derivative is continuous at each site. -/
theorem continuous_grad (F : LocalFun ι n) (x : ι) : Continuous (fun q => F.grad q x) := by
  classical
  have ha (i : Fin n) : Continuous (fun q => F.ambGrad q x i) := by
    by_cases hx : x ∈ F.sites
    · simp only [LocalFun.ambGrad, hx, dite_true]
      exact ((F.smooth.continuous_fderiv (by simp)).comp (continuous_pi fun y =>
        continuous_subtype_val.comp (continuous_apply (y : ι)))).clm_apply continuous_const
    · simpa only [LocalFun.ambGrad, hx, dite_false] using
        (continuous_const : Continuous (fun _ : Config ι n => (0 : ℂ)))
  have hq (i : Fin n) : Continuous fun q : Config ι n => (((q x : Amb n) i : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp
      (continuous_subtype_val.comp (continuous_apply x)))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (ha i).sub
    ((hq i).mul (continuous_finsetSum _ fun j _ => (hq j).mul (ha j))))

private theorem grad_eq_zero (F : LocalFun ι n) (q : Config ι n) {x : ι}
    (hx : x ∉ F.sites) : F.grad q x = 0 := by
  ext i
  simp [LocalFun.grad, LocalFun.ambGrad, hx]

variable [Countable ι]

private theorem memLp_val (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (F : LocalFun ι n) : MemLp F.val 2 μ :=
  (continuous_val F).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

private theorem memLp_grad (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (F : LocalFun ι n) : MemLp (fun p : Config ι n × ι => F.grad p.1 p.2) 2
      (μ.prod Measure.count) := by
  classical
  let S : Set (Config ι n × ι) := Set.univ ×ˢ (F.sites : Set ι)
  have hS : MeasurableSet S := MeasurableSet.univ.prod F.sites.measurableSet
  have hmass : (μ.prod Measure.count) S < ∞ := by
    rw [show S = Set.univ ×ˢ (F.sites : Set ι) from rfl, Measure.prod_prod,
      Measure.count_apply_finset]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.natCast_lt_top _)
  let : IsFiniteMeasure ((μ.prod Measure.count).restrict S) := ⟨by simpa using hmass⟩
  have hmeas : Measurable (fun p : Config ι n × ι => F.grad p.1 p.2) :=
    measurable_from_prod_countable_left fun x => (continuous_grad F x).measurable
  have hc : Continuous (fun q : Config ι n => ∑ x ∈ F.sites, ‖F.grad q x‖) :=
    continuous_finsetSum _ fun x _ => (continuous_grad F x).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hB (q : Config ι n) (x : ι) : ‖F.grad q x‖ ≤ |C| := by
    by_cases hx : x ∈ F.sites
    · exact (Finset.single_le_sum (fun y _ => norm_nonneg (F.grad q y)) hx).trans
        ((le_abs_self _).trans ((hC q trivial).trans (le_abs_self _)))
    · simp [grad_eq_zero F q hx]
  have hLp := MemLp.of_bound
    (μ := (μ.prod Measure.count).restrict S) (p := 2)
    hmeas.aestronglyMeasurable |C| (.of_forall fun p => hB p.1 p.2)
  have hInd : MemLp (S.indicator fun p : Config ι n × ι => F.grad p.1 p.2) 2
      (μ.prod Measure.count) := (memLp_indicator_iff_restrict hS).2 hLp
  refine (memLp_congr_ae (.of_forall fun p => ?_)).mp hInd
  by_cases hp : p.2 ∈ F.sites
  · exact Set.indicator_of_mem (show p ∈ S from ⟨trivial, hp⟩) _
  · rw [Set.indicator_of_notMem (show p ∉ S from fun h => hp h.2), grad_eq_zero F _ hp]

private noncomputable def polynomialLocal (I : Finset ι)
    (p : MvPolynomial (I × Fin n) ℂ) : LocalFun ι n where
  sites := I
  toFun u := p.eval (fun j : I × Fin n => (((u j.1) j.2 : ℝ) : ℂ))
  smooth := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
    | add p r hp hr => simpa only [map_add] using hp.add hr
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (Complex.ofRealCLM.contDiff.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j.2).contDiff.comp
          (show (I → Amb n) →L[ℝ] Amb n from ContinuousLinearMap.proj j.1).contDiff))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem dense_local (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    DenseRange (fun F : LocalFun ι n => (memLp_val μ F).toLp F.val) := by
  intro f
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨I, r, hr⟩ := Bg.PolyDense.proof ι ℂ n μ f (Lp.memLp f) ε hε
  let F := polynomialLocal I r
  refine ⟨(memLp_val μ F).toLp F.val, ⟨F, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, Lp.norm_def]
  apply ENNReal.toReal_lt_of_lt_ofReal
  exact hr.trans_eq' (eLpNorm_congr_ae (by
      filter_upwards [Lp.coeFn_sub ((memLp_val μ F).toLp F.val) f,
        (memLp_val μ F).coeFn_toLp] with q hq hF
      simp only [Pi.sub_apply] at hq
      rw [hq, hF]
      rfl))

/-- The graph domain contains the dense set of smooth cylinders. -/
theorem dense_domain (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    Dense {f : FunL2 μ | ∃ d : FormL2 μ, WithLp.toLp 2 (f, d) ∈ gradGraph μ} := by
  refine (dense_local μ).mono ?_
  rintro _ ⟨F, rfl⟩
  refine ⟨(memLp_grad μ F).toLp _, Submodule.le_topologicalClosure _
    (Submodule.subset_span ?_)⟩
  exact ⟨F, (memLp_val μ F).coeFn_toLp, (memLp_grad μ F).coeFn_toLp⟩

private theorem dirac_product_le (μ : Measure (Config ι n)) (x : ι) :
    μ.prod (Measure.dirac x) ≤ μ.prod Measure.count := by
  apply Measure.prod_mono le_rfl
  have he := Measure.restrict_singleton (Measure.count : Measure ι) x
  rw [Measure.count_singleton, one_smul] at he
  rw [← he]
  exact Measure.restrict_le_self

omit [MeasurableSingletonClass ι] in
private theorem site_preserving (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (x : ι) :
    MeasurePreserving (fun q => (q, x)) μ (μ.prod (Measure.dirac x)) :=
  ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac x).symm⟩

private theorem memLp_slice {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (x : ι) (d : FormL2 μ) : MemLp (fun q => d (q, x)) 2 μ :=
  ((Lp.memLp d).mono_measure (dirac_product_le μ x)).comp_measurePreserving
    (site_preserving μ x)

private theorem ae_slice {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (x : ι) {f g : Config ι n × ι → EuclideanSpace ℂ (Fin n)}
    (h : f =ᵐ[μ.prod Measure.count] g) : (fun q => f (q, x)) =ᵐ[μ] fun q => g (q, x) :=
  (site_preserving μ x).quasiMeasurePreserving.tendsto_ae.eventually
    (h.filter_mono (ae_mono (dirac_product_le μ x)))

private noncomputable def slice (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (x : ι) :
    FormL2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin n)) 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun d => (memLp_slice x d).toLp _
      map_add' := fun d e => by
        apply Lp.ext
        filter_upwards [(memLp_slice x (d + e)).coeFn_toLp, (memLp_slice x d).coeFn_toLp,
          (memLp_slice x e).coeFn_toLp, ae_slice x (Lp.coeFn_add d e),
          Lp.coeFn_add ((memLp_slice x d).toLp _) ((memLp_slice x e).toLp _)]
          with q ha hd he hde h
        exact ha.trans (hde.trans (by simpa only [Pi.add_apply, hd, he] using h.symm))
      map_smul' := fun c d => by
        apply Lp.ext
        filter_upwards [(memLp_slice x (c • d)).coeFn_toLp, (memLp_slice x d).coeFn_toLp,
          ae_slice x (Lp.coeFn_smul c d), Lp.coeFn_smul c ((memLp_slice x d).toLp _)]
          with q hc hd hcd h
        exact hc.trans (hcd.trans (by
          simpa only [RingHom.id_apply, Pi.smul_apply, hd] using h.symm)) } 1
    (fun d => by
      change ‖(memLp_slice x d).toLp _‖ ≤ 1 * ‖d‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_slice x d).coeFn_toLp]
      have hM := (Lp.memLp d).mono_measure (dirac_product_le μ x)
      rw [show (fun q => d (q, x)) = d ∘ (fun q => (q, x)) from rfl,
        eLpNorm_comp_measurePreserving hM.aestronglyMeasurable (site_preserving μ x)]
      exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp d).eLpNorm_lt_top)
        (eLpNorm_mono_measure _ (dirac_product_le μ x)))

private noncomputable def component (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (x : ι) (i : Fin n) : FormL2 μ →L[ℂ] FunL2 μ :=
  ((PiLp.proj 2 (fun _ : Fin n => ℂ) i).compLpL 2 μ).comp (slice μ x)

private theorem component_ae (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (x : ι) (i : Fin n) (d : FormL2 μ) :
    component μ x i d =ᵐ[μ] fun q => d (q, x) i := by
  filter_upwards [(PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) i).coeFn_compLpL
    (p := 2) (μ := μ) (slice μ x d), (memLp_slice x d).coeFn_toLp] with q h hq
  exact h.trans (congrArg _ hq)

private theorem zero_of_component (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (d : FormL2 μ) (hd : ∀ x i, component μ x i d = 0) : d = 0 := by
  have hx (x : ι) : ∀ᵐ q ∂μ, d (q, x) = 0 := by
    have hi (i : Fin n) := (component_ae μ x i d).symm.trans ((hd x i).symm ▸
      (Lp.coeFn_zero ℂ 2 μ))
    filter_upwards [ae_all_iff.mpr hi] with q hq
    ext i
    exact hq i
  apply Lp.ext
  refine (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  have hcount : (Measure.count : Measure ι) = Measure.sum (fun x => Measure.dirac x) := by
    simpa only [Measure.count_singleton, one_smul] using
      (Measure.sum_smul_dirac (Measure.count : Measure ι)).symm
  let g : Config ι n × ι → EuclideanSpace ℂ (Fin n) := d
  change g =ᵐ[μ.prod Measure.count] 0
  rw [hcount, Measure.prod_sum_right]
  refine Measure.ae_sum_iff.mpr fun x => ?_
  rw [Measure.prod_dirac]
  have hEmb : MeasurableEmbedding (fun q : Config ι n => (q, x)) := by
    refine ⟨fun a b h => congrArg Prod.fst h, measurable_id.prodMk measurable_const, ?_⟩
    intro s hs
    rw [show (fun q : Config ι n => (q, x)) '' s = s ×ˢ {x} by ext p; aesop]
    exact hs.prod (measurableSet_singleton x)
  exact hEmb.ae_map_iff.mpr (hx x)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem inner_eq_integral_of_ae {μ : Measure (Config ι n)}
    {a b : FunL2 μ} {f g : Config ι n → ℂ} (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g) :
    ⟪a, b⟫_ℂ = ∫ q, star (f q) * g q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with q hq hr
  rw [hq, hr, RCLike.inner_apply']
  rfl

/-- Coordinatewise integration by parts on smooth cylinders implies closability. -/
theorem of_coordinate_ibp (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (h : ∀ (x : ι) (i : Fin n) (H : LocalFun ι n), ∃ b : Config ι n → ℂ,
      Continuous b ∧ ∀ F : LocalFun ι n,
        (∫ q, star (H.val q) * F.grad q x i ∂μ) = ∫ q, star (b q) * F.val q ∂μ) :
    Bg.Spectrum.IsClosedGraph (gradGraph μ) := by
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_, dense_domain μ⟩
  intro d hd
  apply zero_of_component μ d
  intro x i
  suffices ∀ a : FunL2 μ, ⟪a, component μ x i d⟫_ℂ = 0 by
    simpa using this (component μ x i d)
  intro a
  have hClosed : IsClosed {v : FunL2 μ | ⟪v, component μ x i d⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal ?_ hClosed (dense_local μ a)
  rintro _ ⟨H, rfl⟩
  obtain ⟨b, hb, hIBP⟩ := h x i H
  let bL := (hb.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (HasCompactSupport.of_compactSpace _)).toLp b
  let T : WithLp 2 (FunL2 μ × FormL2 μ) →L[ℂ] ℂ :=
    ((innerSL ℂ ((memLp_val μ H).toLp H.val)).comp
      ((component μ x i).comp (WithLp.sndL 2 ℂ _ _))) -
    (innerSL ℂ bL).comp (WithLp.fstL 2 ℂ _ _)
  have hker : gradGraph μ ≤ (T : _ →ₗ[ℂ] ℂ).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) T.isClosed_ker
    rintro p ⟨F, hF, hD⟩
    change ⟪(memLp_val μ H).toLp H.val, component μ x i p.snd⟫_ℂ - ⟪bL, p.fst⟫_ℂ = 0
    rw [sub_eq_zero]
    have hc := (component_ae μ x i p.snd).trans
      ((ae_slice x hD).mono fun _ hq => congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) hq)
    rw [inner_eq_integral_of_ae (memLp_val μ H).coeFn_toLp hc,
      inner_eq_integral_of_ae (MemLp.coeFn_toLp _) hF]
    exact hIBP F
  have hzero := hker hd
  change ⟪(memLp_val μ H).toLp H.val, component μ x i d⟫_ℂ - ⟪bL, 0⟫_ℂ = 0 at hzero
  simpa only [Set.mem_ofPred_eq, inner_zero_right, sub_zero] using hzero

end SigmaModel.ModelClosable
