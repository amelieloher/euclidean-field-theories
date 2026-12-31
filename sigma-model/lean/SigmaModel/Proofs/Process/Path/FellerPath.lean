module

public import SigmaModel.Statements.Bg.Process.Path
import MarkovProcess.Kernel.PositiveC0SemigroupFeller
import MarkovProcess.Main
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Feller kernels and continuous path laws

Proves `FellerKernel.Stmt` and `ContinuousKernelPath.Stmt` for the path used at
L225–L226, L462 and L490–L493.


Uses MarkovProcess (Apache-2.0, `LICENSE`), in particular
`MarkovProcess/Kernel/PositiveC0SemigroupFeller.lean` and
`MarkovProcess/Kernel/PositiveC0OperatorKernel.lean` for kernel representation.
Uses `MarkovProcess/Main.lean` for the continuous process and
`MarkovProcess/Path/MeasureIdentification.lean` and
`MarkovProcess/Kernel/FiniteRestrictionIdentification.lean` for uniqueness.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ZeroAtInfty

namespace SigmaModel.Bg

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Continuous functions on a compact space vanish at infinity. -/
private noncomputable def c0Iso : C₀(X, ℝ) ≃ₗᵢ[ℝ] C(X, ℝ) where
  toFun f := f.toContinuousMap
  invFun f := ⟨f, by rw [Filter.cocompact_eq_bot]; exact tendsto_bot⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact f.toBCF.norm_coe_le_norm x
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
        ContinuousMap.norm_coe_le_norm (f.toContinuousMap) x

/-- Transport the Feller operators to the space of functions vanishing at infinity. -/
private noncomputable def libSemigroup (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (hP : IsProcessFeller P) :
    MarkovProcess.Semigroup.StronglyContinuousContractionSemigroup C₀(X, ℝ) where
  operator t := (c0Iso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (P t)).comp
    c0Iso.toContinuousLinearEquiv.toContinuousLinearMap
  operator_zero := by
    ext1 f
    show c0Iso.symm (P 0 (c0Iso f)) = f
    rw [hP.c0.zero]; exact c0Iso.symm_apply_apply f
  operator_add s t := by
    ext1 f
    show c0Iso.symm (P (s + t) (c0Iso f)) =
      c0Iso.symm (P s (c0Iso (c0Iso.symm (P t (c0Iso f)))))
    rw [hP.c0.add, c0Iso.apply_symm_apply]; rfl
  opNorm_le_one t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    show ‖c0Iso.symm (P t (c0Iso f))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, ← c0Iso.norm_map f]
    exact (P t).le_of_opNorm_le (hP.contractive t) _
  continuous_orbit f := c0Iso.symm.continuous.comp (hP.c0.continuous (c0Iso f))

omit [MeasurableSpace X] [BorelSpace X] in
private theorem libSemigroup_positive (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ))
    (hP : IsProcessFeller P) :
    ∀ t, MarkovProcess.PositiveC0OperatorMeasure.IsPositive (libSemigroup P hP t) :=
  fun t f hf x => hP.positive t (c0Iso f) hf x

private noncomputable def representedSemigroup (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ))
    (hP : IsProcessFeller P) : MarkovProcess.SubMarkovKernelSemigroup X :=
  MarkovProcess.PositiveC0SemigroupKernel.kernelSemigroup
    (libSemigroup P hP) (libSemigroup_positive P hP)

private theorem representedSemigroup_integral (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ))
    (hP : IsProcessFeller P) (t : ℝ≥0) (f : C(X, ℝ)) (x : X) :
    ∫ y, f y ∂representedSemigroup P hP t x = P t f x := by
  have h := MarkovProcess.PositiveC0OperatorKernel.integral_kernel
    (libSemigroup P hP t) (libSemigroup_positive P hP t)
    ((libSemigroup P hP).norm_operator_le_one t) x (c0Iso.symm f)
  refine h.trans ?_
  show P t (c0Iso (c0Iso.symm f)) x = _
  rw [c0Iso.apply_symm_apply]

private theorem representedSemigroup_conservative (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ))
    (hP : IsProcessFeller P) : (representedSemigroup P hP).IsConservative := by
  intro t x
  let K := representedSemigroup P hP
  have : IsFiniteMeasure (K t x) :=
    ⟨(K.measure_univ_le_one t x).trans_lt ENNReal.one_lt_top⟩
  have h₁ := representedSemigroup_integral P hP t 1 x
  rw [hP.constant] at h₁
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real] at h₁
  change K t x univ = 1
  rw [← ENNReal.ofReal_toReal (measure_ne_top (K t x) univ), h₁, ENNReal.ofReal_one]

theorem FellerKernel.proof : FellerKernel.Stmt := by
  intro X _ _ _ _ P hP
  let K := representedSemigroup P hP
  exact ⟨fun t => K t, fun t => ⟨fun x => ⟨representedSemigroup_conservative P hP t x⟩⟩,
    K.zero, K.add, fun t f x => (representedSemigroup_integral P hP t f x).symm⟩

private theorem representedSemigroup_fourth_moment
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (hP : IsProcessFeller P) {M : ℝ≥0}
    (hM : ∀ h x, P h (processFourthTest x) x ≤ (M : ℝ) * (h : ℝ) ^ 2) :
    (representedSemigroup P hP).HasKolmogorovMoments 4 2 M := by
  refine ⟨by norm_num, by norm_num, fun h y => ?_⟩
  let K := representedSemigroup P hP
  have : IsFiniteKernel (K h) := (K.isSubMarkovKernel h).isFiniteKernel
  have hedist (z : X) : edist z y ^ (4 : ℝ) = ENNReal.ofReal (processFourthTest y z) := by
    have h₄ : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [← h₄, ENNReal.rpow_natCast, edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    rfl
  have hi : Integrable (fun z => processFourthTest y z) (K h y) :=
    (processFourthTest y).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [hedist]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => pow_nonneg dist_nonneg 4),
    representedSemigroup_integral P hP]
  refine (ENNReal.ofReal_le_ofReal (hM h y)).trans (le_of_eq ?_)
  have h₂ : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [ENNReal.ofReal_mul M.coe_nonneg, ← h₂, ENNReal.rpow_natCast,
    ENNReal.ofReal_pow h.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

private theorem representedSemigroup_integral_complex
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (hP : IsProcessFeller P)
    (t : ℝ≥0) (f : C(X, ℂ)) (x : X) :
    ∫ y, f y ∂representedSemigroup P hP t x = processComplex (P t) f x := by
  let K := representedSemigroup P hP
  have : IsFiniteKernel (K t) := (K.isSubMarkovKernel t).isFiniteKernel
  have hi : Integrable (fun y => f y) (K t x) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_re_add_im hi]
  simp only [processComplex, ContinuousMap.coe_mk]
  rw [← representedSemigroup_integral P hP, ← representedSemigroup_integral P hP, mul_comm]
  rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_processProd (l : List (ℝ≥0 × C(X, ℂ))) (t : ℝ≥0) :
    Continuous fun path : C(ℝ≥0, X) => processProd path t l := by
  induction l generalizing t with
  | nil => exact continuous_const
  | cons a l ih =>
    exact (a.2.continuous.comp (continuous_eval_const t)).mul (ih (t + a.1))

omit [MeasurableSpace X] [BorelSpace X] in
private theorem norm_processProd_le (l : List (ℝ≥0 × C(X, ℂ))) :
    ∃ C : ℝ, ∀ t (path : C(ℝ≥0, X)), ‖processProd path t l‖ ≤ C := by
  induction l with
  | nil => exact ⟨1, fun _ _ => by simp [processProd]⟩
  | cons a l ih =>
    obtain ⟨C, hC⟩ := ih
    exact ⟨‖a.2‖ * C, fun t path => (norm_mul_le _ _).trans
      (mul_le_mul (a.2.norm_coe_le_norm _) (hC _ _) (norm_nonneg _) (norm_nonneg _))⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem integrable_processProd (l : List (ℝ≥0 × C(X, ℂ))) (t : ℝ≥0)
    (ν : Measure (MarkovProcess.ContinuousPath X)) [IsFiniteMeasure ν] :
    Integrable (fun path => processProd path t l) ν := by
  obtain ⟨C, hC⟩ := norm_processProd_le l
  exact Integrable.of_bound (continuous_processProd l t).aestronglyMeasurable C
    (Eventually.of_forall fun path => hC t path)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem processProd_shift (l : List (ℝ≥0 × C(X, ℂ))) (s t : ℝ≥0)
    (path : C(ℝ≥0, X)) :
    processProd path (s + t) l = processProd (MarkovProcess.ContinuousPath.shift s path) t l := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [processProd, MarkovProcess.ContinuousPath.shift_apply, add_assoc, ih]

private theorem ae_continuousProcess_eval_zero [Nonempty X]
    (K : MarkovProcess.SubMarkovKernelSemigroup X) (hC : K.IsConservative)
    (hK : K.KolmogorovRegular hC) (x : X) :
    ∀ᵐ path ∂hC.continuousProcess K x, path 0 = x := by
  have h := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.continuousProcess_map_eval_zero
    K hC hK
  have hx := congrArg (fun k : Kernel X X => k x) h
  have hm : Measurable fun path : MarkovProcess.ContinuousPath X => path 0 :=
    (continuous_eval_const 0).measurable
  simp only [Kernel.map_apply _ hm, Kernel.id_apply] at hx
  refine ae_of_ae_map (p := fun y => y = x) hm.aemeasurable ?_
  rw [hx]
  exact (ae_dirac_iff (measurableSet_singleton x)).mpr rfl

private theorem continuousProcess_integral_shift [Nonempty X]
    (K : MarkovProcess.SubMarkovKernelSemigroup X) (hC : K.IsConservative)
    (hF : K.IsFellerKernelSemigroup) (hK : K.KolmogorovRegular hC)
    (s : ℝ≥0) (x : X) (l : List (ℝ≥0 × C(X, ℂ))) :
    (∫ path, processProd path s l ∂hC.continuousProcess K x) =
      ∫ y, ∫ path, processProd path 0 l ∂hC.continuousProcess K y ∂K s x := by
  let Q := hC.continuousProcess K
  have hs := hF.continuousProcess_map_shift K hC hK s
  have hsx := congrArg (fun k : Kernel X (MarkovProcess.ContinuousPath X) => k x) hs
  have hm : Measurable (MarkovProcess.ContinuousPath.shift (alpha := X) s) :=
    (ContinuousMap.continuous_precomp _).measurable
  simp only [Kernel.map_apply _ hm] at hsx
  have : IsFiniteKernel (K s) := (K.isSubMarkovKernel s).isFiniteKernel
  have hshift (path : MarkovProcess.ContinuousPath X) :
      processProd path s l = processProd (MarkovProcess.ContinuousPath.shift s path) 0 l := by
    simpa only [add_zero] using processProd_shift l s 0 path
  conv_lhs =>
    enter [2, path]
    rw [hshift]
  rw [← integral_map hm.aemeasurable (continuous_processProd l 0).aestronglyMeasurable, hsx]
  exact Kernel.integral_comp (integrable_processProd l 0 ((Q.comp (K s)) x))

private theorem exists_pathKernel [Nonempty X]
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (hP : IsProcessFeller P)
    (hM : ∃ M : ℝ≥0, ∀ h x, P h (processFourthTest x) x ≤ (M : ℝ) * (h : ℝ) ^ 2) :
    ∃ Q : Kernel X (MarkovProcess.ContinuousPath X), IsMarkovKernel Q ∧
      ∀ (l : List (ℝ≥0 × C(X, ℂ))) x,
        ∫ path, processProd path 0 l ∂Q x = processIter P l x := by
  let K := representedSemigroup P hP
  have hF : K.IsFellerKernelSemigroup :=
    MarkovProcess.PositiveC0SemigroupFeller.isFellerKernelSemigroup_kernelSemigroup _ _
  have hC : K.IsConservative := representedSemigroup_conservative P hP
  obtain ⟨M, hM⟩ := hM
  have hK := MarkovProcess.SubMarkovKernelSemigroup.KolmogorovRegular.of_hasKolmogorovMoments
    K hC (representedSemigroup_fourth_moment P hP hM)
  let Q := hC.continuousProcess K
  refine ⟨Q, inferInstance, ?_⟩
  intro l
  induction l with
  | nil => intro x; simp [processProd, processIter]
  | cons a l ih =>
    obtain ⟨s, f⟩ := a
    intro x
    calc
      ∫ path, processProd path 0 ((s, f) :: l) ∂Q x
          = ∫ path, f x * processProd path s l ∂Q x := by
        refine integral_congr_ae ?_
        filter_upwards [ae_continuousProcess_eval_zero K hC hK x] with path hp
        simp only [processProd, hp, zero_add]
      _ = f x * ∫ y, ∫ path, processProd path 0 l ∂Q y ∂K s x := by
        rw [integral_const_mul, continuousProcess_integral_shift K hC hF hK]
      _ = processIter P ((s, f) :: l) x := by
        simp only [ih]
        rw [representedSemigroup_integral_complex P hP]
        rfl

private theorem exists_pathLaw (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ))
    (hP : IsProcessFeller P)
    (hM : ∃ M : ℝ≥0, ∀ h x, P h (processFourthTest x) x ≤ (M : ℝ) * (h : ℝ) ^ 2)
    (μ : Measure X) (hμ : IsProbabilityMeasure μ) :
    ∃ ν : @Measure C(ℝ≥0, X) (borel _), IsFellerPathLaw P μ ν := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨Q, hQ, hl⟩ := exists_pathKernel P hP hM
  refine ⟨μ.bind Q, hμ, inferInstance, fun t l => ?_⟩
  have hbind :
      (∫ path, processProd path t l ∂(μ.bind Q)) =
        ∫ x, ∫ path, processProd path t l ∂Q x ∂μ := by
    have hcomp := Kernel.integral_comp (κ := Kernel.const Unit μ) (η := Q) (a := ())
      (integrable_processProd l t ((Q.comp (Kernel.const Unit μ)) ()))
    rwa [← Measure.comp_eq_comp_const_apply, Kernel.const_apply] at hcomp
  refine hbind.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  have hprepend (path : C(ℝ≥0, X)) :
      processProd path t l = processProd path 0 ((t, 1) :: l) := by
    simp [processProd]
  simp only [hprepend, hl]
  simp [processIter]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem processProd_of_sorted_times (L : List (ℝ≥0 × C(X, ℂ))) :
    ∀ t₀ : ℝ≥0, (∀ p ∈ L, t₀ ≤ p.1) → L.Pairwise (fun p r => p.1 ≤ r.1) →
      ∃ l, ∀ path : C(ℝ≥0, X),
        processProd path t₀ l = (L.map fun p => p.2 (path p.1)).prod := by
  induction L with
  | nil => intro t₀ _ _; exact ⟨[], fun _ => rfl⟩
  | cons a L ih =>
    intro t₀ h₁ h₂
    obtain ⟨m, hm⟩ := ih a.1 (fun p hp => List.rel_of_pairwise_cons h₂ hp) h₂.of_cons
    refine ⟨(a.1 - t₀, 1) :: (0, a.2) :: m, fun path => ?_⟩
    have heq : t₀ + (a.1 - t₀) = a.1 := add_tsub_cancel_of_le (h₁ a List.mem_cons_self)
    simp only [processProd, heq, add_zero, hm, List.map_cons, List.prod_cons,
      ContinuousMap.one_apply, one_mul]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem processProd_of_denseRestriction (I : Finset MarkovProcess.DenseTime)
    (f : I → BoundedContinuousFunction X ℝ) :
    ∃ l, ∀ path : MarkovProcess.ContinuousPath X,
      processProd path 0 l =
        ((∏ i : I, f i (I.restrict (MarkovProcess.ContinuousPath.denseRestriction path) i) :
          ℝ) : ℂ) := by
  let g : I → C(X, ℂ) := fun i =>
    ⟨fun x => ((f i x : ℝ) : ℂ), Complex.continuous_ofReal.comp (f i).continuous⟩
  let G : MarkovProcess.DenseTime → C(X, ℂ) := fun q => if hq : q ∈ I then g ⟨q, hq⟩ else 1
  let L : List (ℝ≥0 × C(X, ℂ)) :=
    (I.sort (· ≤ ·)).map fun q => (MarkovProcess.DenseTime.castOrderEmbedding q, G q)
  have hL : L.Pairwise (fun p r => p.1 ≤ r.1) := by
    refine List.pairwise_map.mpr ((I.pairwise_sort (· ≤ ·)).imp fun {a b} hab => ?_)
    exact MarkovProcess.DenseTime.castOrderEmbedding.monotone hab
  obtain ⟨l, hl⟩ := processProd_of_sorted_times L 0 (fun _ _ => zero_le) hL
  refine ⟨l, fun path => ?_⟩
  rw [hl, List.map_map, Complex.ofReal_prod]
  have hprod :
      (∏ i : I, ((f i (I.restrict (MarkovProcess.ContinuousPath.denseRestriction path) i) :
        ℝ) : ℂ)) = ∏ q ∈ I, G q (path (MarkovProcess.DenseTime.castOrderEmbedding q)) := by
    rw [← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [G, i.2, dite_eq_left]
    rfl
  rw [hprod, ← Finset.prod_map_toList]
  exact ((I.sort_perm_toList (· ≤ ·)).map _).prod_eq

private theorem pathLaw_unique (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (μ : Measure X)
    (ν ν' : @Measure C(ℝ≥0, X) (borel _))
    (h : IsFellerPathLaw P μ ν) (h' : IsFellerPathLaw P μ ν') : ν = ν' := by
  have : IsProbabilityMeasure ν := h.2.1
  have : IsProbabilityMeasure ν' := h'.2.1
  have : StandardBorelSpace (MarkovProcess.ContinuousPath X) :=
    MarkovProcess.ContinuousPath.standardBorelSpace_borel
  apply MarkovProcess.Measure.map_denseRestriction_injective (alpha := X)
  have hm := MarkovProcess.ContinuousPath.measurable_denseRestriction (alpha := X)
  have : IsFiniteMeasure (ν.map (MarkovProcess.ContinuousPath.denseRestriction (alpha := X))) :=
    inferInstance
  refine MarkovProcess.Measure.eq_of_map_finiteRestriction_eq _ _ fun I => ?_
  rw [Measure.map_map (Finset.measurable_restrict I) hm,
    Measure.map_map (Finset.measurable_restrict I) hm]
  let r : MarkovProcess.ContinuousPath X → (I → X) :=
    I.restrict ∘ MarkovProcess.ContinuousPath.denseRestriction
  have hr : Measurable r := (Finset.measurable_restrict I).comp hm
  have htests (f : I → BoundedContinuousFunction X ℝ) :
      (∫ path, ∏ i, f i (r path i) ∂ν) = ∫ path, ∏ i, f i (r path i) ∂ν' := by
    obtain ⟨l, hl⟩ := processProd_of_denseRestriction I f
    have heq := (h.2.2 0 l).trans (h'.2.2 0 l).symm
    simp only [hl] at heq
    rw [integral_complex_ofReal, integral_complex_ofReal] at heq
    exact_mod_cast heq
  -- Apply the product-test extensionality theorem with an extra singleton coordinate.
  have hu : Measurable fun x : I → X => (x, ()) := by fun_prop
  have hmap : (ν.map r).map (fun x => (x, ())) = (ν'.map r).map (fun x => (x, ())) := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g => ?_
    rw [integral_map hu.aemeasurable (by fun_prop), integral_map hu.aemeasurable (by fun_prop),
      integral_map hr.aemeasurable (by fun_prop), integral_map hr.aemeasurable (by fun_prop)]
    simp only [integral_mul_const, htests f]
  have heq := congrArg (fun m : Measure ((I → X) × Unit) => m.map Prod.fst) hmap
  simp only [Measure.map_map measurable_fst hu] at heq
  simpa [r, Function.comp_def] using heq

theorem ContinuousKernelPath.proof : ContinuousKernelPath.Stmt := by
  intro X _ _ _ _ P _ hP _ _ _ _ hM μ hμ
  obtain ⟨ν, hν⟩ := exists_pathLaw P hP hM μ hμ
  exact ⟨ν, hν, fun ν' h' => pathLaw_unique P μ ν' ν h' hν⟩

end SigmaModel.Bg
