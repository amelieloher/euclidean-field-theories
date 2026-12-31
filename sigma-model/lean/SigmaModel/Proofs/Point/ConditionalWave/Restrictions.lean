module

public import SigmaModel.Statements.Point.Wave
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.Arrays
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.KernelLimits
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientGraph
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm

/-!
# Restriction and square norms on conditional fibres, L7407

The Gibbs update disintegrates scalar and finite-labelled square-integrable fields.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel.ConditionalWave

open Bg FormCalc

variable {n t w : ℕ} {β : ℝ}
  {μ : Measure (Config (Site t w) n)}

local notation "Ω" => Config (Site t w) n

/-- Almost-everywhere identities survive the conditional update. -/
theorem ae_glue (hn : 0 < n) (Q : Finset (Site t w))
    (hμ : μ.bind (condUpdate β Q) = μ) {P : Ω → Prop} (h : ∀ᵐ q ∂μ, P q) :
    ∀ᵐ η ∂μ, ∀ᵐ q ∂condLaw β Q η, P (glue Q q η) := by
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hK : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ
  have h' := Measure.ae_ae_of_ae_comp (hK.symm ▸ h)
  filter_upwards [h'] with η hη
  rw [hKe, condUpdate] at hη
  exact ae_of_ae_map (continuous_glue Q η).measurable.aemeasurable hη

/-- Fibre restriction of a measurable square-integrable function. -/
theorem ae_memLp_glue {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (hn : 0 < n) (Q : Finset (Site t w)) (hμ : μ.bind (condUpdate β Q) = μ)
    (f : Ω → E) (hf : Measurable f) (hfL : MemLp f 2 μ) :
    ∀ᵐ η ∂μ, MemLp (fun q => f (glue Q q η)) 2 (condLaw β Q η) := by
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hK : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ
  filter_upwards [ae_memLp_two_kernel K hf (hK.symm ▸ hfL)] with η hη
  rw [hKe, condUpdate] at hη
  exact hη.comp_of_map (continuous_glue Q η).measurable.aemeasurable

theorem class_eq_of_rep {ι : Type*} [Fintype ι] {ν : Measure (Config ι n)}
    {p : ℕ} {A : Config ι n → Idx ι n p → ℂ} {V : FormSp ℂ ν p}
    (h : IsClass V A) : cls ν A = V := by
  have hm := (memLp_congr_ae h).mp (Lp.memLp V.val)
  have he : hm.toLp _ = V.val := Lp.ext (hm.coeFn_toLp.trans h.symm)
  rw [cls, dite_eq_left hm, he, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The degree-zero function is read from its scalar array. -/
theorem functionIso_class {ι : Type*} [Fintype ι] {ν : Measure (Config ι n)}
    (f : FunL2 ν) (A : Config ι n → ℂ) (h : f =ᵐ[ν] A) :
    IsClass (Penalty.functionIso f) (fun q => funArr (A q)) := by
  filter_upwards [Penalty.functionIso_ae f, h] with q hq hA
  apply PiLp.ext
  intro I
  simp [arr, funArr, hq I, hA]

/-- A scalar class in degree zero determines its original representative. -/
theorem scalar_rep {ι : Type*} [Fintype ι] {ν : Measure (Config ι n)}
    {V : FormSp ℂ ν 0} {A : Config ι n → ℂ}
    (h : IsClass V (fun q => funArr (A q))) :
    Penalty.functionIso.symm V =ᵐ[ν] A := by
  have he := Penalty.functionIso_ae (Penalty.functionIso.symm V)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  filter_upwards [he, h] with q hq hV
  let I : Idx ι n 0 := fun k => k.elim0
  rw [← hq I, show V.val q = arr (funArr (A q)) from hV]
  simp [arr, funArr]

/-- The representative of a degree-one class read at each site. -/
theorem form_rep {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ν : Measure (Config ι n)}
    {V : FormSp ℂ ν 1} {A : Config ι n → ι → EuclideanSpace ℂ (Fin n)}
    (h : IsClass V (fun q => oneArr fun x i => A q x i)) :
    Penalty.siteEmbedding V =ᵐ[ν.prod Measure.count] fun z => A z.1 z.2 := by
  filter_upwards [Penalty.siteEmbedding_ae V, Measure.quasiMeasurePreserving_fst.ae h]
    with z hz hV
  apply PiLp.ext
  intro i
  rw [hz i, show V.val z.1 = arr (oneArr fun x j => A z.1 x j) from hV]
  simp [arr, oneArr]

/-- Squared array norm of a one-form is the sum of the squared site norms. -/
theorem oneArray_norm_sq {ι : Type*} [Fintype ι] (A : ι → EuclideanSpace ℂ (Fin n)) :
    ‖arr (oneArr fun x i => A x i)‖ ^ 2 = ∑ x, ‖A x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  let e : Idx ι n 1 ≃ ι × Fin n :=
    { toFun := fun I => I 0
      invFun := fun j _ => j
      left_inv := fun I => funext fun k => congrArg I (Subsingleton.elim 0 k)
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [arr, oneArr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
    RCLike.ofReal_one, one_mul, WithLp.ofLp_toLp, e, Fintype.sum_prod_type]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Zero extension of a finite-labelled field. -/
@[expose] noncomputable def extendField (Q : Finset (Site t w))
    (A : Ω → Q → EuclideanSpace ℂ (Fin n))
    (z : Ω × Site t w) : EuclideanSpace ℂ (Fin n) :=
  if h : z.2 ∈ Q then A z.1 ⟨z.2, h⟩ else 0

theorem extendField_measurable (Q : Finset (Site t w))
    (A : Ω → Q → EuclideanSpace ℂ (Fin n)) (hA : ∀ x, Measurable fun q => A q x) :
    Measurable (extendField Q A) := by
  apply measurable_from_prod_countable_left
  intro x
  by_cases hx : x ∈ Q
  · simpa [extendField, hx] using hA ⟨x, hx⟩
  · simp [extendField, hx]

theorem extendField_lintegral (Q : Finset (Site t w))
    (A : Ω → Q → EuclideanSpace ℂ (Fin n)) (hA : ∀ x, Measurable fun q => A q x)
    [SFinite μ] :
    (∫⁻ z, ENNReal.ofReal (‖extendField Q A z‖ ^ 2) ∂μ.prod Measure.count) =
      ∫⁻ q, ENNReal.ofReal (‖arr (oneArr fun x i => A q x i)‖ ^ 2) ∂μ := by
  rw [lintegral_prod _
    ((extendField_measurable Q A hA).norm.pow_const 2).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro q
  rw [oneArray_norm_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), lintegral_count]
  classical
  calc
    _ = ∑' x : Q, ENNReal.ofReal (‖extendField Q A (q, x)‖ ^ 2) := by
      symm
      apply tsum_subtype_eq_of_support_subset (s := (Q : Set (Site t w)))
        (f := fun x => ENNReal.ofReal (‖extendField Q A (q, x)‖ ^ 2))
      intro x hx
      by_contra hn
      have hn' : x ∉ Q := hn
      exact hx (by simp [extendField, hn'])
    _ = ∑ x : Q, ENNReal.ofReal (‖A q x‖ ^ 2) := by
      simp [extendField, tsum_fintype]

/-- The square integral equals the squared L² norm, in extended reals. -/
theorem lp_lintegral_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} (v : Lp E 2 ν) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2) ∂ν := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact CostAdjoint.eLpNorm_two_sq (Lp.aestronglyMeasurable v)

theorem class_lintegral_sq {ι : Type*} [Fintype ι] {p : ℕ}
    {ν : Measure (Config ι n)} {A : Config ι n → Idx ι n p → ℂ} {V : FormSp ℂ ν p}
    (h : IsClass V A) :
    ENNReal.ofReal (‖V‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖arr (A q)‖ ^ 2) ∂ν := by
  change ENNReal.ofReal (‖V.val‖ ^ 2) = _
  rw [lp_lintegral_sq]
  exact lintegral_congr_ae (h.mono fun q hq => congrArg (fun v => ENNReal.ofReal (‖v‖ ^ 2)) hq)

theorem memLp_of_lintegral_sq_ne_top {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {a : X → E} (hm : AEStronglyMeasurable a ν)
    (h : (∫⁻ q, ENNReal.ofReal (‖a q‖ ^ 2) ∂ν) ≠ ∞) : MemLp a 2 ν := by
  unfold MemLp
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [← CostAdjoint.eLpNorm_two_sq hm, he] at h
  exact h (by simp)

theorem scalarArray_norm_sq_raw {ι : Type*} [Fintype ι] (a : ℂ) :
    ‖arr (funArr (ι := ι) (n := n) a)‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [arr, funArr]

/-- A supported form has the full L² norm of its finite array. -/
theorem supported_array_norm (Q : Finset (Site t w)) [SFinite μ] (d : FormL2 μ)
    (hd : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → d z = 0) :
    ENNReal.ofReal (‖d‖ ^ 2) =
      ∫⁻ q, ENNReal.ofReal (‖GradientFibre.gradientArray Q d q‖ ^ 2) ∂μ := by
  let A (q : Ω) (x : Q) := d (q, (x : Site t w))
  have hA (x : Q) : Measurable fun q => A q x :=
    (Lp.stronglyMeasurable d).measurable.comp (measurable_id.prodMk measurable_const)
  rw [lp_lintegral_sq]
  have heq (q : Ω) : GradientFibre.gradientArray Q d q = arr (oneArr fun x i => A q x i) := by
    apply PiLp.ext
    intro J
    rw [GradientFibre.gradientArray_apply]
    simp [arr, oneArr, A]
  simp_rw [heq]
  rw [← extendField_lintegral Q A hA]
  apply lintegral_congr_ae
  filter_upwards [hd] with z hz
  have he : extendField Q A z = d z := by
    by_cases h : z.2 ∈ Q
    · simp [extendField, h, A]
    · simp [extendField, h, hz h]
  rw [he]

end SigmaModel.ConditionalWave
