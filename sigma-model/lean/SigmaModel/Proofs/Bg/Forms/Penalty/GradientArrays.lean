module

public import SigmaModel.Statements.Bg.Forms.Links
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Array isometries for `Bg.LinkGradient`

The degree-zero and degree-one arrays give the function and counting-measure norms
at L213–L231.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.Penalty

open FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ} {μ : Measure (Config ι n)}

private noncomputable def zeroArray :
    Arr ℂ ι n 0 ≃L[ℂ] ℂ :=
  PiLp.equivOfUnique 2 ℂ (fun _ : Idx ι n 0 => ℂ)

private theorem zeroArray_norm (a : Arr ℂ ι n 0) :
    ‖zeroArray a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp [zeroArray]

private theorem zeroArray_symm_apply (z : ℂ) (I : Idx ι n 0) : zeroArray.symm z I = z := by
  rfl

private noncomputable def toZeroArray : ℂ →L[ℂ] Arr ℂ ι n 0 :=
  zeroArray.symm.toContinuousLinearMap

private theorem toZeroArray_mem (F : FunL2 μ) :
    (toZeroArray.compLp F : Lp (Arr ℂ ι n 0) 2 μ) ∈ formSpace ℂ μ 0 := by
  change ∀ᵐ q ∂μ, (toZeroArray.compLp F : Lp (Arr ℂ ι n 0) 2 μ) q ∈ fibre ℂ q 0
  exact Filter.Eventually.of_forall fun _ => ⟨fun _ k => k.elim0, fun _ k => k.elim0⟩

private theorem toZeroArray_norm (F : FunL2 μ) :
    ‖(toZeroArray.compLp F : Lp (Arr ℂ ι n 0) 2 μ)‖ = ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(toZeroArray (ι := ι) (n := n)).coeFn_compLp F] with q hq
  rw [hq]
  change ‖(zeroArray (ι := ι) (n := n)).symm (F q)‖ = ‖F q‖
  rw [← zeroArray_norm, zeroArray.apply_symm_apply]

private noncomputable def zeroLp : FunL2 μ →L[ℂ] Lp (Arr ℂ ι n 0) 2 μ :=
  (toZeroArray (ι := ι) (n := n)).compLpL 2 μ

private noncomputable def functionLinear : FunL2 μ →ₗ[ℂ] FormSp ℂ μ 0 :=
  LinearMap.codRestrict (formSpace ℂ μ 0) (zeroLp (μ := μ)).toLinearMap
    (fun F => toZeroArray_mem F)

private noncomputable def functionEmbedding : FunL2 μ →ₗᵢ[ℂ] FormSp ℂ μ 0 :=
  ⟨functionLinear, fun F => toZeroArray_norm F⟩

/-- Identify scalar classes with degree-zero form classes. -/
noncomputable def functionIso : FunL2 μ ≃ₗᵢ[ℂ] FormSp ℂ μ 0 :=
  LinearIsometryEquiv.ofSurjective functionEmbedding (by
    intro v
    let L : Arr ℂ ι n 0 →L[ℂ] ℂ := zeroArray.toContinuousLinearMap
    let f : FunL2 μ := L.compLp v.val
    refine ⟨f, Subtype.ext (Lp.ext ?_)⟩
    change (toZeroArray (ι := ι) (n := n)).compLp f =ᵐ[μ] v.val
    filter_upwards [(toZeroArray (ι := ι) (n := n)).coeFn_compLp f,
      L.coeFn_compLp v.val] with q h₁ h₂
    rw [h₁]
    change zeroArray.symm (f q) = v.val q
    rw [show f q = zeroArray (v.val q) from h₂, zeroArray.symm_apply_apply])

theorem functionIso_ae (F : FunL2 μ) :
    ∀ᵐ q ∂μ, ∀ I, (functionIso F : Config ι n → Arr ℂ ι n 0) q I = F q := by
  filter_upwards [(toZeroArray (ι := ι) (n := n)).coeFn_compLp F] with q hq I
  change ((toZeroArray (ι := ι) (n := n)).compLp F) q I = F q
  rw [hq]
  exact zeroArray_symm_apply _ I

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

private def siteArray (a : Arr ℂ ι n 1) (x : ι) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => a (fun _ => (x, i))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem siteArray_sq (a : Arr ℂ ι n 1) :
    (∑ x, ‖siteArray a x‖ ^ 2) = ‖a‖ ^ 2 := by
  let e : Idx ι n 1 ≃ ι × Fin n :=
    { toFun := fun I => I 0
      invFun := fun j _ => j
      left_inv := fun I => funext fun k => congrArg I (Subsingleton.elim 0 k)
      right_inv := fun _ => rfl }
  calc
    (∑ x, ‖siteArray a x‖ ^ 2) = ∑ x, ∑ i, ‖a (fun _ => (x, i))‖ ^ 2 := by
      exact Finset.sum_congr rfl fun x _ => PiLp.norm_sq_eq_of_L2 _ (siteArray a x)
    _ = ∑ j : ι × Fin n, ‖a (e.symm j)‖ ^ 2 := by
      rw [Fintype.sum_prod_type (fun j : ι × Fin n => ‖a (e.symm j)‖ ^ 2)]
      rfl
    _ = ∑ I : Idx ι n 1, ‖a I‖ ^ 2 := Equiv.sum_comp e.symm (fun I => ‖a I‖ ^ 2)
    _ = ‖a‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ a).symm

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem siteArray_measurable (x : ι) : Measurable (fun a : Arr ℂ ι n 1 => siteArray a x) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ =>
    (PiLp.continuous_apply 2 _ _).measurable)

private noncomputable def siteField (T : FormSp ℂ μ 1) (z : Config ι n × ι) :
    EuclideanSpace ℂ (Fin n) :=
  siteArray (T.val z.1) z.2

private theorem siteField_measurable (T : FormSp ℂ μ 1) : Measurable (siteField T) :=
  measurable_from_prod_countable_left fun x =>
    (siteArray_measurable x).comp (Lp.stronglyMeasurable T.val).measurable

private theorem siteField_eLpNorm (T : FormSp ℂ μ 1) :
    eLpNorm (siteField T) 2 (μ.prod Measure.count) = eLpNorm T.val 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
    (siteField_measurable T).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      (Lp.stronglyMeasurable T.val).aestronglyMeasurable]
  congr 1
  rw [lintegral_prod _ ((siteField_measurable T).enorm.pow_const _).aemeasurable]
  apply lintegral_congr
  intro q
  simp only [lintegral_count, tsum_fintype, ENNReal.toReal_ofNat]
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast a 2
  simp_rw [hpow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact congrArg ENNReal.ofReal (siteArray_sq (T.val q))

private theorem siteField_memLp (T : FormSp ℂ μ 1) : MemLp (siteField T) 2
    (μ.prod Measure.count) :=
  (siteField_eLpNorm T).trans_lt (Lp.memLp T.val)

/-- Read a degree-one class as a field on configurations times counting measure. -/
noncomputable def siteEmbedding : FormSp ℂ μ 1 →ₗᵢ[ℂ] FormL2 μ where
  toFun T := (siteField_memLp T).toLp (siteField T)
  map_add' U V := by
    apply Lp.ext
    have hq := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (Measure.count : Measure ι))).ae
      (Lp.coeFn_add U.val V.val)
    filter_upwards [(siteField_memLp (U + V)).coeFn_toLp, Lp.coeFn_add
      ((siteField_memLp U).toLp _) ((siteField_memLp V).toLp _),
      (siteField_memLp U).coeFn_toLp, (siteField_memLp V).coeFn_toLp, hq]
      with z hUV ha hU hV hq
    rw [hUV, ha]
    change siteField (U + V) z =
      ((siteField_memLp U).toLp (siteField U)) z + ((siteField_memLp V).toLp (siteField V)) z
    rw [hU, hV]
    apply PiLp.ext
    intro i
    change ((U.val + V.val) z.1) _ = U.val z.1 _ + V.val z.1 _
    rw [hq]
    rfl
  map_smul' c U := by
    apply Lp.ext
    have hq := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (Measure.count : Measure ι))).ae
      (Lp.coeFn_smul c U.val)
    filter_upwards [(siteField_memLp (c • U)).coeFn_toLp,
      Lp.coeFn_smul c ((siteField_memLp U).toLp _), (siteField_memLp U).coeFn_toLp, hq]
      with z hCU hs hU hq
    change ((siteField_memLp (c • U)).toLp (siteField (c • U))) z =
      (c • (siteField_memLp U).toLp (siteField U)) z
    rw [hCU, hs]
    change siteField (c • U) z = c • ((siteField_memLp U).toLp (siteField U)) z
    rw [hU]
    apply PiLp.ext
    intro i
    change ((c • U.val) z.1) _ = c • U.val z.1 _
    rw [hq]
    rfl
  norm_map' U := by
    change ‖(siteField_memLp U).toLp _‖ = ‖U.val‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (siteField_memLp U).coeFn_toLp,
      siteField_eLpNorm]

theorem siteEmbedding_ae (T : FormSp ℂ μ 1) :
    ∀ᵐ z ∂μ.prod Measure.count, ∀ i,
      siteEmbedding T z i = (T : Config ι n → Arr ℂ ι n 1) z.1 (fun _ => (z.2, i)) := by
  filter_upwards [(siteField_memLp T).coeFn_toLp] with z hz i
  exact congrArg (fun a : EuclideanSpace ℂ (Fin n) => a i) hz

end SigmaModel.Bg.Penalty
