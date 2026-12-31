module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space
public import SigmaModel.Proofs.Bg.Paths.Completion.Matrix

/-!
# Conditional moments for GaussCompletion

The discrete centered increments from L8186 and their conditional covariances
in the comparison at L8205–L8234.
-/

public section

open Filter Matrix MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.Bg.GaussCompletion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
variable {m : MeasurableSpace Ω} {d : ℕ}

/-- Conditional covariance of a centered increment, in coordinates. -/
noncomputable def conditionalCovariance (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (X : Ω → Amb d) (o : Ω) : Cov d :=
  fun i j => condExp m P (fun w => X w i * X w j) o

omit [IsFiniteMeasure P] in
lemma conditionalCovariance_apply (X : Ω → Amb d) (o : Ω) :
    conditionalCovariance m P X o = fun i j => condExp m P (fun w => X w i * X w j) o := by
  unfold conditionalCovariance
  rfl

omit [IsFiniteMeasure P] in
lemma conditionalCovariance_measurable (X : Ω → Amb d) :
    @Measurable Ω (Cov d) m _ (conditionalCovariance m P X) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  exact stronglyMeasurable_condExp.measurable

lemma measurable_amb_coord {X : Ω → Amb d} (hX : @Measurable Ω (Amb d) m _ X)
    (i : Fin d) : @Measurable Ω ℝ m _ (fun o => X o i) :=
  (show Measurable (fun x : Amb d => x i) from
    ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).eval)).comp hX

omit [IsFiniteMeasure P] in
lemma coordinate_memLp {X : Ω → Amb d} {p : ℝ≥0∞} (hX : MemLp X p P) (i : Fin d) :
    MemLp (fun o => X o i) p P := by
  have hcoord : Continuous (fun x : Amb d => x i) := by fun_prop
  exact hX.of_le (hcoord.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun o => PiLp.norm_apply_le (X o) i)

private lemma condExp_sum_mul {ι : Type*} [Fintype ι] (hm : m ≤ mΩ)
    {f c : ι → Ω → ℝ} {C : ℝ}
    (hf : ∀ i, Integrable (f i) P)
    (hc : ∀ i, @Measurable Ω ℝ m _ (c i)) (hC : ∀ i o, ‖c i o‖ ≤ C) :
    condExp m P (fun o => ∑ i, c i o * f i o) =ᵐ[P]
      fun o => ∑ i, c i o * condExp m P (f i) o := by
  have hInt i : Integrable (fun o => c i o * f i o) P :=
    (hf i).bdd_mul ((hc i).mono hm le_rfl).aestronglyMeasurable (ae_of_all _ (hC i))
  have he := condExp_finsetSum (s := (Finset.univ : Finset ι)) (f := fun i o => c i o * f i o)
    (fun i _ => hInt i) m (μ := P)
  have hp := ae_all_iff.mpr fun i =>
    condExp_stronglyMeasurable_mul_of_bound hm (hc i).stronglyMeasurable
      (hf i) C (ae_of_all _ (hC i))
  filter_upwards [he, hp] with o ho hop
  have heq : (fun w => ∑ i, c i w * f i w) = (∑ i, fun w => c i w * f i w) := by
    funext w
    rw [Finset.sum_apply]
  rw [heq, ho, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hop i

private lemma condExp_dot_mul {ι : Type*} [Fintype ι] (hm : m ≤ mΩ)
    {x : ι → Ω → ℝ} {c e : ι → Ω → ℝ} {C D : ℝ}
    (hx : ∀ i, MemLp (x i) 2 P)
    (hc : ∀ i, @Measurable Ω ℝ m _ (c i)) (hC : ∀ i o, ‖c i o‖ ≤ C)
    (he : ∀ i, @Measurable Ω ℝ m _ (e i)) (hD : ∀ i o, ‖e i o‖ ≤ D)
    (hC₀ : 0 ≤ C) :
    condExp m P (fun o => (∑ i, c i o * x i o) * ∑ j, e j o * x j o) =ᵐ[P]
      fun o => ∑ i, ∑ j, (c i o * e j o) * condExp m P (fun w => x i w * x j w) o := by
  have hf (i j : ι) : Integrable (fun w => x i w * x j w) P :=
    (hx i).integrable_mul (hx j)
  have hCD (ij : ι × ι) (o : Ω) : ‖c ij.1 o * e ij.2 o‖ ≤ C * D := by
    rw [norm_mul]
    exact mul_le_mul (hC _ _) (hD _ _) (norm_nonneg _) hC₀
  have h := condExp_sum_mul hm (ι := ι × ι)
    (f := fun ij w => x ij.1 w * x ij.2 w)
    (c := fun ij w => c ij.1 w * e ij.2 w)
    (P := P) (fun ij => hf ij.1 ij.2) (fun ij => (hc ij.1).mul (he ij.2)) hCD
  have hfun : (fun o => (∑ i, c i o * x i o) * ∑ j, e j o * x j o) =
      fun o => ∑ ij : ι × ι, c ij.1 o * e ij.2 o * (x ij.1 o * x ij.2 o) := by
    funext o
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfun]
  simpa only [Fintype.sum_prod_type] using h

lemma conditionalCovariance_psd (hm : m ≤ mΩ)
    {X : Ω → Amb d} (hX : MemLp X 2 P) :
    ∀ᵐ o ∂P, (conditionalCovariance m P X o).PosSemidef := by
  have hc (q : Fin d → ℝ) :
      ∀ᵐ o ∂P, 0 ≤ star q ⬝ᵥ (conditionalCovariance m P X o) *ᵥ q := by
    let C := ∑ i, ‖q i‖
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hbound (i : Fin d) : ‖q i‖ ≤ C :=
      Finset.single_le_sum (fun j _ => norm_nonneg (q j)) (Finset.mem_univ i)
    have h := condExp_dot_mul hm (x := fun i o => X o i)
      (c := fun i _ => q i) (e := fun i _ => q i)
      (coordinate_memLp hX) (fun _ => measurable_const) (fun i _ => hbound i)
      (fun _ => measurable_const) (fun i _ => hbound i) hC
    have hpos := condExp_nonneg (m := m) (μ := P) (f := fun o => (∑ i, q i * X o i) ^ 2)
      (ae_of_all _ fun o => sq_nonneg (∑ i, q i * X o i))
    filter_upwards [h, hpos] with o ho hpo
    have hnonneg : 0 ≤ condExp m P (fun w => (∑ i, q i * X w i) ^ 2) o := hpo
    simp only [pow_two] at hnonneg
    rw [ho] at hnonneg
    simp only [dotProduct, Matrix.mulVec, star_trivial, conditionalCovariance, Finset.mul_sum]
    refine hnonneg.trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hd : DenseRange (fun q : Fin d → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  filter_upwards [ae_all_iff.mpr fun q : Fin d → ℚ => hc (fun i => (q i : ℝ))] with o ho
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun q => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, conditionalCovariance]
    congr 1
    funext w
    exact mul_comm _ _
  · refine hd.induction_on (p := fun q => 0 ≤ star q ⬝ᵥ (conditionalCovariance m P X o) *ᵥ q)
      q ?_ ho
    apply isClosed_le continuous_const
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    fun_prop

private lemma applyCov_coord (A : Cov d) (x : Amb d) (i : Fin d) :
    applyCov A x i = ∑ j, A i j * x j :=
  congrFun (Matrix.ofLp_toEuclideanCLM A x) i

lemma measurable_applyCov {A : Ω → Cov d} {X : Ω → Amb d}
    (hA : @Measurable Ω (Cov d) m _ A) (hX : @Measurable Ω (Amb d) m _ X) :
    @Measurable Ω (Amb d) m _ (fun o => applyCov (A o) (X o)) := by
  apply (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
  refine Measurable.of_eval fun i => ?_
  change @Measurable Ω ℝ m _ (fun o => applyCov (A o) (X o) i)
  simp only [applyCov_coord]
  exact Finset.measurable_fun_sum _ fun j _ => hA.eval_matrix.mul (measurable_amb_coord hX j)

lemma conditional_apply_mean (hm : m ≤ mΩ) {A : Ω → Cov d} {X : Ω → Amb d} {C : ℝ}
    (hA : @Measurable Ω (Cov d) m _ A) (hC : ∀ o i j, ‖A o i j‖ ≤ C)
    (hX : MemLp X 2 P) (hcenter : ∀ i, condExp m P (fun o => X o i) =ᵐ[P] 0)
    (i : Fin d) :
    condExp m P (fun o => applyCov (A o) (X o) i) =ᵐ[P] 0 := by
  simp only [applyCov_coord]
  have h := condExp_sum_mul hm (c := fun j o => A o i j)
    (fun j => (coordinate_memLp hX j).integrable (by norm_num))
    (fun _ => hA.eval_matrix) (fun j o => hC o i j)
  filter_upwards [h, ae_all_iff.mpr hcenter] with o ho hz
  simpa [hz] using ho

lemma conditional_apply_cov (hm : m ≤ mΩ) {A : Ω → Cov d} {X : Ω → Amb d} {C : ℝ}
    (hA : @Measurable Ω (Cov d) m _ A) (hC : ∀ o i j, ‖A o i j‖ ≤ C)
    (hC₀ : 0 ≤ C) (hX : MemLp X 2 P) :
    conditionalCovariance m P (fun o => applyCov (A o) (X o)) =ᵐ[P]
      fun o => A o * conditionalCovariance m P X o * (A o)ᵀ := by
  have h (i j : Fin d) := condExp_dot_mul hm (x := fun k o => X o k)
    (c := fun k o => A o i k) (e := fun k o => A o j k)
    (coordinate_memLp hX) (fun _ => hA.eval_matrix) (fun k o => hC o i k)
    (fun _ => hA.eval_matrix) (fun k o => hC o j k) hC₀
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with o ho
  ext i j
  change condExp m P (fun o => applyCov (A o) (X o) i * applyCov (A o) (X o) j) o = _
  simp only [applyCov_coord]
  rw [ho i j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, conditionalCovariance]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma inner_coord (x y : Amb d) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma conditional_inner_mean (hm : m ≤ mΩ) {X : Ω → Amb d} (hX : MemLp X 2 P)
    (hc : ∀ i, condExp m P (fun o => X o i) =ᵐ[P] 0) (ξ : Amb d) :
    condExp m P (fun o => inner ℝ ξ (X o)) =ᵐ[P] 0 := by
  let C := ∑ i, ‖ξ i‖
  have hbound (i : Fin d) : ‖ξ i‖ ≤ C :=
    Finset.single_le_sum (fun j _ => norm_nonneg (ξ j)) (Finset.mem_univ i)
  have h := condExp_sum_mul hm (c := fun i _ => ξ i)
    (fun i => (coordinate_memLp hX i).integrable (by norm_num))
    (fun _ => measurable_const) (fun i _ => hbound i)
  simp only [inner_coord]
  filter_upwards [h, ae_all_iff.mpr hc] with o ho hz
  simpa [hz] using ho

lemma conditional_inner_sq (hm : m ≤ mΩ) {X : Ω → Amb d} (hX : MemLp X 2 P) (ξ : Amb d) :
    condExp m P (fun o => inner ℝ ξ (X o) ^ 2) =ᵐ[P]
      fun o => inner ℝ ξ (applyCov (conditionalCovariance m P X o) ξ) := by
  let C := ∑ i, ‖ξ i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound (i : Fin d) : ‖ξ i‖ ≤ C :=
    Finset.single_le_sum (fun j _ => norm_nonneg (ξ j)) (Finset.mem_univ i)
  have h := condExp_dot_mul hm (x := fun i o => X o i)
    (c := fun i _ => ξ i) (e := fun i _ => ξ i) (coordinate_memLp hX)
    (fun _ => measurable_const) (fun i _ => hbound i) (fun _ => measurable_const)
    (fun i _ => hbound i) hC
  simp only [inner_coord, pow_two, applyCov_coord]
  filter_upwards [h] with o ho
  rw [ho]
  simp only [Finset.mul_sum, conditionalCovariance]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma integral_norm_sq_of_condCov (hm : m ≤ mΩ) {X : Ω → Amb d} (hX : MemLp X 2 P)
    {A : Ω → Cov d} (hA : conditionalCovariance m P X =ᵐ[P] A) :
    Integrable (fun o => (A o).trace) P ∧
      (∫ o, ‖X o‖ ^ 2 ∂P) = ∫ o, (A o).trace ∂P := by
  have hint i : Integrable (fun o => X o i ^ 2) P := (coordinate_memLp hX i).integrable_sq
  have hdiag (i : Fin d) :
      condExp m P (fun o => X o i ^ 2) =ᵐ[P] fun o => A o i i := by
    filter_upwards [hA] with o ho
    simpa only [conditionalCovariance, pow_two] using congrArg (fun M : Cov d => M i i) ho
  have hI i : Integrable (fun o => A o i i) P := integrable_condExp.congr (hdiag i)
  refine ⟨integrable_finsetSum _ fun i _ => hI i, ?_⟩
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag]
  rw [integral_finsetSum _ (fun i _ => hint i), integral_finsetSum _ (fun i _ => hI i)]
  exact Finset.sum_congr rfl fun i _ => (integral_condExp hm).symm.trans
    (integral_congr_ae (hdiag i))

end SigmaModel.Bg.GaussCompletion
