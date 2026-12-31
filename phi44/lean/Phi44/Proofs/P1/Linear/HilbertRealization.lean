module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Realisation of square-summable cylindrical random variables

A linear map from Hilbert tests to scalar square-integrable random variables
has a Hilbert-valued version when the squared norms of its basis evaluations
sum. The proof uses orthogonality in the test space and requires no
independence between the scalar evaluations.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Linear

variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def axis (e : H) (he : ‖e‖ = 1) :
    Lp ℝ 2 P →ₗᵢ[ℝ] Lp H 2 P where
  toLinearMap := (ContinuousLinearMap.toSpanSingleton ℝ e).compLpₗ 2 P
  norm_map' z := by
    change ‖(ContinuousLinearMap.toSpanSingleton ℝ e).compLp z‖ = ‖z‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ e).coeFn_compLp z] with ω hω
    rw [hω, ContinuousLinearMap.toSpanSingleton_apply, norm_smul, he, mul_one]

omit [CompleteSpace H] in
private theorem axis_ae (e : H) (he : ‖e‖ = 1) (z : Lp ℝ 2 P) :
    axis e he z =ᵐ[P] fun ω => z ω • e :=
  (ContinuousLinearMap.toSpanSingleton ℝ e).coeFn_compLp z

omit [CompleteSpace H] in
private theorem basisAxes_orthogonal (b : HilbertBasis ι ℝ H) :
    OrthogonalFamily ℝ (fun _ : ι => Lp ℝ 2 P) (fun i => axis (b i) (b.orthonormal.1 i)) := by
  intro i j hij u v
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [axis_ae (b i) (b.orthonormal.1 i) u, axis_ae (b j) (b.orthonormal.1 j) v]
    with ω hu hv
  rw [hu, hv, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]

omit [CompleteSpace H] in
private theorem comp_axis (u v : H) (hu : ‖u‖ = 1) (z : Lp ℝ 2 P) :
    (innerSL ℝ v).compLpL 2 P (axis u hu z) = ⟪u, v⟫_ℝ • z := by
  apply Lp.ext
  filter_upwards [(innerSL ℝ v).coeFn_compLpL (axis u hu z), axis_ae u hu z,
    Lp.coeFn_smul ⟪u, v⟫_ℝ z] with ω hx ha hy
  rw [hx, ha, hy, innerSL_apply_apply, inner_smul_right, real_inner_comm v u]
  exact mul_comm _ _

/-- A square-summable cylindrical process has a random element with the prescribed projections. -/
public theorem hilbertRealization (b : HilbertBasis ι ℝ H)
    (A : H →L[ℝ] Lp ℝ 2 P) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    ∃ Z : Lp H 2 P, ‖Z‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 ∧
      ∀ v, (innerSL ℝ v).compLpL 2 P Z = A v := by
  let c : lp (fun _ : ι => Lp ℝ 2 P) 2 :=
    ⟨fun i => A (b i), memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hA)⟩
  let L := (basisAxes_orthogonal (P := P) b).linearIsometry
  refine ⟨L c, ?_, ?_⟩
  · rw [LinearIsometry.norm_map]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c)
  · intro v
    have h₁ := ((basisAxes_orthogonal (P := P) b).hasSum_linearIsometry c).mapL ((innerSL ℝ v).compLpL 2 P)
    have h₂ := (b.hasSum_repr v).mapL A
    refine h₁.unique ?_
    refine h₂.congr_fun (fun i => ?_)
    change (innerSL ℝ v).compLpL 2 P ((axis (b i) (b.orthonormal.1 i)) (A (b i))) =
      A (b.repr v i • b i)
    rw [comp_axis, map_smul, b.repr_apply_apply]

section Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [CompleteSpace H] in
private theorem eval_memLp (L : X → H →L[ℝ] ℝ)
    (hL : ∀ u, AEStronglyMeasurable (fun x => L x u) μ) {g : X → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖L x‖ ≤ ‖g x‖) (u : H) :
    MemLp (fun x => L x u) 2 μ :=
  (hg.const_smul ‖u‖).of_le (hL u) (hb.mono fun x hx => by
    refine ((L x).le_opNorm u).trans ?_
    change ‖L x‖ * ‖u‖ ≤ ‖‖u‖ * g x‖
    rw [norm_mul, norm_norm, mul_comm ‖u‖]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg u))

/-- The operator represented by a square-integrably bounded kernel of linear evaluations. -/
public noncomputable def kernelOperator (L : X → H →L[ℝ] ℝ)
    (hL : ∀ u, AEStronglyMeasurable (fun x => L x u) μ) {g : X → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖L x‖ ≤ ‖g x‖) : H →L[ℝ] Lp ℝ 2 μ := by
  let T : H →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u => (eval_memLp L hL hg hb u).toLp (fun x => L x u)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(eval_memLp L hL hg hb (u + v)).coeFn_toLp, (eval_memLp L hL hg hb u).coeFn_toLp,
          (eval_memLp L hL hg hb v).coeFn_toLp, Lp.coeFn_add
            ((eval_memLp L hL hg hb u).toLp _) ((eval_memLp L hL hg hb v).toLp _)]
          with x hsum hu hv hadd
        rw [hsum, hadd, Pi.add_apply, hu, hv, map_add]
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [(eval_memLp L hL hg hb (r • u)).coeFn_toLp, (eval_memLp L hL hg hb u).coeFn_toLp,
          Lp.coeFn_smul r ((eval_memLp L hL hg hb u).toLp _)] with x hsum hu hsmul
        exact hsum.trans ((L x).map_smul r u) |>.trans ((congrArg (r • ·) hu.symm).trans hsmul.symm) }
  refine T.mkContinuous ‖hg.toLp g‖ fun u => ?_
  have h : ‖T u‖ ≤ ‖(hg.const_smul ‖u‖).toLp (‖u‖ • g)‖ := by
    rw [Lp.norm_def (T u), Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
    filter_upwards [(eval_memLp L hL hg hb u).coeFn_toLp, (hg.const_smul ‖u‖).coeFn_toLp, hb]
      with x h₁ h₂ hx
    change ‖T u x‖ ≤ ‖((hg.const_smul ‖u‖).toLp (‖u‖ • g)) x‖
    rw [show T u x = L x u from h₁, h₂, Pi.smul_apply, norm_smul, norm_norm]
    exact ((L x).le_opNorm u).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx (norm_nonneg u))
  rwa [MemLp.toLp_const_smul, norm_smul, norm_norm, mul_comm] at h

omit [CompleteSpace H] in
public theorem kernelOperator_ae (L : X → H →L[ℝ] ℝ)
    (hL : ∀ u, AEStronglyMeasurable (fun x => L x u) μ) {g : X → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖L x‖ ≤ ‖g x‖) (u : H) :
    kernelOperator L hL hg hb u =ᵐ[μ] fun x => L x u :=
  (eval_memLp L hL hg hb u).coeFn_toLp

private theorem sum_sq_functional_le (b : HilbertBasis ι ℝ H) (s : Finset ι) (ℓ : H →L[ℝ] ℝ) :
    ∑ i ∈ s, ℓ (b i) ^ 2 ≤ ‖ℓ‖ ^ 2 := by
  let r := (InnerProductSpace.toDual ℝ H).symm ℓ
  have he (v : H) : ⟪r, v⟫_ℝ = ℓ v := InnerProductSpace.toDual_symm_apply
  have hh := b.orthonormal.sum_inner_products_le (s := s) r
  have hh' : ∑ i ∈ s, ⟪b i, r⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  calc
    _ = ∑ i ∈ s, ⟪b i, r⟫_ℝ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← he, real_inner_comm]
    _ ≤ ‖r‖ ^ 2 := hh'
    _ = _ := by exact congrArg (· ^ 2) ((InnerProductSpace.toDual ℝ H).symm.norm_map ℓ)

/-- A square-integrable pointwise operator-norm bound controls the sum of squared basis images. -/
public theorem kernelOperator_summable (b : HilbertBasis ι ℝ H) (L : X → H →L[ℝ] ℝ)
    (hL : ∀ u, AEStronglyMeasurable (fun x => L x u) μ) {g : X → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖L x‖ ≤ ‖g x‖) :
    Summable fun i => ‖kernelOperator L hL hg hb (b i)‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun x => L x (b i) ^ 2) μ :=
    (eval_memLp L hL hg hb (b i)).integrable_sq
  have hnorm (i : ι) : ‖kernelOperator L hL hg hb (b i)‖ ^ 2 = ∫ x, L x (b i) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [kernelOperator_ae L hL hg hb (b i)] with x hx
    rw [hx, Real.inner_apply, pow_two]
  refine summable_of_sum_le (fun _ => sq_nonneg _) (c := ∫ x, g x ^ 2 ∂μ) fun s => ?_
  simp_rw [hnorm]
  rw [← integral_finsetSum s (fun i _ => hi i)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hg.integrable_sq ?_
  filter_upwards [hb] with x hx
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sum_sq_functional_le b s (L x)).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)

end Kernel

end Phi44.Proofs.Linear
