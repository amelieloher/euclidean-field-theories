module

public import SigmaModel.Statements.FormCalc.Score
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# SitePairBounds
First-label energies and pairings of normalized arrays (L5410–L5414, L5463–L5474,
L5738–L5740, L5766–L5768). In degree two `arr` divides by `√2`, so the site
energy and pairings carry the factor `1/2` from L5739 and L5766.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc

section

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
  {ν : Measure (Config ι n)}

private noncomputable def sliceMap (x : ι) :
    Arr 𝕜 ι n (p + 1) →L[𝕜] EuclideanSpace 𝕜 (Fin n × Idx ι n p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun j => v (Fin.cons (x, j.1) j.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def slice (x : ι) :
    FormSp 𝕜 ν (p + 1) →L[𝕜] Lp (EuclideanSpace 𝕜 (Fin n × Idx ι n p)) 2 ν :=
  (sliceMap x).compLpL 2 ν |>.comp (formSpace 𝕜 ν (p + 1)).subtypeL

private theorem slice_ae (V : FormSp 𝕜 ν (p + 1)) (x : ι) :
    ∀ᵐ q ∂ν, slice x V q = sliceMap x (V.val q) := by
  simp only [slice, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have h := (sliceMap (𝕜 := 𝕜) (n := n) (p := p) x).coeFn_compLpL (p := 2) V.val
  exact h

private theorem slice_inner (V : FormSp 𝕜 ν (p + 1)) (x y : ι) :
    ⟪slice x V, slice y V⟫_𝕜 = sitePair V x y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [slice_ae V x, slice_ae V y] with q hx hy
  rw [hx, hy, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => mul_comm _ _

omit [Fintype ι] in
private theorem lp_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (U : Lp E 2 ν) : ‖U‖ ^ 2 = ∫ q, ‖U q‖ ^ 2 ∂ν := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← integral_ofReal]
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow] using (L2.inner_def (𝕜 := 𝕜) U U)

private theorem slice_energy_ae (V : FormSp 𝕜 ν (p + 1)) (x : ι) :
    (fun q => ‖slice x V q‖ ^ 2) =ᵐ[ν]
      fun q => ∑ i : Fin n, ∑ I : Idx ι n p, ‖V.val q (Fin.cons (x, i) I)‖ ^ 2 := by
  filter_upwards [slice_ae V x] with q hq
  rw [hq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

private theorem slice_energy (V : FormSp 𝕜 ν (p + 1)) (x : ι) :
    ‖slice x V‖ ^ 2 = siteEnergy V x :=
  (lp_norm_sq (𝕜 := 𝕜) (slice x V)).trans (integral_congr_ae (slice_energy_ae V x))

private theorem sum_slice_energy (V : FormSp 𝕜 ν (p + 1)) :
    ∑ x, siteEnergy V x = ‖V‖ ^ 2 := by
  simp_rw [← slice_energy V, lp_norm_sq (𝕜 := 𝕜)]
  rw [← integral_finsetSum]
  · change (∫ q, ∑ x, ‖slice x V q‖ ^ 2 ∂ν) = ‖V.val‖ ^ 2
    rw [lp_norm_sq (𝕜 := 𝕜)]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (slice_energy_ae V)] with q hq
    simp only [hq, EuclideanSpace.norm_sq_eq]
    rw [← (Fin.consEquiv (fun _ : Fin (p + 1) => ι × Fin n)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  · intro x _
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)

private theorem slice_pair_bound (V : FormSp 𝕜 ν (p + 1)) (x y : ι) (a b : ℝ) :
    2 * (a * b * RCLike.re (sitePair V x y)) ≤
      a ^ 2 * siteEnergy V x + b ^ 2 * siteEnergy V y := by
  have h := norm_sub_sq (𝕜 := 𝕜) ((a : 𝕜) • slice x V) ((b : 𝕜) • slice y V)
  simp only [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, slice_energy,
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, slice_inner] at h
  linarith only [h, sq_nonneg ‖(a : 𝕜) • slice x V - (b : 𝕜) • slice y V‖]

private noncomputable def weightedNorms (S : Finset ι) (a : ι → ℝ)
    (V : FormSp 𝕜 ν (p + 1)) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun x => √(a x) * ‖slice (x : ι) V‖

private theorem weightedNorms_norm (S : Finset ι) (a : ι → ℝ) (ha : ∀ x, 0 ≤ a x)
    (V : FormSp 𝕜 ν (p + 1)) :
    ‖weightedNorms S a V‖ = √(∑ x ∈ S, a x * siteEnergy V x) := by
  rw [EuclideanSpace.norm_eq, ← S.sum_coe_sort]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by
    change ‖√(a x) * ‖slice (x : ι) V‖‖ ^ 2 = a x * siteEnergy V x
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (ha x), slice_energy]

private theorem weighted_triangle (S : Finset ι) (a : ι → ℝ) (ha : ∀ x, 0 ≤ a x)
    (V V' : FormSp 𝕜 ν (p + 1)) :
    √(∑ x ∈ S, a x * siteEnergy (V + V') x) ≤
      √(∑ x ∈ S, a x * siteEnergy V x) + √(∑ x ∈ S, a x * siteEnergy V' x) := by
  simp_rw [← weightedNorms_norm S a ha]
  apply le_trans _ (norm_add_le (weightedNorms S a V) (weightedNorms S a V'))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [weightedNorms, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp]
  gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), ← mul_add, map_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

end

theorem SitePairBounds.proof : SitePairBounds.Stmt := by
  intro 𝕜 _ ι _ n p ν V V'
  refine ⟨sum_slice_energy V, fun x => ?_, slice_pair_bound V, fun S a ha => ?_⟩
  · rw [← slice_energy, ← slice_inner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    exact ⟨sq_nonneg _, rfl⟩
  · exact weighted_triangle S a ha V V'

end SigmaModel.FormCalc
