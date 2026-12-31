module

public import SigmaModel.Defs.FormCalc.Labels
public import SigmaModel.Proofs.FormCalc.Divergence.SitePairBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuous multiplication by site weights on one-forms, L7470–L7476.
The array construction adapts this repository's Bg/Forms/Localisation/Cutoffs.lean. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.RangeDissipationTools

open FormCalc

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n : ℕ}
  {ν : Measure (Config ι n)}

private noncomputable def weightArray (w : ι → ℝ) : Arr 𝕜 ι n 1 →L[𝕜] Arr 𝕜 ι n 1 :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Idx ι n 1 => 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => (w (I 0).1 : 𝕜) • PiLp.proj 2 _ I)

private theorem weightArray_mem (w : ι → ℝ) (q : Config ι n) (v : Arr 𝕜 ι n 1)
    (hv : v ∈ fibre 𝕜 q 1) : weightArray w v ∈ fibre 𝕜 q 1 := by
  classical
  refine ⟨fun _ k l h => (h (Subsingleton.elim k l)).elim, ?_⟩
  intro I k x
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change ∑ i, _ = 0
  simp only [show ∀ J : Idx ι n 1, weightArray w v J = (w (J 0).1 : 𝕜) * v J
    from fun _ => rfl, Function.update_self, mul_left_comm _ (↑(w x) : 𝕜), ← Finset.mul_sum]
  rw [hv.2 I 0 x, mul_zero]

private noncomputable def weightLp (w : ι → ℝ) :
    Lp (Arr 𝕜 ι n 1) 2 ν →L[𝕜] Lp (Arr 𝕜 ι n 1) 2 ν :=
  (weightArray (𝕜 := 𝕜) (n := n) w).compLpL 2 ν

private theorem weightLp_mem (w : ι → ℝ) (v : FormSp 𝕜 ν 1) :
    weightLp w v.val ∈ formSpace 𝕜 ν 1 := by
  change ∀ᵐ q ∂ν, weightLp w v.val q ∈ fibre 𝕜 q 1
  have h := (weightArray (𝕜 := 𝕜) (n := n) w).coeFn_compLpL (p := 2) v.val
  filter_upwards [v.property, h] with q hv hq
  change weightLp w v.val q = weightArray w (v.val q) at hq
  rw [hq]
  exact weightArray_mem w q _ hv

/-- Sitewise real multiplication is a bounded linear map on degree-one forms. -/
noncomputable def weightMap (w : ι → ℝ) : FormSp 𝕜 ν 1 →L[𝕜] FormSp 𝕜 ν 1 :=
  ((weightLp w).comp (formSpace 𝕜 ν 1).subtypeL).codRestrict _ (weightLp_mem w)

/-- The multiplier is represented by pointwise multiplication on labels. -/
theorem weightMap_ae (w : ι → ℝ) (v : FormSp 𝕜 ν 1) :
    IsLabelMul (fun l => w (l 0)) v (weightMap w v) := by
  filter_upwards [(weightArray (𝕜 := 𝕜) (n := n) w).coeFn_compLpL (p := 2) v.val]
    with q hq I
  exact (congrArg (fun a : Arr 𝕜 ι n 1 => a I) hq).trans rfl

/-- Moving both weights to one argument of an inner product. -/
theorem weightMap_inner (w : ι → ℝ) (v z : FormSp 𝕜 ν 1) :
    ⟪weightMap (fun x => w x ^ 2) v, z⟫_𝕜 = ⟪weightMap w v, weightMap w z⟫_𝕜 := by
  rw [Submodule.coe_inner, Submodule.coe_inner, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightMap_ae (fun x => w x ^ 2) v, weightMap_ae w v,
    weightMap_ae w z] with q h₂ hv hz
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro I _
  rw [h₂ I, hv I, hz I, map_mul, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal]
  push_cast
  ring

/-- Multiplication squares each site's energy budget. -/
theorem weightMap_siteEnergy (w : ι → ℝ) (v : FormSp 𝕜 ν 1) (x : ι) :
    siteEnergy (weightMap w v) x = w x ^ 2 * siteEnergy v x := by
  unfold siteEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [weightMap_ae w v] with q hq
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro I _
  rw [hq (Fin.cons (x, i) I)]
  simp [labels, norm_mul, mul_pow, sq_abs]

end SigmaModel.RangeDissipationTools
