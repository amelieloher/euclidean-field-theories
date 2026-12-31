module

public import SigmaModel.Defs.FormCalc.Box

/-!
# Scaling the site costs

Homogeneity of the minimal pair and of the site energies, for L5410–L5422 and L5735–L5740.
-/

public section

open MeasureTheory

namespace SigmaModel.FormCalc

theorem minPair_smul {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (c : 𝕜) (u : E) :
    minPair G (c • u) = c • minPair G u := by
  have hp : WithLp.toLp 2 (c • u, (0 : F)) = c • WithLp.toLp 2 (u, (0 : F)) := by
    apply WithLp.ofLp_injective
    change (c • u, (0 : F)) = (c • u, c • (0 : F))
    rw [smul_zero]
  unfold minPair
  rw [hp, map_smul]

theorem siteEnergy_smul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} (c : 𝕜) (V : FormSp 𝕜 ν (p + 1)) (x : ι) :
    siteEnergy (c • V) x = ‖c‖ ^ 2 * siteEnergy V x := by
  unfold siteEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c V.val] with q hq
  change (∑ i : Fin n, ∑ I : Idx ι n p,
      ‖(c • V.val) q (Fin.cons (x, i) I)‖ ^ 2) = _
  rw [hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  change ‖(c • V.val q) (Fin.cons (x, i) I)‖ ^ 2 = _
  rw [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem labelCost_smul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} (w : ι → ℝ) (c : 𝕜)
    (V : FormSp 𝕜 ν (p + 1)) (x : ι) :
    labelCost w (c • V) x = ‖c‖ ^ 2 * labelCost w V x := by
  unfold labelCost
  rw [minPair_smul, WithLp.smul_fst, WithLp.smul_snd, siteEnergy_smul, siteEnergy_smul,
    mul_add]

end SigmaModel.FormCalc
