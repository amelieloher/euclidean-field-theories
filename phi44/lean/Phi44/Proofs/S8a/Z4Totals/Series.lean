module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Differentiating a summable family on a parameter interval

The difference quotients are dominated by the summable derivative bound,
including at the endpoints of the interval (paper lines 1746 and 1758).
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.Z4Totals

public theorem hasDerivWithinAt_tsum_on_convex {ι : Type*} {f f' : ι → ℝ → ℝ}
    {B : ι → ℝ} {s : Set ℝ} {a : ℝ} (hs : Convex ℝ s) (ha : a ∈ s)
    (hB : Summable B) (hf : ∀ u ∈ s, Summable fun i => f i u)
    (hd : ∀ i u, u ∈ s → HasDerivWithinAt (f i) (f' i u) s u)
    (hb : ∀ i u, u ∈ s → ‖f' i u‖ ≤ B i) :
    HasDerivWithinAt (fun u => ∑' i, f i u) (∑' i, f' i a) s a := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have he : ∀ᶠ u in 𝓝[s \ {a}] a, u ∈ s ∧ u ≠ a := by
    have hh : ∀ᶠ u in 𝓝[s \ {a}] a, u ∈ s \ {a} := self_mem_nhdsWithin
    exact Filter.Eventually.mono hh fun _ h => ⟨h.1, h.2⟩
  have hlim := tendsto_tsum_of_dominated_convergence hB
    (fun i => hasDerivWithinAt_iff_tendsto_slope.mp (hd i a ha))
    (he.mono fun u ⟨hu, hne⟩ i => by
      have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (hd i) (hb i) ha hu
      have hpos : 0 < ‖u - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rwa [slope_def_field, norm_div, div_le_iff₀ hpos])
  apply hlim.congr'
  filter_upwards [he] with u hu
  simp only [slope_def_field, div_eq_mul_inv]
  rw [← Summable.tsum_sub (hf u hu.1) (hf a ha), tsum_mul_right]

end Phi44.Proofs.Z4Totals
