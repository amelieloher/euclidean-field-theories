module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Smooth sums on a convex set that contains a part of its boundary

For the last sentence of Step 3 in the proof of Proposition 7.1 (`paper/phi44eps.tex`, lines 1742–1744). Mathlib's `contDiff_tsum` is for the whole space; here the derivatives are those within a convex set
with unique derivatives.

* `contDiffOn_tsum`: a sum with summable bounds of the derivatives up to the order `k` is of class `C^k`.
* `iteratedFDerivWithin_tsum`: it can be differentiated term by term.
-/

public section

open Filter Set
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.FlowSmooth

section Series

variable {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {K : Set E}

private theorem hasFDerivWithinAt_tsum (hK : Convex ℝ K) {f : T → E → F} {f' : T → E → E →L[ℝ] F} {u : T → ℝ} (hu : Summable u)
    (hf : ∀ t, ∀ p ∈ K, HasFDerivWithinAt (f t) (f' t p) K p) (hb : ∀ t, ∀ p ∈ K, ‖f' t p‖ ≤ u t) (h0 : ∀ p ∈ K, Summable fun t => f t p) {p : E} (hp : p ∈ K) :
    HasFDerivWithinAt (fun p => ∑' t, f t p) (∑' t, f' t p) K p := by
  have hs' : Summable fun t => f' t p := hu.of_norm_bounded fun t => hb t p hp
  have hlip (t : T) (q : E) (hq : q ∈ K) : ‖f t q - f t p‖ ≤ u t * ‖q - p‖ := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf t) (hb t) hp hq
  rw [hasFDerivWithinAt_iff_tendsto]
  have h1 : Tendsto (fun q => ∑' t, ‖q - p‖⁻¹ • (f t q - f t p - f' t p (q - p))) (𝓝[K] p) (𝓝 (∑' _ : T, (0 : F))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun t => 2 * u t) (hu.mul_left 2) (fun t => ?_) ?_
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_smul, norm_inv, norm_norm] using hasFDerivWithinAt_iff_tendsto.1 (hf t p hp)
    · filter_upwards [self_mem_nhdsWithin] with q hq t
      have h2 : ‖f t q - f t p - f' t p (q - p)‖ ≤ 2 * u t * ‖q - p‖ := by
        have h3 := (f' t p).le_of_opNorm_le (hb t p hp) (q - p)
        have h4 := norm_sub_le (f t q - f t p) (f' t p (q - p))
        linarith [hlip t q hq]
      have h5 : 0 ≤ u t := (norm_nonneg _).trans (hb t p hp)
      rw [norm_smul, norm_inv, norm_norm]
      rcases (norm_nonneg (q - p)).eq_or_lt with h | h
      · rw [← h, inv_zero, zero_mul]
        positivity
      · rwa [inv_mul_le_iff₀ h, mul_comm]
  rw [tsum_zero] at h1
  refine (tendsto_zero_iff_norm_tendsto_zero.1 h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h2 : Summable fun t => f' t p (q - p) := hs'.mapL (ContinuousLinearMap.apply ℝ F (q - p))
  rw [tsum_const_smul'' , norm_smul, norm_inv, norm_norm, ((h0 q hq).sub (h0 p hp)).tsum_sub h2, (h0 q hq).tsum_sub (h0 p hp)]
  congr 3
  exact ((ContinuousLinearMap.apply ℝ F (q - p)).map_tsum hs').symm

theorem iteratedFDerivWithin_tsum (hK : Convex ℝ K) (hd : UniqueDiffOn ℝ K) {k : ℕ} {f : T → E → F} (hf : ∀ t, ContDiffOn ℝ k (f t) K) {u : T → ℝ} (hu : Summable u)
    (hb : ∀ t, ∀ j ≤ k, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ j (f t) K p‖ ≤ u t) {j : ℕ} (hj : j ≤ k) :
    ∀ p ∈ K, iteratedFDerivWithin ℝ j (fun p => ∑' t, f t p) K p = ∑' t, iteratedFDerivWithin ℝ j (f t) K p := by
  induction j with
  | zero =>
    intro p hp
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ j ih =>
    intro p hp
    have hj' : (j : ℕ∞ω) < k := by exact_mod_cast hj
    have h1 := hasFDerivWithinAt_tsum hK (f := fun t => iteratedFDerivWithin ℝ j (f t) K) (f' := fun t => fderivWithin ℝ (iteratedFDerivWithin ℝ j (f t) K) K) hu
      (fun t q hq => ((hf t).differentiableOn_iteratedFDerivWithin hj' hd q hq).hasFDerivWithinAt)
      (fun t q hq => by
        rw [norm_fderivWithin_iteratedFDerivWithin]
        exact hb t _ hj q hq)
      (fun q hq => hu.of_norm_bounded fun t => hb t j (by omega) q hq) hp
    simp only [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply]
    rw [fderivWithin_congr (ih (by omega)) (ih (by omega) p hp), h1.fderivWithin (hd p hp)]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm.toContinuousLinearEquiv.map_tsum

theorem contDiffOn_tsum (hK : Convex ℝ K) (hd : UniqueDiffOn ℝ K) {k : ℕ} {f : T → E → F} (hf : ∀ t, ContDiffOn ℝ k (f t) K) {u : T → ℝ} (hu : Summable u)
    (hb : ∀ t, ∀ j ≤ k, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ j (f t) K p‖ ≤ u t) : ContDiffOn ℝ k (fun p => ∑' t, f t p) K := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn hd]
  constructor
  · intro j hj
    have hj' : j ≤ k := by exact_mod_cast hj
    refine ContinuousOn.congr ?_ (iteratedFDerivWithin_tsum hK hd hf hu hb hj')
    exact continuousOn_tsum (fun t => (hf t).continuousOn_iteratedFDerivWithin (by exact_mod_cast hj') hd) hu fun t p hp => hb t j hj' p hp
  · intro j hj p hp
    have hj' : j + 1 ≤ k := by exact_mod_cast hj
    have h1 := hasFDerivWithinAt_tsum hK (f := fun t => iteratedFDerivWithin ℝ j (f t) K) (f' := fun t => fderivWithin ℝ (iteratedFDerivWithin ℝ j (f t) K) K) hu
      (fun t q hq => ((hf t).differentiableOn_iteratedFDerivWithin (by exact_mod_cast hj') hd q hq).hasFDerivWithinAt)
      (fun t q hq => by
        rw [norm_fderivWithin_iteratedFDerivWithin]
        exact hb t _ hj' q hq)
      (fun q hq => hu.of_norm_bounded fun t => hb t j (by omega) q hq) hp
    exact h1.differentiableWithinAt.congr (iteratedFDerivWithin_tsum hK hd hf hu hb (by omega)) (iteratedFDerivWithin_tsum hK hd hf hu hb (by omega) p hp)

end Series

end Phi44Eps.Proofs.FlowSmooth
