module

public import Phi44.Defs.S8a.Symbols
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bilinear products of periodised columns

Tiling both summed sites gives a sum on the lattice with only the middle
convolution kernel still periodised. A summable majorant independent of
the side length then permits passage to the infinite lattice.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Z4Kernels

private noncomputable def per (N : ℕ) (k : Site → ℝ) (z : Site) : ℝ :=
  ∑' v : Site, k (z + (N : ℤ) • v)

private theorem per_bound (N : ℕ) [NeZero N] (k : Site → ℝ) (hk : Summable k) (z : Site) :
    ‖per N k z‖ ≤ ∑' v, |k v| := by
  have hh := hk.abs.comp_injective (refZ4_period_injective N z)
  refine (norm_tsum_le_tsum_norm ?_).trans
    (tsum_comp_le_tsum_of_inj hk.abs (fun _ => abs_nonneg _) (refZ4_period_injective N z))
  simpa only [Real.norm_eq_abs, Function.comp_def] using hh

private theorem per_shift (N : ℕ) (k : Site → ℝ) (z w : Site) :
    per N k (z + (N : ℤ) • w) = per N k z := by
  unfold per
  rw [← (Equiv.addLeft w).tsum_eq (fun v : Site => k (z + (N : ℤ) • v))]
  simp only [Equiv.coe_addLeft, smul_add, add_assoc]

/-- On a growing sequence of tori, the product of two periodised lattice
columns across a periodised difference kernel tends to the lattice product. -/
public theorem tendsto_periodized_sandwich (f k g : Site → ℝ)
    (hf : Summable f) (hk : Summable k) (hg : Summable g)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => ∑ a : TorusSite (L n), ∑ b : TorusSite (L n),
      (∑' v : Site, f (torusLift a + (L n : ℤ) • v)) *
      (∑' v : Site, k (torusLift a - torusLift b + (L n : ℤ) • v)) *
      (∑' v : Site, g (torusLift b + (L n : ℤ) • v))) atTop
      (𝓝 (∑' z : Site × Site, f z.1 * k (z.1 - z.2) * g z.2)) := by
  let B := ∑' v, |k v|
  let F (n : ℕ) (z : Site × Site) := f z.1 * per (L n) k (z.1 - z.2) * g z.2
  have hB (n : ℕ) (z : Site × Site) : ‖F n z‖ ≤ (|f z.1| * B) * |g z.2| := by
    simp only [F, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (per_bound (L n) k hk _) (abs_nonneg _)) (abs_nonneg _)
  have hmajor : Summable (fun z : Site × Site => (|f z.1| * B) * |g z.2|) :=
    (hf.abs.mul_right B).mul_of_nonneg hg.abs (fun _ => by positivity) (fun _ => abs_nonneg _)
  have hs (n : ℕ) := hmajor.of_norm_bounded (hB n)
  have hlimit := tendsto_tsum_of_dominated_convergence hmajor (fun z : Site × Site =>
    (((refZ4_tendsto_periodize k hk (z.1 - z.2)).comp hL).const_mul (f z.1)).mul_const (g z.2))
    (Eventually.of_forall hB)
  refine hlimit.congr' (Eventually.of_forall fun n => ?_)
  change ∑' z, F n z = _
  rw [Summable.tsum_prod (hs n), ← refZ4_tsum_tile (M := L n) _ (hs n).prod]
  apply Finset.sum_congr rfl
  intro a _
  let M := L n
  let R (v : Site) := torusLift a + (M : ℤ) • v
  have hrow (v : Site) :
      ∑' y : Site, F n (R v, y) =
        f (R v) * ∑ b : TorusSite M, per M k (torusLift a - torusLift b) * per M g (torusLift b) := by
    rw [← refZ4_tsum_tile (M := M) _ ((hs n).prod_factor (R v)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have he (w : Site) : R v - (torusLift b + (M : ℤ) • w) =
        (torusLift a - torusLift b) + (M : ℤ) • (v - w) := by
      unfold R
      rw [smul_sub]
      abel
    change (∑' w : Site, f (R v) * per M k (R v - (torusLift b + (M : ℤ) • w)) *
      g (torusLift b + (M : ℤ) • w)) = _
    simp only [he, per_shift, mul_assoc, tsum_mul_left]
    rfl
  change (∑' v, ∑' y, F n (R v, y)) = _
  simp only [hrow, tsum_mul_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change per M f (torusLift a) * (per M k (torusLift a - torusLift b) * per M g (torusLift b)) =
      (per M f (torusLift a) * per M k (torusLift a - torusLift b)) * per M g (torusLift b)
  rw [mul_assoc]

end Phi44.Proofs.Z4Kernels
