module

public import YMFlow.M1.Proofs.Sbar.TorusSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {L : ℕ+}

/-- The fibre sum: the `Σ_{x} Σ_Y` of a quantity controlled by the sum over the pairs `p` with `key p = Y`
is controlled by the sum over all the pairs, counted with the number of `x`. -/
theorem tsum_fiber_le {ι : Type} (P : ι → Finset (Link ℤ) → Prop) [∀ x Y, Decidable (P x Y)]
    (S : Finset (PointSym × Finset (Link (Torus L)))) (g : PointSym × Finset (Link (Torus L)) → ℝ≥0∞)
    (c0 : ℝ≥0∞) (T : ι → Finset (Link ℤ) → ℝ≥0∞)
    (H1 : ∀ x Y, P x Y → T x Y ≤ c0 * ∑ p ∈ S.filter (fun p => key p = Y), g p)
    (H2 : ∀ Y (a : ℝ≥0∞), ∑' x, (if P x Y then a else 0) ≤ (Y.card : ℝ≥0∞) * a) :
    ∑' x, ∑' Y, (if P x Y then T x Y else 0) ≤ c0 * ∑ p ∈ S, ((key p).card : ℝ≥0∞) * g p := by
  have hx : ∀ x : ι, ∑' Y : Finset (Link ℤ), (if P x Y then c0 * ∑ p ∈ S.filter (fun p => key p = Y), g p else 0) =
      c0 * ∑ p ∈ S, (if P x (key p) then g p else 0) := by
    intro x
    have h1 : ∀ Y : Finset (Link ℤ), (if P x Y then c0 * ∑ p ∈ S.filter (fun p => key p = Y), g p else 0) =
        c0 * ∑ p ∈ S, (if key p = Y then (if P x Y then g p else 0) else 0) := by
      intro Y
      by_cases h : P x Y
      · simp [h, Finset.sum_filter]
      · simp [h]
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tsum_eq_single (key p)]
    · simp
    · intro Y hY
      simp [Ne.symm hY]
  calc ∑' x, ∑' Y, (if P x Y then T x Y else 0)
      ≤ ∑' x, ∑' Y : Finset (Link ℤ), (if P x Y then c0 * ∑ p ∈ S.filter (fun p => key p = Y), g p else 0) :=
        ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun Y => by
          by_cases h : P x Y
          · simpa [h] using H1 x Y h
          · simp [h]
    _ = ∑' x, c0 * ∑ p ∈ S, (if P x (key p) then g p else 0) := tsum_congr hx
    _ = c0 * ∑ p ∈ S, ∑' x, (if P x (key p) then g p else 0) := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ c0 * ∑ p ∈ S, ((key p).card : ℝ≥0∞) * g p := by
        gcongr with p _
        exact H2 (key p) (g p)

end YMFlow.M1.Sbar
