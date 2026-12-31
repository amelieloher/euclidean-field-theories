module

public import SigmaModel.Proofs.Geom.HarmonicTrace.Trace

/-!
# Fischer decomposition, P2:L5139–5142

Iterate the trace splitting in the homogeneous tensor carrier.
-/

public section

namespace SigmaModel.HarmonicTrace

open Bg Finset
open scoped InnerProductSpace

noncomputable section

private theorem zero_traceless (n l : ℕ) :
    IsSymmetricTraceless (0 : SpinTensor n l) :=
  (Harmonics.isSymmetricTraceless_iff_mem _).mpr (Submodule.zero_mem _)

private theorem update_traceless {n l : ℕ} {B : (k : ℕ) → SpinTensor n k}
    (hB : ∀ k, IsSymmetricTraceless (B k)) {H : SpinTensor n l}
    (hH : IsSymmetricTraceless H) :
    ∀ k, IsSymmetricTraceless (Function.update B l H k) := by
  intro k
  by_cases hk : k = l
  · subst k
    simpa only [Function.update_self] using hH
  · simpa only [Function.update_of_ne hk] using hB k

private theorem decompose_low {n r : ℕ} (hr : r < 2) (T : SpinTensor n r) :
    ∃ B : (l : ℕ) → SpinTensor n l, (∀ l, IsSymmetricTraceless (B l)) ∧
      ∀ z : Amb n, inner ℝ T (spinPower r z) =
        ∑ s ∈ range (r / 2 + 1), ‖z‖ ^ (2 * s) *
          inner ℝ (B (r - 2 * s)) (spinPower (r - 2 * s) z) := by
  obtain ⟨H, hH, he⟩ := low_degree hr T
  let B := Function.update (fun l => (0 : SpinTensor n l)) r H
  refine ⟨B, update_traceless (zero_traceless n) hH, fun z => ?_⟩
  have h0 : r / 2 = 0 := by omega
  simp [h0, B, he z]

/-- Every homogeneous tensor polynomial is a sum of radial powers times
symmetric traceless tensor polynomials. -/
theorem decompose (n r : ℕ) (T : SpinTensor n r) :
    ∃ B : (l : ℕ) → SpinTensor n l, (∀ l, IsSymmetricTraceless (B l)) ∧
      ∀ z : Amb n, inner ℝ T (spinPower r z) =
        ∑ s ∈ range (r / 2 + 1), ‖z‖ ^ (2 * s) *
          inner ℝ (B (r - 2 * s)) (spinPower (r - 2 * s) z) := by
  induction r using Nat.twoStepInduction with
  | zero => exact decompose_low (by omega) T
  | one => exact decompose_low (by omega) T
  | more r ih _ =>
    obtain ⟨H, hH, U, he⟩ := split_trace T
    obtain ⟨B, hB, hrec⟩ := ih U
    let A := Function.update B (r + 2) H
    refine ⟨A, update_traceless hB hH, fun z => ?_⟩
    rw [show (r + 2) / 2 + 1 = r / 2 + 1 + 1 by omega, sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, A, Function.update_self]
    rw [he z, hrec z, mul_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intro s hs
    have hd : r + 2 - 2 * (s + 1) = r - 2 * s := by omega
    have hn : r - 2 * s ≠ r + 2 := by omega
    rw [hd, Function.update_of_ne hn, Nat.mul_succ, pow_add]
    ring

end

end SigmaModel.HarmonicTrace
