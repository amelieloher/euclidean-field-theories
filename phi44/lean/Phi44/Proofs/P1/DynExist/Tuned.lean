module

public import Phi44.Proofs.P1.DynExist.Moments
public import Phi44.Proofs.P1.DynExist.Setup
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The tuned sequence with uniform bounds

Shift the tuned tori by `N` so that the second and sixth Gibbs moments are bounded for all `M`, and the masses are bounded.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

theorem ConvergesLocallyWithMoments.shift {μs : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μs ν) (N : ℕ) :
    ConvergesLocallyWithMoments (fun M => μs (M + N)) ν := fun s F hF hP => by
  obtain ⟨h1, h2, h3⟩ := h s F hF hP
  exact ⟨h1, (tendsto_add_atTop_nat N).eventually h2, h3.comp (tendsto_add_atTop_nat N)⟩

theorem lintegral_pow_le {L : ℕ} [NeZero L] (μ : Measure (TorusField L)) (z : TorusSite L) (k : ℕ) {C : ℝ}
    (hi : Integrable (fun φ : TorusField L => φ z ^ (2 * k)) μ) (hle : ∫ φ, φ z ^ (2 * k) ∂μ ≤ C) :
    ∫⁻ φ, ENNReal.ofReal (φ z ^ (2 * k)) ∂μ ≤ ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun φ => (even_two_mul k).pow_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

theorem exists_tuned_sequence (D : TunedSetup) {lam : ℕ → ℝ} {g c : ℝ}
    (hlam : Tendsto lam atTop (𝓝 c)) {μ : Measure Field}
    (hconv : ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (lam M) g)) μ) :
    ∃ N : ℕ, ∃ C C6 Λ2 : ℝ, 0 ≤ C ∧ 0 ≤ C6 ∧
      (∀ M (z : TorusSite (D.side (M + N))),
        ∫⁻ φ, ENNReal.ofReal (φ z ^ 2) ∂torusGibbs (D.side (M + N)) (lam (M + N)) g ≤ ENNReal.ofReal C) ∧
      (∀ M (z : TorusSite (D.side (M + N))),
        ∫⁻ φ, ENNReal.ofReal (φ z ^ 6) ∂torusGibbs (D.side (M + N)) (lam (M + N)) g ≤ ENNReal.ofReal C6) ∧
      (∀ M, lam (M + N) ^ 2 ≤ Λ2) := by
  obtain ⟨C1, h1⟩ := gibbs_moment_bound D.side lam g hconv 1
  obtain ⟨C3, h3⟩ := gibbs_moment_bound D.side lam g hconv 3
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h3)
  obtain ⟨B, hB⟩ := (hlam.norm).bddAbove_range
  refine ⟨N, max C1 0, max C3 0, B ^ 2, le_max_right _ _, le_max_right _ _, fun M z => ?_, fun M z => ?_, fun M => ?_⟩
  · exact lintegral_pow_le _ z 1 ((hN (M + N) (Nat.le_add_left _ _)).1 z).1 (((hN (M + N) (Nat.le_add_left _ _)).1 z).2.trans (le_max_left _ _))
  · exact lintegral_pow_le _ z 3 ((hN (M + N) (Nat.le_add_left _ _)).2 z).1
      (((hN (M + N) (Nat.le_add_left _ _)).2 z).2.trans (le_max_left _ _))
  · have := hB ⟨M + N, rfl⟩
    have h0 := norm_nonneg (lam (M + N))
    calc lam (M + N) ^ 2 = ‖lam (M + N)‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ B ^ 2 := pow_le_pow_left₀ h0 this 2

end Phi44.Proofs.DynExist
