module

public import Phi44.Statements.Foundations.P1.ContinuumGFF
import Phi44.Proofs.P1.W2.BumpPacking
import Phi44.Proofs.P1.W2.FourierTrace

/-! Uniform Sobolev and continuum variance bounds for the translated unit
bumps of paper lines 3407–3411. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

/-- Translated unit bumps have common positive mass and uniform bounds
for the two Sobolev norms and for the continuum standard deviation. -/
theorem exists_bumps_with_bounds (hCont : ContinuumObjectsWellDefinedOnCubes.Stmt) :
    ∃ m > (0 : ℝ), ∃ B > (0 : ℝ), ∃ M > (0 : ℝ),
      ∀ (a : Fin 4 → ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ), ∃ u : TestFn (cube a 1 O),
        (∀ x, 0 ≤ u x) ∧ (∫ x, u x) = m ∧
        (∃ c : Fin 4 → ℝ, ∀ x, u x ≠ 0 → euclidNorm (x - c) ≤ 1 / 8) ∧
        sobolevNorm 2 u ^ 2 ≤ ENNReal.ofReal B ∧
        sobolevNorm (3 / 2) u ^ 2 ≤ ENNReal.ofReal B ∧
        ∀ ν : ℝ, 1 / 2 ≤ ν → Real.sqrt (gffVariance ν u).toReal ≤ M := by
  obtain ⟨m, hm, f, hu⟩ := exists_unitBumps
  obtain ⟨u₀, _, _, hF₀, _⟩ := hu 0 1
  let T (t : ℝ) := ‖traceTestFrequency t (cube 0 1 1) u₀‖ ^ 2
  let B := T 2 + T (3 / 2) + 1
  let M := Real.sqrt (gffVariance (1 / 2) u₀).toReal + 1
  have hB : 0 < B := by dsimp [B, T]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨m, hm, B, hB, M, hM, fun a O => ?_⟩
  obtain ⟨u, hnonneg, hmass, hF, hsupp⟩ := hu a O
  have hmod (q : Fin 4 → ℝ) : ‖fourierR4 u q‖ₑ = ‖fourierR4 u₀ q‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, hF, hF₀]
  have hnorm (t : ℝ) : sobolevNorm t u ^ 2 = ENNReal.ofReal (T t) := by
    simp only [sobolevNorm, hmod]
    rw [← sobolevNorm, ← traceTestFrequency_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ⟨u, hnonneg, hmass, hsupp, ?_, ?_, ?_⟩
  · rw [hnorm]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B]
    linarith only [sq_nonneg ‖traceTestFrequency (3 / 2) (cube 0 1 1) u₀‖]
  · rw [hnorm]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B]
    linarith only [sq_nonneg ‖traceTestFrequency 2 (cube 0 1 1) u₀‖]
  · intro ν hν
    have htop : gffVariance (1 / 2) u₀ < ⊤ :=
      (hCont (1 / 2) (by norm_num) 0 1 1 u₀).2
    have hle : gffVariance ν u ≤ gffVariance (1 / 2) u₀ := by
      unfold gffVariance
      apply mul_le_mul_right
      apply lintegral_mono
      intro q
      dsimp only
      rw [hmod]
      exact ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hν (sq_nonneg _)))
    exact (Real.sqrt_le_sqrt (ENNReal.toReal_mono htop.ne hle)).trans
      (le_add_of_nonneg_right zero_le_one)

end Phi44.Proofs.W2
