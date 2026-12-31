module

public import SigmaModel.Statements.Geom.HarmonicTrace
public import SigmaModel.Proofs.Geom.HarmonicTrace.Decomposition
public import SigmaModel.Proofs.Geom.HarmonicTrace.Normalization

/-!
# HarmonicTraceDecomposition, P2:L5139–5157

The finite-dimensional coefficient bound follows by decomposing each coordinate
basis tensor once, then extending linearly. The normalization is uniform over
all admissible supplied harmonic projections.
-/

public section

namespace SigmaModel

open Bg Finset HarmonicTrace
open scoped InnerProductSpace

noncomputable section

private theorem basis_expansion {n r : ℕ} (T : SpinTensor n r) :
    (∑ i : Fin r → Fin n, T i • EuclideanSpace.single i 1) = T := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin r → Fin n) ℝ).sum_repr T

private theorem combine_norm {n r l : ℕ} (T : SpinTensor n r)
    (A : (Fin r → Fin n) → SpinTensor n l) :
    ‖∑ i, T i • A i‖ ≤ (∑ i, ‖A i‖) * ‖T‖ := by
  calc
    ‖∑ i, T i • A i‖ ≤ ∑ i, ‖T i • A i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖T‖ * ‖A i‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le T i) (norm_nonneg _)
    _ = (∑ i, ‖A i‖) * ‖T‖ := by rw [← mul_sum, mul_comm]

private theorem combine_eval {n r : ℕ} (T : SpinTensor n r)
    (A : (Fin r → Fin n) → (l : ℕ) → SpinTensor n l)
    (hrep : ∀ i : Fin r → Fin n, ∀ z : Amb n,
      inner ℝ (EuclideanSpace.single i 1) (spinPower r z) =
        ∑ s ∈ range (r / 2 + 1), ‖z‖ ^ (2 * s) *
          inner ℝ (A i (r - 2 * s)) (spinPower (r - 2 * s) z))
    (z : Amb n) :
    inner ℝ T (spinPower r z) =
      ∑ s ∈ range (r / 2 + 1), ‖z‖ ^ (2 * s) *
        inner ℝ (∑ i, T i • A i (r - 2 * s)) (spinPower (r - 2 * s) z) := by
  calc
    _ = inner ℝ (∑ i, T i • EuclideanSpace.single i 1) (spinPower r z) :=
      congrArg (fun U => inner ℝ U (spinPower r z)) (basis_expansion T).symm
    _ = ∑ i, T i * inner ℝ (EuclideanSpace.single i 1) (spinPower r z) := by
      simp only [sum_inner, real_inner_smul_left]
    _ = ∑ i, ∑ s ∈ range (r / 2 + 1), T i *
        (‖z‖ ^ (2 * s) * inner ℝ (A i (r - 2 * s)) (spinPower (r - 2 * s) z)) := by
      apply sum_congr rfl
      intro i _
      rw [hrep i z, mul_sum]
    _ = ∑ s ∈ range (r / 2 + 1), ∑ i, T i *
        (‖z‖ ^ (2 * s) * inner ℝ (A i (r - 2 * s)) (spinPower (r - 2 * s) z)) :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      rw [sum_inner, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [real_inner_smul_left]
      ring


private theorem bounded_decompose (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : SpinTensor n r,
      ∃ B : (l : ℕ) → SpinTensor n l,
        (∀ l, IsSymmetricTraceless (B l)) ∧
        (∀ l ≤ r, ‖B l‖ ≤ C * ‖T‖) ∧
        ∀ z : Amb n, inner ℝ T (spinPower r z) =
          ∑ s ∈ range (r / 2 + 1), ‖z‖ ^ (2 * s) *
            inner ℝ (B (r - 2 * s)) (spinPower (r - 2 * s) z) := by
  classical
  choose A hA hrep using fun i : Fin r → Fin n =>
    decompose n r (EuclideanSpace.single i 1)
  let C := 1 + ∑ l ∈ range (r + 1), ∑ i, ‖A i l‖
  refine ⟨C, by dsimp [C]; positivity, fun T => ?_⟩
  let B (l : ℕ) : SpinTensor n l := ∑ i, T i • A i l
  refine ⟨B, fun l => ?_, fun l hl => ?_, combine_eval T A hrep⟩
  · apply (Harmonics.isSymmetricTraceless_iff_mem _).mpr
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((Harmonics.isSymmetricTraceless_iff_mem _).mp (hA i l))
  · have hC : (∑ i, ‖A i l‖) ≤ C := by
      have hle := single_le_sum (f := fun k => ∑ i, ‖A i k‖)
        (fun k _ => sum_nonneg fun i _ => norm_nonneg (A i k))
        (show l ∈ range (r + 1) from mem_range.mpr (by omega))
      dsimp [C]
      linarith
    exact (combine_norm T (fun i => A i l)).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem HarmonicTraceDecomposition.proof : HarmonicTraceDecomposition.Stmt := by
  intro n r hn
  obtain ⟨C, hC, hdec⟩ := bounded_decompose n r
  refine ⟨C, hC, fun P c hc T => ?_⟩
  obtain ⟨A, hA, hnorm, heval⟩ := hdec T
  refine ⟨fun s => (c (r - 2 * s.val))⁻¹ • A (r - 2 * s.val), ?_, fun z => ?_⟩
  · intro s
    let l := r - 2 * s.val
    have hl : l ≤ r := Nat.sub_le _ _
    have hp := hc l hl
    change ‖(c l)⁻¹ • A l‖ ≤ C * ‖T‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.1.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_normalization_le_one (by omega) hp)).trans (hnorm l hl)
  · rw [heval z, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro s _
    rw [normalized_pairing (hc _ (Nat.sub_le _ _)) (hA _) z]

end

end SigmaModel
