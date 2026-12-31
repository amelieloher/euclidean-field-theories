module

public import SigmaModel.Statements.Lift.GaussianBounds
public import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.MatrixError
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Weighted
public import SigmaModel.Statements.Obs.Assembly

/-!
# LiftGaussianCovBounds

The polynomial covariance has uniform weighted kernel bounds and exponentially small
relative precision error, as required in L3950–L3956 and L3975–L3979.
-/

public section

open scoped Matrix

namespace SigmaModel

open Bg

private theorem entry_bound_of_quadratic {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hM : ∀ v : I → ℝ, (∑ i, ((M *ᵥ v) i) ^ 2) ≤ E ^ 2 * ∑ i, v i ^ 2)
    (i j : I) : |M i j| ≤ E := by
  have h := hM (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  have hv : (∑ k : I, ((Pi.single j 1 : I → ℝ) k) ^ 2) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  rw [hv, mul_one] at h
  apply (sq_le_sq₀ (abs_nonneg _) hE).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun k => (M.col j k) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h

private theorem geometric_ceil_bound {ρ s : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ρ ^ (⌈s ^ 2⌉₊ + 1) ≤ Real.exp (Real.log ρ * s ^ 2) := by
  rw [← Real.exp_log hρ, ← Real.exp_nat_mul, Real.exp_le_exp]
  rw [Real.log_exp, mul_comm (Real.log ρ)]
  apply mul_le_mul_of_nonpos_right _ (Real.log_neg hρ hρ').le
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem LiftGaussianCovBounds.proof : LiftGaussianCovBounds.Stmt := by
  intro c C a B V hc hcC ha hB hV
  obtain ⟨b, L, hb, _, hL, hWeighted⟩ := InverseSqrtWeighted.proof c C a B V hc hcC ha hB hV
  obtain ⟨E, ρ, hE, hρ, hρ', hError⟩ := InverseSqrtMatrixError.proof c C hc hcC
  let K := max (L * L) E
  refine ⟨b, K, -Real.log ρ, hb, hE.trans_le (le_max_right _ _),
    neg_pos.mpr (Real.log_neg hρ hρ'), ?_⟩
  intro I _ _ d H hd hdiag htri hcard hH hkernel s _
  let N := ⌈s ^ 2⌉₊
  let R := invSqrtMatrix C N H
  change (R * R).PosDef ∧ KernelLe d b (R * R) K K ∧
    ∀ i j, |(H * (R * R) - 1) i j| ≤ K * Real.exp (-(-Real.log ρ) * s ^ 2)
  obtain ⟨hR, hM⟩ := hError I H hH N
  have hRR := Matrix.PosDef.conjTranspose_mul_self R hR.mulVec_injective
  rw [hR.isHermitian.eq] at hRR
  refine ⟨hRR, ?_, ?_⟩
  · have hRkernel : KernelLe d b R L L := hWeighted I d H hd hdiag htri hcard hH hkernel N
    have hd₀ : ∀ i j, 0 ≤ d i j := fun i j => (hd i j).1
    have hprod := (KernelProduct.proof I I I ℝ d d d b R R L L L L
      hb.le hL.le hL.le hL.le hL.le hd₀ hd₀ htri hRkernel hRkernel).2
    have heq : (fun i j => ∑' k, R i k * R k j) = R * R := by
      funext i j
      rw [tsum_fintype, Matrix.mul_apply]
    rw [heq] at hprod
    exact kernelLe_mono hd₀ le_rfl (le_max_left _ _) (le_max_left _ _) hprod
  · intro i j
    rw [neg_neg]
    calc
      _ ≤ E * ρ ^ (N + 1) := entry_bound_of_quadratic _ (by positivity) hM i j
      _ ≤ E * Real.exp (Real.log ρ * s ^ 2) :=
        mul_le_mul_of_nonneg_left (geometric_ceil_bound hρ hρ') hE.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end SigmaModel
