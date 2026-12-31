module

public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# HSGramTrace and HSGramPowerBounds (L2770, L2779, L3229–L3234)

A positive square root writes the traces as sums of squared norms. Cauchy–Schwarz compares
three successive traces, and the operator norm is bounded by the Hilbert–Schmidt norm.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

section

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem gram_root (A : F →L[ℂ] E) :
    ∃ D : E →L[ℂ] E, IsSelfAdjoint D ∧ D ^ 2 = A ∘L A.adjoint ∧
      ∀ x, ‖D x‖ ^ 2 = ‖A.adjoint x‖ ^ 2 := by
  let K := A ∘L A.adjoint
  let D := CFC.sqrt K
  have hD : IsSelfAdjoint D :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg K)).isSelfAdjoint
  have hs : D ^ 2 = K := CFC.sq_sqrt K
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr A.isPositive_self_comp_adjoint)
  refine ⟨D, hD, hs, fun x => ?_⟩
  apply Complex.ofReal_injective
  calc
    _ = ⟪D x, D x⟫_ℂ := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
      rfl
    _ = ⟪x, (D ^ 2) x⟫_ℂ := by
      rw [pow_two, mul_apply_eq_comp, ← D.adjoint_inner_right, hD.adjoint_eq]
    _ = ⟪A.adjoint x, A.adjoint x⟫_ℂ := by
      rw [hs, ContinuousLinearMap.comp_apply, ← A.adjoint_inner_left]
    _ = _ := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
      rfl

omit [CompleteSpace E] in
private theorem power_apply_norm_le (D : E →L[ℂ] E) (x : E) (n : ℕ) :
    ‖(D ^ (n + 1)) x‖ ≤ ‖D‖ ^ n * ‖D x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' D (n + 1), mul_apply_eq_comp, pow_succ' ‖D‖ n, mul_assoc]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private theorem inner_powers {D : E →L[ℂ] E} (hD : IsSelfAdjoint D) (a b : ℕ) (x : E) :
    ⟪(D ^ a) x, (D ^ b) x⟫_ℂ = ⟪x, (D ^ (a + b)) x⟫_ℂ := by
  rw [← (D ^ a).adjoint_inner_right, (hD.pow a).adjoint_eq, pow_add, mul_apply_eq_comp]

private theorem gram_power_diagonal {A : F →L[ℂ] E} {D : E →L[ℂ] E}
    (hD : IsSelfAdjoint D) (hK : D ^ 2 = A ∘L A.adjoint) (m : ℕ) (x : E) :
    ⟪x, ((A ∘L A.adjoint) ^ m) x⟫_ℂ = (‖(D ^ m) x‖ ^ 2 : ℝ) := by
  rw [← hK, ← pow_mul, two_mul, ← inner_powers hD, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

omit [CompleteSpace E] in
private theorem summable_sq_power (e : HilbertBasis ι ℂ E) {D : E →L[ℂ] E}
    (h : Summable fun i => ‖D (e i)‖ ^ 2) (m : ℕ) (hm : 1 ≤ m) :
    Summable fun i => ‖(D ^ m) (e i)‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (h.mul_left ((‖D‖ ^ n) ^ 2))
  intro i
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (power_apply_norm_le D (e i) n) 2

private theorem power_log_convex (e : HilbertBasis ι ℂ E) {D : E →L[ℂ] E}
    (hD : IsSelfAdjoint D) (hs : Summable fun i => ‖D (e i)‖ ^ 2) (m : ℕ) (hm : 1 ≤ m) :
    (∑' i, ‖(D ^ (m + 1)) (e i)‖ ^ 2) ^ 2 ≤
      (∑' i, ‖(D ^ m) (e i)‖ ^ 2) * ∑' i, ‖(D ^ (m + 2)) (e i)‖ ^ 2 := by
  let f (a : ℕ) (ha : 1 ≤ a) : lp (fun _ : ι => E) 2 :=
    ⟨fun i => (D ^ a) (e i), memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_sq_power e hs a ha)⟩
  let u := f m hm
  let v := f (m + 2) (by omega)
  have hinner : ⟪u, v⟫_ℂ = ((∑' i, ‖(D ^ (m + 1)) (e i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← (lp.hasSum_inner u v).tsum_eq, Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    change ⟪(D ^ m) (e i), (D ^ (m + 2)) (e i)⟫_ℂ = _
    rw [inner_powers hD, show m + (m + 2) = (m + 1) + (m + 1) by omega,
      ← inner_powers hD, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hu : (∑' i, ‖(D ^ m) (e i)‖ ^ 2) = ‖u‖ ^ 2 :=
    (KernelProof.hasSum_lp_norm_sq u).tsum_eq
  have hv : (∑' i, ‖(D ^ (m + 2)) (e i)‖ ^ 2) = ‖v‖ ^ 2 :=
    (KernelProof.hasSum_lp_norm_sq v).tsum_eq
  calc
    _ = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
    _ ≤ _ := by
      rw [hu, hv, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2

private theorem opNorm_sq_le_sum (e : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) (hs : Summable (fun i => ‖T (e i)‖ ^ 2)) :
    ‖T‖ ^ 2 ≤ ∑' i, ‖T (e i)‖ ^ 2 := by
  let s := ∑' i, ‖T (e i)‖ ^ 2
  have hnonneg : 0 ≤ s := tsum_nonneg fun _ => sq_nonneg _
  change ‖T‖ ^ 2 ≤ s
  rw [← Real.sq_sqrt hnonneg]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg s)).mpr
  apply T.opNorm_le_bound (Real.sqrt_nonneg s)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg s) (norm_nonneg x))).mp
  rw [mul_pow, Real.sq_sqrt hnonneg]
  have h := KernelProof.hasSum_basis_norm_sq e (T x)
  rw [← h.tsum_eq, show s * ‖x‖ ^ 2 = ∑' i, ‖T (e i)‖ ^ 2 * ‖x‖ ^ 2 from
    tsum_mul_right.symm]
  apply h.summable.tsum_le_tsum _ (hs.mul_right _)
  intro i
  have hi : ⟪e i, T x⟫_ℂ = ⟪T (e i), x⟫_ℂ := by
    conv_lhs => rw [← hT.adjoint_eq, T.adjoint_inner_right]
  rw [hi, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private theorem power_sum_bound (e : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) (hs : Summable (fun i => ‖T (e i)‖ ^ 2)) (j : ℕ) :
    (∑' i, ‖(T ^ (j + 1)) (e i)‖ ^ 2) ≤ (∑' i, ‖T (e i)‖ ^ 2) ^ (j + 1) := by
  let s := ∑' i, ‖T (e i)‖ ^ 2
  have hop : ‖T‖ ^ 2 ≤ s := opNorm_sq_le_sum e hT hs
  change _ ≤ s ^ (j + 1)
  rw [pow_succ s j, show s ^ j * s = ∑' i, s ^ j * ‖T (e i)‖ ^ 2 from tsum_mul_left.symm]
  apply (summable_sq_power e hs (j + 1) (by omega)).tsum_le_tsum _ (hs.mul_left _)
  intro i
  calc
    _ ≤ (‖T‖ ^ j * ‖T (e i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (power_apply_norm_le T (e i) j) 2
    _ = (‖T‖ ^ 2) ^ j * ‖T (e i)‖ ^ 2 := by rw [mul_pow, pow_right_comm ‖T‖ j 2]
    _ ≤ _ := by gcongr

end

private theorem kernel_gram_root {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) {A : OperatorL2 ν →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ ν k A) (e : HilbertBasis ι ℂ (OperatorL2 μ)) :
    ∃ D : OperatorL2 μ →L[ℂ] OperatorL2 μ, IsSelfAdjoint D ∧ D ^ 2 = A ∘L A.adjoint ∧
      Summable (fun i => ‖D (e i)‖ ^ 2) := by
  obtain ⟨D, hD, hK, hnorm⟩ := gram_root A
  refine ⟨D, hD, hK, ?_⟩
  simpa only [hnorm] using (HSKernelNorm.proof Y X ν μ (kernelAdjoint k)
    (KernelProof.memLp_kernelAdjoint hk) A.adjoint
    (HSKernelAdjoint.proof X Y μ ν k hk A hA) ι e).1

theorem HSGramTrace.proof : HSGramTrace.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA
  dsimp only
  intro ι e m hm
  obtain ⟨D, hD, hK, hs⟩ := kernel_gram_root hk hA e
  have h := Complex.hasSum_ofReal.mpr (summable_sq_power e hs m hm).hasSum
  simp only [gram_power_diagonal hD hK]
  refine ⟨h.summable, ?_⟩
  rw [traceInBasis]
  simp only [gram_power_diagonal hD hK, h.tsum_eq, Complex.ofReal_re]
  exact tsum_nonneg fun _ => sq_nonneg _

theorem HSGramPowerBounds.proof : HSGramPowerBounds.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA
  dsimp only
  intro ι e
  obtain ⟨D, hD, hK, hs⟩ := kernel_gram_root hk hA e
  have ht (m : ℕ) : (traceInBasis e ((A ∘L A.adjoint) ^ m)).re =
      ∑' i, ‖(D ^ m) (e i)‖ ^ 2 := by
    rw [traceInBasis]
    simp only [gram_power_diagonal hD hK, ← Complex.ofReal_tsum, Complex.ofReal_re]
  simp only [ht]
  refine ⟨power_log_convex e hD hs, ?_⟩
  intro m j hm hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 j, pow_mul]
  exact power_sum_bound e (hD.pow m) (summable_sq_power e hs m hm) j

end SigmaModel.Bg
