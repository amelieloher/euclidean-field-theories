module

public import SigmaModel.Proofs.Obs.Isometry.Convolution
public import SigmaModel.Proofs.Obs.Isometry.PositiveTwo
public import SigmaModel.Proofs.Obs.EdgeLift.Inverse

/-!
# Bounded inverses, positivity and inverse comparison for edge symbols
(Isometry, L988–L1000, L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift ObsFold
open scoped Matrix

theorem edgeKer_transpose (β : EdgeCoef) :
    kerT (edgeKer β) = edgeKer (adjoint β) := by
  funext e f
  simp only [kerT, edgeKer, adjoint, neg_sub]

theorem coef_symm_iff (β : EdgeCoef) :
    (∀ z i j, β (-z) j i = β z i j) ↔ kerT (edgeKer β) = edgeKer β := by
  rw [edgeKer_transpose]
  constructor
  · intro h
    exact congrArg edgeKer (funext fun z => funext fun i => funext fun j => h z i j)
  · intro h
    exact fun z i j => congrFun (congrFun (congrFun (edgeKer_injective h) z) i) j

theorem symbol_inverse {β J : EdgeCoef} {a B C : ℝ} (ha : 0 < a)
    (hβ : β.DistLe 0 a B) (hJ : J.DistLe 0 a C)
    (hi : kerMul (edgeKer β) (edgeKer J) = kerOne) (p : Fin 2 → ℝ) :
    edgeSymbol β (realMomentum p) * edgeSymbol J (realMomentum p) = 1 := by
  have he : coefMul β J = edgeScalar 1 := by
    apply edgeKer_injective
    rw [edgeKer_mul, hi, edgeKer_scalar]
    norm_num
  rw [← edgeSymbol_mul ha hβ hJ _ (real_mem_strip (half_pos ha) p),
    he, edgeSymbol_scalar]
  norm_num

theorem symbol_continuous {β : EdgeCoef} {a B : ℝ} (ha : 0 < a)
    (hβ : β.DistLe 0 a B) : Continuous (fun p : Fin 2 → ℝ => edgeSymbol β (realMomentum p)) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_on_real (half_pos ha) (edgeSymbol_strip ha hβ i j)

theorem symbol_at_zero {β : EdgeCoef}
    (hm : ∀ i j, HasSum (fun z => β z i j) (if i = j then 1 else 0)) :
    edgeSymbol β (realMomentum 0) = 1 := by
  classical
  ext i j
  change (∑' z, (β z i j : ℂ) * latticeWave (realMomentum 0) z) = _
  rw [show realMomentum 0 = 0 by funext k; simp [realMomentum]]
  simp only [wave_zero_momentum, mul_one, ← Complex.ofReal_tsum, (hm i j).tsum_eq,
    Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

theorem inverse_coef_symm {β J : EdgeCoef} {a B C : ℝ} (ha : 0 ≤ a)
    (hβ : β.DistLe 0 a B) (hJ : J.DistLe 0 a C)
    (hs : ∀ z i j, β (-z) j i = β z i j)
    (hi : kerMul (edgeKer β) (edgeKer J) = kerOne) :
    ∀ z i j, J (-z) j i = J z i j :=
  (coef_symm_iff J).mpr
    (inverse_selfAdjoint (kernel_abs ha hβ) (kernel_abs ha hJ) ((coef_symm_iff β).mp hs) hi)

theorem inverse_coef_right {β J : EdgeCoef} {a B C : ℝ} (ha : 0 ≤ a)
    (hβ : β.DistLe 0 a B) (hJ : J.DistLe 0 a C)
    (hs : ∀ z i j, β (-z) j i = β z i j)
    (hi : kerMul (edgeKer β) (edgeKer J) = kerOne) :
    kerMul (edgeKer J) (edgeKer β) = kerOne :=
  inverse_other_side (kernel_abs ha hβ) (kernel_abs ha hJ) ((coef_symm_iff β).mp hs) hi

/-- Real-frequency coercivity from a common bound for the two inverse kernels. -/
theorem inverse_pair_coercive {β J : EdgeCoef} {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hβ : β.DistLe 0 a B) (hJ : J.DistLe 0 a B)
    (hs : ∀ z i j, β (-z) j i = β z i j)
    (hz : edgeSymbol β (realMomentum 0) = 1)
    (hi : kerMul (edgeKer β) (edgeKer J) = kerOne) :
    let γ := (2 * B ^ 2)⁻¹ / (4 * B)
    (∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β (realMomentum p)) γ) ∧
      ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol J (realMomentum p)) γ := by
  have hi' := inverse_coef_right ha.le hβ hJ hs hi
  have hs' := inverse_coef_symm ha.le hβ hJ hs hi
  have hz' : edgeSymbol J (realMomentum 0) = 1 := by
    have h := symbol_inverse ha hβ hJ hi 0
    rwa [hz, Matrix.one_mul] at h
  have hb (p : Fin 2 → ℝ) (i j : Fin 2) :=
    (edgeSymbol_strip ha hβ i j).2.2 _ (real_mem_strip (half_pos ha) p)
  have hj (p : Fin 2 → ℝ) (i j : Fin 2) :=
    (edgeSymbol_strip ha hJ i j).2.2 _ (real_mem_strip (half_pos ha) p)
  exact ⟨coercive_of_bounded_inverse _ _ 0 (symbol_continuous ha hβ) hz
      (edgeSymbol_hermitian hs) (symbol_inverse ha hβ hJ hi) hB hb hj,
    coercive_of_bounded_inverse _ _ 0 (symbol_continuous ha hJ) hz'
      (edgeSymbol_hermitian hs') (symbol_inverse ha hJ hβ hi') hB hj hb⟩

theorem edge_inverse_difference {β₁ β₂ J₁ J₂ : EdgeCoef} {a B C t : ℝ}
    (ha : 0 ≤ a) (hβ₁ : β₁.DistLe 0 a B) (hβ₂ : β₂.DistLe 0 a B)
    (hJ₁ : J₁.DistLe 0 a C) (hJ₂ : J₂.DistLe 0 a C)
    (hi₁ : kerMul (edgeKer J₁) (edgeKer β₁) = kerOne)
    (hi₂ : kerMul (edgeKer β₂) (edgeKer J₂) = kerOne)
    (hd : β₁.DistLe β₂ a t) :
    J₁.DistLe J₂ a (2 * (C * t * C)) := by
  let A₁ := edgeKer β₁
  let A₂ := edgeKer β₂
  let I₁ := edgeKer J₁
  let I₂ := edgeKer J₂
  have ha₁ := kernel_abs ha hβ₁
  have ha₂ := kernel_abs ha hβ₂
  have hj₁ := kernel_abs ha hJ₁
  have hj₂ := kernel_abs ha hJ₂
  have hD := abs_sub ha₁ ha₂
  have hi : kerMul (kerMul I₁ (A₁ - A₂)) I₂ = I₂ - I₁ := by
    rw [kernel_mul_sub hj₁ ha₁ ha₂,
      kernel_sub_mul (hj₁.mul ha₁).2 (hj₁.mul ha₂).2 hj₂, hi₁,
      kerMul_one_left, kerMul_assoc hj₁ ha₂ hj₂, hi₂, kerMul_one_right]
  have htri (e f k : EdgeOf Lattice) :
      euclNorm (e.1 - k.1) ≤ euclNorm (e.1 - f.1) + euclNorm (f.1 - k.1) := by
    rw [show e.1 - k.1 = (e.1 - f.1) + (f.1 - k.1) by abel]
    exact euclNorm_triangle _ _
  have ht : 0 ≤ t := by simpa using hd ∅
  have hC : 0 ≤ C := by simpa using hJ₁ ∅
  have hprod₁ := (KernelProduct.proof (EdgeOf Lattice) (EdgeOf Lattice)
    (EdgeOf Lattice) ℝ _ _ _ a I₁ (A₁ - A₂) C C t t ha hC hC ht ht
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) htri
    (kernel_bound hJ₁) (edgeKer_kernelLe hd)).2
  have hprod₂ := (KernelProduct.proof (EdgeOf Lattice) (EdgeOf Lattice)
    (EdgeOf Lattice) ℝ _ _ _ a (kerMul I₁ (A₁ - A₂)) I₂ (C * t) (C * t) C C ha
    (mul_nonneg hC ht) (mul_nonneg hC ht) hC hC
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) htri hprod₁
    (kernel_bound hJ₂)).2
  change KernelLe _ _ (kerMul (kerMul I₁ (A₁ - A₂)) I₂) _ _ at hprod₂
  rw [hi] at hprod₂
  have he := coef_bound_of_kernel (β := J₂) (γ := J₁) hprod₂
  simpa only [EdgeCoef.DistLe, abs_sub_comm] using he

end SigmaModel.ObsIsometry
