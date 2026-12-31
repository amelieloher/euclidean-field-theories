module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import SigmaModel.Defs.Obs.Edges
import Mathlib.Tactic.Ring

/-!
# Absolute kernel algebra for positive completion (L986–L1011)

Products, adjoints and direct sums of kernels in the proof of Isometry.
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

theorem transpose_mul {X Y Z : Type} (K : X → Y → ℝ) (J : Y → Z → ℝ) :
    (K ⬝ J)ᵀ = Jᵀ ⬝ Kᵀ := by
  funext z x
  exact tsum_congr fun y => mul_comm _ _

@[simp] theorem transpose_transpose {X Y : Type} (K : X → Y → ℝ) : (Kᵀ)ᵀ = K := rfl

@[simp] theorem transpose_one {X : Type} : (kerOne : X → X → ℝ)ᵀ = kerOne := by
  funext x y
  by_cases h : x = y
  · simp [kerT, kerOne, h]
  · simp [kerT, kerOne, h, Ne.symm h]

theorem kernel_mul_zero {X Y Z : Type} (K : X → Y → ℝ) :
    K ⬝ (0 : Y → Z → ℝ) = 0 := by
  funext x z
  simp [kerMul]

theorem kernel_zero_mul {X Y Z : Type} (J : Y → Z → ℝ) :
    (0 : X → Y → ℝ) ⬝ J = 0 := by
  funext x z
  simp [kerMul]

theorem kernel_mul_smul {X Y Z : Type} (K : X → Y → ℝ) (J : Y → Z → ℝ) (t : ℝ) :
    K ⬝ (t • J) = t • (K ⬝ J) := by
  funext x z
  simp only [kerMul, Pi.smul_apply, smul_eq_mul, mul_left_comm, tsum_mul_left]

theorem kernel_smul_mul {X Y Z : Type} (K : X → Y → ℝ) (J : Y → Z → ℝ) (t : ℝ) :
    (t • K) ⬝ J = t • (K ⬝ J) := by
  funext x z
  simp only [kerMul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem abs_smul {X Y : Type} {K : X → Y → ℝ} (h : AbsBound K) (t : ℝ) :
    AbsBound (t • K) := by
  obtain ⟨r, c, hr, hc, hb⟩ := h
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb
  refine ⟨‖t‖ * r, ‖t‖ * c, by positivity, by positivity, ?_, ?_⟩
  · intro x
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.smul_apply,
      smul_eq_mul, norm_mul]
    exact ⟨(hb.1 x).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hb.1 x).2 (norm_nonneg _)⟩
  · intro y
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.smul_apply,
      smul_eq_mul, norm_mul]
    exact ⟨(hb.2 y).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hb.2 y).2 (norm_nonneg _)⟩

theorem abs_sub {X Y : Type} {K J : X → Y → ℝ} (hK : AbsBound K)
    (hJ : AbsBound J) : AbsBound (K - J) := by
  convert hK.add (abs_smul hJ (-1)) using 1
  funext x y
  simp [sub_eq_add_neg]

theorem kernel_sub_mul {X Y Z : Type} {K J : X → Y → ℝ} {H : Y → Z → ℝ}
    (hK : AbsBound K) (hJ : AbsBound J) (hH : AbsBound H) :
    (K - J) ⬝ H = K ⬝ H - J ⬝ H := by
  funext x z
  simp only [kerMul, Pi.sub_apply, sub_mul]
  exact ((hK.mul hH).1 x z).of_norm.tsum_sub ((hJ.mul hH).1 x z).of_norm

theorem kernel_mul_sub {X Y Z : Type} {K : X → Y → ℝ} {J H : Y → Z → ℝ}
    (hK : AbsBound K) (hJ : AbsBound J) (hH : AbsBound H) :
    K ⬝ (J - H) = K ⬝ J - K ⬝ H := by
  funext x z
  simp only [kerMul, Pi.sub_apply, mul_sub]
  exact ((hK.mul hJ).1 x z).of_norm.tsum_sub ((hK.mul hH).1 x z).of_norm

theorem inverse_unique {X : Type} {K I J : X → X → ℝ} (hK : AbsBound K)
    (hI : AbsBound I) (hJ : AbsBound J) (hIJ : I ⬝ K = kerOne)
    (hKJ : K ⬝ J = kerOne) : I = J := by
  calc
    I = I ⬝ kerOne := (kerMul_one_right _).symm
    _ = I ⬝ (K ⬝ J) := by rw [hKJ]
    _ = (I ⬝ K) ⬝ J := (kerMul_assoc hI hK hJ).symm
    _ = J := by rw [hIJ, kerMul_one_left]

theorem inverse_selfAdjoint {X : Type} {K J : X → X → ℝ} (hK : AbsBound K)
    (hJ : AbsBound J) (hs : Kᵀ = K) (h : K ⬝ J = kerOne) :
    Jᵀ = J := by
  apply inverse_unique hK hJ.transpose hJ _ h
  have he := congrArg kerT h
  rwa [transpose_mul, hs, transpose_one] at he

theorem inverse_other_side {X : Type} {K J : X → X → ℝ} (hK : AbsBound K)
    (hJ : AbsBound J) (hs : Kᵀ = K) (h : K ⬝ J = kerOne) :
    J ⬝ K = kerOne := by
  have he := congrArg kerT h
  rwa [transpose_mul, hs, inverse_selfAdjoint hK hJ hs h, transpose_one] at he

/-- The Gram kernel of two stacked blocks is the sum of their Gram kernels. -/
theorem gram_sum {X Y Z : Type} {K : X → Z → ℝ} {J : Y → Z → ℝ}
    (hK : AbsBound K) (hJ : AbsBound J) :
    kerMul (kerT (Sum.elim K J)) (Sum.elim K J) =
      kerMul (kerT K) K + kerMul (kerT J) J := by
  funext x y
  let f (p : X ⊕ Y) := Sum.elim K J p x * Sum.elim K J p y
  have h₁ : Summable (f ∘ Sum.inl) := ((hK.transpose.mul hK).1 x y).of_norm
  have h₂ : Summable (f ∘ Sum.inr) := ((hJ.transpose.mul hJ).1 x y).of_norm
  exact h₁.tsum_sum h₂

end SigmaModel.ObsIsometry
