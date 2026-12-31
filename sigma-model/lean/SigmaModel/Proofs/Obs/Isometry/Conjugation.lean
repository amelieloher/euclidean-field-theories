module

public import SigmaModel.Proofs.Obs.Isometry.EdgeInverse
public import SigmaModel.Proofs.Step.Symmetry.Square
import Mathlib.Tactic.Ring

/-!
# Signed permutation covariance of products and inverses (L946, L984, L1006,
L6699–L6704).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

local infixr:75 " ⬝ " => kerMul

@[expose] def conjKernel {X Y : Type} (e : X ≃ X) (f : Y ≃ Y)
    (s : X → ℝ) (t : Y → ℝ) (K : X → Y → ℝ) : X → Y → ℝ :=
  fun x y => s x * t y * K (e x) (f y)

theorem conj_product {X Y Z : Type} (e : X ≃ X) (f : Y ≃ Y) (g : Z ≃ Z)
    (s : X → ℝ) (t : Y → ℝ) (u : Z → ℝ) (ht : ∀ y, t y * t y = 1)
    (K : X → Y → ℝ) (J : Y → Z → ℝ) :
    conjKernel e f s t K ⬝ conjKernel f g t u J = conjKernel e g s u (K ⬝ J) := by
  funext x z
  simp only [conjKernel, kerMul]
  rw [← f.tsum_eq (fun y => K (e x) y * J y (g z)), ← tsum_mul_left]
  apply tsum_congr
  intro y
  calc
    _ = (t y * t y) * (s x * u z * (K (e x) (f y) * J (f y) (g z))) := by ring
    _ = _ := by rw [ht, one_mul]

theorem conj_identity {X : Type} (e : X ≃ X) (s : X → ℝ)
    (h : ∀ x, s x * s x = 1) :
    conjKernel e e s s kerOne = kerOne := by
  classical
  funext x y
  by_cases he : x = y
  · subst y; simp [conjKernel, kerOne, h]
  · simp [conjKernel, kerOne, he, e.injective.ne he]

theorem conj_abs {X Y : Type} (e : X ≃ X) (f : Y ≃ Y) (s : X → ℝ) (t : Y → ℝ)
    (hs : ∀ x, ‖s x‖ = 1) (ht : ∀ y, ‖t y‖ = 1) {K : X → Y → ℝ}
    (h : AbsBound K) : AbsBound (conjKernel e f s t K) := by
  obtain ⟨r, c, hr, hc, hk⟩ := h
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hk
  refine ⟨r, c, hr, hc, ?_, ?_⟩
  · intro x
    simp only [zero_mul, Real.exp_zero, one_mul, conjKernel, norm_mul, hs, ht]
    exact ⟨f.summable_iff.mpr (hk.1 (e x)).1,
      (f.tsum_eq (fun y => ‖K (e x) y‖)).trans_le (hk.1 (e x)).2⟩
  · intro y
    simp only [zero_mul, Real.exp_zero, one_mul, conjKernel, norm_mul, hs, ht]
    exact ⟨e.summable_iff.mpr (hk.2 (f y)).1,
      (e.tsum_eq (fun x => ‖K x (f y)‖)).trans_le (hk.2 (f y)).2⟩

theorem conj_inverse {X : Type} (e : X ≃ X) (s : X → ℝ)
    (hs : ∀ x, s x * s x = 1) (habs : ∀ x, ‖s x‖ = 1)
    {K J : X → X → ℝ} (hK : AbsBound K) (hJ : AbsBound J)
    (h₀ : J ⬝ K = kerOne) (h₁ : K ⬝ J = kerOne)
    (h : conjKernel e e s s K = K) :
    conjKernel e e s s J = J := by
  apply inverse_unique hK (conj_abs e e s s habs habs hJ) hJ _ h₁
  rw [← h, conj_product e e e s s s hs, h₀, conj_identity e s hs]

private theorem turn_sign_sq (e : EdgeOf Lattice) : turnSign e.2 * turnSign e.2 = 1 := by
  rcases e with ⟨x,i⟩
  fin_cases i <;> norm_num [turnSign]

private theorem turn_sign_norm (e : EdgeOf Lattice) : ‖turnSign e.2‖ = 1 := by
  rcases e with ⟨x,i⟩
  fin_cases i <;> norm_num [turnSign]

private theorem edgeKer_rotate' (β : EdgeCoef) :
    edgeKer (rotate β) =
      conjKernel (StepSymmetry.turnEdgeEquiv 0) (StepSymmetry.turnEdgeEquiv 0)
        (fun e => turnSign e.2) (fun e => turnSign e.2) (edgeKer β) := by
  funext e f
  rw [edgeKer_rotate]
  have he (e : EdgeOf Lattice) : StepSymmetry.turnEdgeEquiv 0 e = turnEdge e := by
    change ((turnEdge e).1 + 0, (turnEdge e).2) = turnEdge e
    simp
  simp only [conjKernel, he]

private theorem edgeKer_swap' (β : EdgeCoef) :
    edgeKer β.swap = conjKernel StepSymmetry.swapEdgeEquiv StepSymmetry.swapEdgeEquiv
      (fun _ => 1) (fun _ => 1) (edgeKer β) := by
  funext e f
  simp only [edgeKer, EdgeCoef.swap, conjKernel, one_mul]
  change β (swapAxes (f.1 - e.1)) (1 - e.2) (1 - f.2) =
    β (swapAxes f.1 - swapAxes e.1) (1 - e.2) (1 - f.2)
  rw [swapAxes_sub]

theorem rotate_product (A B : EdgeCoef) :
    rotate (coefMul A B) = coefMul (rotate A) (rotate B) := by
  apply edgeKer_injective
  rw [edgeKer_rotate', edgeKer_mul, edgeKer_mul, edgeKer_rotate', edgeKer_rotate']
  exact (conj_product _ _ _ _ _ _ turn_sign_sq _ _).symm

theorem swap_product (A B : EdgeCoef) :
    (coefMul A B).swap = coefMul A.swap B.swap := by
  apply edgeKer_injective
  rw [edgeKer_swap', edgeKer_mul, edgeKer_mul, edgeKer_swap', edgeKer_swap']
  exact (conj_product _ _ _ _ _ _ (fun _ => one_mul _) _ _).symm

theorem inverse_rotate {A J : EdgeCoef} {a M N : ℝ}
    (ha : 0 ≤ a) (hA : A.DistLe 0 a M) (hJ : J.DistLe 0 a N)
    (hi : edgeKer J ⬝ edgeKer A = kerOne) (hi' : edgeKer A ⬝ edgeKer J = kerOne)
    (h : A.IsTurnInvariant) : J.IsTurnInvariant := by
  rw [← fixed_iff_turn] at h ⊢
  apply edgeKer_injective
  rw [edgeKer_rotate']
  apply conj_inverse _ _ turn_sign_sq turn_sign_norm (kernel_abs ha hA)
    (kernel_abs ha hJ) hi hi'
  rw [← edgeKer_rotate', h]

theorem inverse_swap {A A' J J' : EdgeCoef} {a M N : ℝ}
    (ha : 0 ≤ a) (hA : A.DistLe 0 a M) (hJ : J.DistLe 0 a N)
    (hJ' : J'.DistLe 0 a N) (hh : A' = A.swap)
    (hi : edgeKer J ⬝ edgeKer A = kerOne) (hi' : edgeKer A' ⬝ edgeKer J' = kerOne) :
    J' = J.swap := by
  apply edgeKer_injective
  symm
  rw [edgeKer_swap']
  have hones : ∀ e : EdgeOf Lattice, ‖(1 : ℝ)‖ = 1 := fun _ => norm_one
  have hA' : AbsBound (edgeKer A') := by
    rw [hh, edgeKer_swap']
    exact conj_abs _ _ _ _ hones hones (kernel_abs ha hA)
  apply inverse_unique hA' (conj_abs _ _ _ _ hones hones (kernel_abs ha hJ))
    (kernel_abs ha hJ') _ hi'
  rw [hh, edgeKer_swap', conj_product _ _ _ _ _ _ (fun _ => one_mul _) _ _, hi,
    conj_identity _ _ (fun _ => one_mul _)]

end SigmaModel.ObsIsometry
