module

public import SigmaModel.Proofs.Obs.Isometry.MixedBounds
public import SigmaModel.Proofs.Obs.Isometry.Convolution
import Mathlib.Tactic.Ring

/-!
# Fixed-side weighted kernel comparisons (Isometry, L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

/-- Common row and column budgets and their Lipschitz constants, for two
kernels on the same positions. -/
structure KernelPair {X Y : Type} (x : X → ℂ) (y : Y → ℂ)
    (a δ : ℝ) (K K' : X → Y → ℝ) (r c R C : ℝ) : Prop where
  rate : 0 ≤ a
  diff_nonneg : 0 ≤ δ
  row_nonneg : 0 ≤ r
  col_nonneg : 0 ≤ c
  row_diff_nonneg : 0 ≤ R
  col_diff_nonneg : 0 ≤ C
  left : KernelLe (fun i j => ‖x i - y j‖) a K r c
  right : KernelLe (fun i j => ‖x i - y j‖) a K' r c
  difference : KernelLe (fun i j => ‖x i - y j‖) a (K - K') (R * δ) (C * δ)

namespace KernelPair

variable {X Y Z : Type} {x : X → ℂ} {y : Y → ℂ} {z : Z → ℂ}
    {a δ r c R C s t S T : ℝ} {K K' : X → Y → ℝ} {J J' : Y → Z → ℝ}

theorem transpose (h : KernelPair x y a δ K K' r c R C) :
    KernelPair y x a δ Kᵀ K'ᵀ c r C R := by
  have hrev (i : X) (j : Y) : ‖y j - x i‖ = ‖x i - y j‖ := norm_sub_rev _ _
  refine ⟨h.rate, h.diff_nonneg, h.col_nonneg, h.row_nonneg, h.col_diff_nonneg,
    h.row_diff_nonneg, ?_, ?_, ?_⟩
  · exact ⟨fun j => by simpa only [kerT, hrev] using h.left.2 j,
      fun i => by simpa only [kerT, hrev] using h.left.1 i⟩
  · exact ⟨fun j => by simpa only [kerT, hrev] using h.right.2 j,
      fun i => by simpa only [kerT, hrev] using h.right.1 i⟩
  · constructor
    · intro j
      simpa only [kerT, Pi.sub_apply, hrev] using h.difference.2 j
    · intro i
      simpa only [kerT, Pi.sub_apply, hrev] using h.difference.1 i

theorem mul (h : KernelPair x y a δ K K' r c R C)
    (k : KernelPair y z a δ J J' s t S T) :
    KernelPair x z a δ (K ⬝ J) (K' ⬝ J') (r*s) (c*t) (R*s+r*S) (C*t+c*T) := by
  have hK := AbsBound.of_weighted h.rate (fun _ _ => norm_nonneg _) h.left
  have hK' := AbsBound.of_weighted h.rate (fun _ _ => norm_nonneg _) h.right
  have hJ := AbsBound.of_weighted k.rate (fun _ _ => norm_nonneg _) k.left
  have hJ' := AbsBound.of_weighted k.rate (fun _ _ => norm_nonneg _) k.right
  refine ⟨h.rate, h.diff_nonneg, mul_nonneg h.row_nonneg k.row_nonneg,
    mul_nonneg h.col_nonneg k.col_nonneg,
    add_nonneg (mul_nonneg h.row_diff_nonneg k.row_nonneg)
      (mul_nonneg h.row_nonneg k.row_diff_nonneg),
    add_nonneg (mul_nonneg h.col_diff_nonneg k.col_nonneg)
      (mul_nonneg h.col_nonneg k.col_diff_nonneg),
    position_mul x y z h.rate h.row_nonneg h.col_nonneg k.row_nonneg k.col_nonneg h.left k.left,
    position_mul x y z h.rate h.row_nonneg h.col_nonneg k.row_nonneg k.col_nonneg h.right k.right,
    ?_⟩
  have h₁ := position_mul x y z h.rate (mul_nonneg h.row_diff_nonneg h.diff_nonneg)
    (mul_nonneg h.col_diff_nonneg h.diff_nonneg) k.row_nonneg k.col_nonneg h.difference k.left
  have h₂ := position_mul x y z h.rate h.row_nonneg h.col_nonneg
    (mul_nonneg k.row_diff_nonneg k.diff_nonneg) (mul_nonneg k.col_diff_nonneg k.diff_nonneg)
    h.right k.difference
  have hh := ObsEnergy.kernel_add h₁ h₂
  have he : (K - K') ⬝ J + K' ⬝ (J - J') = K ⬝ J - K' ⬝ J' := by
    rw [kernel_sub_mul hK hK' hJ, kernel_mul_sub hK' hJ hJ']
    abel
  change KernelLe _ a ((K - K') ⬝ J + K' ⬝ (J - J')) _ _ at hh
  rw [he] at hh
  convert hh using 1 <;> ring

theorem const {K : X → Y → ℝ} (ha : 0 ≤ a) (hd : 0 ≤ δ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : KernelLe (fun i j => ‖x i - y j‖) a K r c) :
    KernelPair x y a δ K K r c 0 0 := by
  refine ⟨ha, hd, hr, hc, le_rfl, le_rfl, h, h, ?_⟩
  rw [sub_self]
  constructor <;> intro i <;> simp

theorem weaken (h : KernelPair x y a δ K K' r c R C) {b r' c' R' C' : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (hr : r ≤ r') (hc : c ≤ c') (hR : R ≤ R') (hC : C ≤ C') :
    KernelPair x y b δ K K' r' c' R' C' := by
  have hh (i : X) (j : Y) : b * ‖x i - y j‖ ≤ a * ‖x i - y j‖ :=
    mul_le_mul_of_nonneg_right hba (norm_nonneg _)
  exact ⟨hb, h.diff_nonneg, h.row_nonneg.trans hr, h.col_nonneg.trans hc,
    h.row_diff_nonneg.trans hR, h.col_diff_nonneg.trans hC,
    ObsEnergy.kernel_mono (cost_weaken h.left hh) hr hc,
    ObsEnergy.kernel_mono (cost_weaken h.right hh) hr hc,
    ObsEnergy.kernel_mono (cost_weaken h.difference hh)
      (mul_le_mul_of_nonneg_right hR h.diff_nonneg)
      (mul_le_mul_of_nonneg_right hC h.diff_nonneg)⟩

theorem add {J J' : X → Y → ℝ} (h : KernelPair x y a δ K K' r c R C)
    (k : KernelPair x y a δ J J' s t S T) :
    KernelPair x y a δ (K + J) (K' + J') (r+s) (c+t) (R+S) (C+T) := by
  refine ⟨h.rate, h.diff_nonneg, add_nonneg h.row_nonneg k.row_nonneg,
    add_nonneg h.col_nonneg k.col_nonneg, add_nonneg h.row_diff_nonneg k.row_diff_nonneg,
    add_nonneg h.col_diff_nonneg k.col_diff_nonneg, ObsEnergy.kernel_add h.left k.left,
    ObsEnergy.kernel_add h.right k.right, ?_⟩
  have hh := ObsEnergy.kernel_add h.difference k.difference
  change KernelLe _ a ((K - K') + (J - J')) _ _ at hh
  rw [show (K - K') + (J - J') = (K + J) - (K' + J') by abel] at hh
  simpa only [add_mul] using hh

theorem neg (h : KernelPair x y a δ K K' r c R C) :
    KernelPair x y a δ (-K) (-K') r c R C := by
  refine ⟨h.rate, h.diff_nonneg, h.row_nonneg, h.col_nonneg, h.row_diff_nonneg,
    h.col_diff_nonneg, ?_, ?_, ?_⟩
  · simpa only [Bg.KernelBound, Pi.neg_apply, norm_neg] using h.left
  · simpa only [Bg.KernelBound, Pi.neg_apply, norm_neg] using h.right
  · rw [show -K - -K' = -(K - K') by abel]
    simpa only [Bg.KernelBound, Pi.neg_apply, norm_neg] using h.difference

end KernelPair

end SigmaModel.ObsIsometry
