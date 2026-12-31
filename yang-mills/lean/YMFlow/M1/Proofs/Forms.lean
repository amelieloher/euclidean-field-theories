module

public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Proofs.Forms.Third
public import YMFlow.M1.Proofs.Forms.Decay
public import YMFlow.M1.Proofs.Forms.Maxwell
public import YMFlow.M1.Proofs.Forms.Flow
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart03

/-!
# Statement 7.1 (Forms), M1.7.1: the quadratic forms `K_m` and `K̃_m`

(i) For `K̃_m` this is Statement 6.1, for `K_m` Statements 4.10 and 4.12 (the cubic bound off the origin
is turned into the bound for all real `k` by the periodic reduction); the constants are the smallest.
(ii) is Statement 6.16. (iii) is Statement 4.13 applied to `K̃_0, …, K̃_m`, with Statement 4.9, 4.6 and
6.16 for its third clause (`Forms/Prime`, `Forms/Third`). (iv) follows from (iii) and
`min {a, e^{-c d}} ≤ a^{1-θ} e^{-θ c d}` with `θ = 2 ε₁` (`Forms/Decay`); `β_m ≥ 3` at every defined level.
-/

public section

namespace YMFlow.M1.Forms

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Weak.Stmt N ε K) → (_root_.YMFlow.Quadratic.Stmt) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Km.Stmt N ε K) →
    (_root_.YMFlow.KmStrip.Stmt N ε K) → (_root_.YMFlow.Stability.Stmt N ε K) →
    (_root_.YMFlow.KForm.Stmt N ε K) → (_root_.YMFlow.Kcompare.Stmt N ε K) →
    _root_.YMFlow.Forms.Stmt N ε K := by
  intro N ε K hW hQ hFl hKm hKs hSt hKF hKc
  obtain ⟨η₀, ν₀, hη₀, hη₀1, hν₀, hKF'⟩ := hKF
  obtain ⟨c_s, ν_s, C_s, hcs, hcs1, hνs, hKs'⟩ := hKs
  obtain ⟨-, c, Ckm, hc, hCkm, hKm'⟩ := hKm
  have hpi := Real.pi_pos
  have hκ : 0 < (2 * Real.pi * Ckm)⁻¹ := by positivity
  set η₁ := min η₀ (min c_s (2 * Real.pi * Ckm)⁻¹) with hη₁def
  set ν₁ := min ν₀ ν_s with hν₁def
  have hη₁ : 0 < η₁ := lt_min hη₀ (lt_min hcs hκ)
  have hη₁1 : η₁ ≤ 1 := (min_le_left _ _).trans hη₀1
  have hν₁ : 0 < ν₁ := lt_min hν₀ hνs
  have hη₁a : η₁ ≤ η₀ := min_le_left _ _
  have hη₁b : η₁ ≤ c_s := (min_le_right _ _).trans (min_le_left _ _)
  have hη₁c : η₁ ≤ (2 * Real.pi * Ckm)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hKt : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      _root_.YMFlow.Forms.ClassI η₁ ν₁ (F.Kt m hm) := by
    intro F m hm
    obtain ⟨hcl, hsy, hmx, hcub, -, -⟩ := hKF' F m hm
    refine ⟨Lib.Misc.cls_mono hcl hη₁ hη₁a (min_le_left _ _), fun k => (hcub k).trans ?_, hsy, hmx⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hη₁ hη₁a) (by have := Lib.Misc.kEuc_nonneg k; positivity)
  have hKseq : ∀ m : ℕ, _root_.YMFlow.Forms.ClassI η₁ ν₁ (Kseq K.params m) := by
    intro m
    obtain ⟨hcl, -⟩ := hKs' m
    obtain ⟨hsy, hmx, hq4, -⟩ := hKm' m
    refine ⟨Lib.Misc.cls_mono hcl hη₁ hη₁b (min_le_right _ _), fun k => ?_, hsy, hmx⟩
    refine (cubic_of_quartic hmx hCkm.le (fun k hk => (hq4 k hk).2.2) k).trans ?_
    have : 2 * Real.pi * Ckm ≤ η₁⁻¹ := by
      have := inv_anti₀ hη₁ hη₁c
      rwa [inv_inv] at this
    exact mul_le_mul_of_nonneg_right this (by have := Lib.Misc.kEuc_nonneg k; positivity)
  obtain ⟨c₀, hc₀, h3⟩ := part_iii hW hQ hFl hSt hKc hη₁ hη₁1 hν₁ hKt
  refine ⟨η₁, ν₁, c₀, hη₁, hη₁1, hν₁, hc₀, hKseq, hKt, fun ε₁ hε₁ hε₁4 => ?_⟩
  obtain ⟨C3, hC3, h3'⟩ := h3 ε₁ hε₁ hε₁4
  obtain ⟨C2, hKc2⟩ := hKc ε₁ hε₁
  have hδ : 0 < c₀ * ε₁ := mul_pos hc₀ hε₁
  set C4 := C3 * (4 * Lib.SUChart.expSum (c₀ * ε₁)) with hC4
  have hC40 : 0 ≤ C4 := mul_nonneg hC3 (by have := Lib.SUChart.expSum_nonneg (c₀ * ε₁); positivity)
  refine ⟨max C2 (max C3 C4), ?_, ?_, ?_⟩
  · intro F m hm1
    refine (hKc2 F m hm1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
      (by linarith [(@Lib.Misc.three_le_beta _ _ _ F (m + 1) hm1), (βs_le hW F hm1 (Nat.le_succ m))]) _)
  · intro F m hm e e'
    refine (h3' F m hm e e').trans ?_
    have hβ : 0 < F.βs m := by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]
    have h0 : 0 ≤ min (F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) (Real.exp (-(c₀ * ldist e e'))) :=
      le_min (Real.rpow_nonneg hβ.le _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h0
  · intro F m hm
    have hβ3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
    have hβ : 0 < F.βs m := by linarith
    have hβ1 : (1 : ℝ) ≤ F.βs m := by linarith
    set X := F.βs m ^ (-(1 / 2 : ℝ) + ε₁) with hX
    have hXpos : 0 < X := Real.rpow_pos_of_pos hβ _
    have hd := wnorm_decay (F.Kt m hm - Kseq K.params m) (A := C3) (a := X) (θ := 2 * ε₁)
      (ν := min ν₁ (c₀ * ε₁)) (c₀ := c₀) (δ := c₀ * ε₁) hC3 hXpos (by linarith) (by linarith) hδ
      (by nlinarith [min_le_right ν₁ (c₀ * ε₁)]) (h3' F m hm)
    refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : X ^ (1 - 2 * ε₁) ≤ F.βs m ^ (-(1 / 2 : ℝ) + 2 * ε₁) := by
      rw [hX, ← Real.rpow_mul hβ.le]
      refine Real.rpow_le_rpow_of_exponent_le hβ1 ?_
      nlinarith [sq_nonneg ε₁]
    have h2 : 0 ≤ F.βs m ^ (-(1 / 2 : ℝ) + 2 * ε₁) := Real.rpow_nonneg hβ.le _
    calc C3 * X ^ (1 - 2 * ε₁) * (4 * Lib.SUChart.expSum (c₀ * ε₁))
        = C4 * X ^ (1 - 2 * ε₁) := by rw [hC4]; ring
      _ ≤ C4 * F.βs m ^ (-(1 / 2 : ℝ) + 2 * ε₁) := mul_le_mul_of_nonneg_left h1 hC40
      _ ≤ max C2 (max C3 C4) * F.βs m ^ (-(1 / 2 : ℝ) + 2 * ε₁) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h2

end YMFlow.M1.Forms
