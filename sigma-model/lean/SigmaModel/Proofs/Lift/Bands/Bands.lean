module

public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm

/-!
# Schur bounds for the spatial bands

`LiftBands` at L4196–L4211 follows by applying Schur to the two matrix estimates.
The coarse bound has exponent one half and the fine bound retains its matrix exponent.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

namespace LiftBands

private theorem coarse_sqrt {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    {j h : ℕ} (hjh : j ≤ h) :
    Real.sqrt (B / L ^ h * (B * L ^ j)) = B * L ^ (-(1 / 2 : ℝ) * (h - j : ℕ)) := by
  let d := h - j
  have hsplit : h = j + d := (Nat.add_sub_of_le hjh).symm
  have hprod : B / L ^ h * (B * L ^ j) = B ^ 2 * (L ^ d)⁻¹ := by
    rw [hsplit, pow_add]
    field_simp [hL.ne']
  rw [hprod]
  change Real.sqrt (B ^ 2 * (L ^ d)⁻¹) = B * L ^ (-(1 / 2 : ℝ) * (d : ℝ))
  have hpow : (L ^ (-(1 / 2 : ℝ) * (d : ℝ))) ^ 2 = (L ^ d)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hL.le,
      show -(1 / 2 : ℝ) * (d : ℝ) * 2 = -(d : ℝ) by ring,
      Real.rpow_neg hL.le, Real.rpow_natCast]
  rw [← hpow, ← mul_pow, Real.sqrt_sq (by positivity)]

private theorem fine_sqrt {B s d : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (hd : 0 ≤ d) :
    Real.sqrt (B / s * d * (B * s * d)) = B * d := by
  rw [show B / s * d * (B * s * d) = (B * d) ^ 2 by field_simp,
    Real.sqrt_sq (mul_nonneg hB hd)]

private theorem bandGap {j h : ℕ} (hjh : j ≤ h) :
    ((h : ℤ) - j).natAbs = h - j := by
  exact Int.ofNat_inj.mp
    ((Int.natAbs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hjh))).trans
      (Int.natCast_sub hjh).symm)

private theorem bandGap_reverse {h j : ℕ} (hhj : h ≤ j) :
    ((h : ℤ) - j).natAbs = j - h := by
  rw [← Int.natAbs_neg, neg_sub]
  exact bandGap hhj

end LiftBands

open LiftBands in
theorem LiftBands.proof_of (hCoarse : LiftBandCoarseMatrices.Stmt)
    (hFine : LiftBandFineMatrices.Stmt) : LiftBands.Stmt := by
  intro A F
  obtain ⟨B₁, L₁, hB₁, hCoarse⟩ := hCoarse A F
  obtain ⟨B₂, ε, L₂, hB₂, hε, hFine⟩ := hFine A F
  refine ⟨max B₁ B₂, min ε (1 / 2), max 2 (max L₁ L₂), ?_, ?_, le_max_left .., ?_⟩
  · exact hB₁.trans_le (le_max_left _ _)
  · exact lt_min hε (by norm_num)
  intro φ L hφ hL g hg κ C hForm hTower i k h j X hhk hjk hX Ω E _ _ _ μ p f hp hf
  have h₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have h₁ : 1 ≤ L := by omega
  have hLreal : 1 ≤ (L : ℝ) := by exact_mod_cast h₁
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLreal
  have hp₁ : 1 ≤ p := by linarith
  let K := X.liftBand g i k h * X.liftGradPred g C i j
  let s := (L : ℝ) ^ j
  have hs : 0 < s := pow_pos hLpos _
  let a := min ε (1 / 2)
  change (∀ e, MemLp (liftKernelAct K f e) (ENNReal.ofReal p) μ) ∧
    Bg.MixedNorm.squareNorm μ p (liftKernelAct K f) ≤
      max B₁ B₂ * (L : ℝ) ^ (-a * (((h : ℤ) - j).natAbs - 1 : ℕ)) *
        Bg.MixedNorm.squareNorm μ p f
  have hn : 0 ≤ Bg.MixedNorm.squareNorm μ p f := Real.sqrt_nonneg _
  by_cases hjh : j ≤ h
  · have hL₁ := (le_max_left L₁ L₂).trans ((le_max_right 2 _).trans hL)
    have hK := hCoarse φ L hφ h₁ hL₁ hg κ C hForm hTower i k h j X hjh hhk hX
    obtain ⟨hm, hb⟩ := liftKernelAct_schur Bg.MixedNorm.proof.2.2.1 μ p
      (B₁ / (L : ℝ) ^ h) (B₁ * s) K f hp₁ (by positivity) (by positivity) hf hK
    rw [coarse_sqrt hLpos hB₁.le hjh] at hb
    rw [bandGap hjh]
    have hpow : (L : ℝ) ^ (-(1 / 2 : ℝ) * (h - j : ℕ)) ≤
        (L : ℝ) ^ (-a * (h - j - 1 : ℕ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hLreal
      have hgap : ((h - j - 1 : ℕ) : ℝ) ≤ (h - j : ℕ) := by exact_mod_cast Nat.sub_le _ _
      simpa only [neg_mul] using neg_le_neg (calc
        a * (h - j - 1 : ℕ) ≤ (1 / 2 : ℝ) * (h - j - 1 : ℕ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
        _ ≤ (1 / 2 : ℝ) * (h - j : ℕ) := mul_le_mul_of_nonneg_left hgap (by norm_num))
    refine ⟨hm, hb.trans (mul_le_mul_of_nonneg_right ?_ hn)⟩
    exact mul_le_mul (le_max_left _ _) hpow (by positivity) (hB₁.le.trans (le_max_left _ _))
  · have hhj : h < j := Nat.lt_of_not_ge hjh
    have hL₂ := (le_max_right L₁ L₂).trans ((le_max_right 2 _).trans hL)
    let d := (L : ℝ) ^ (-ε * (j - h - 1 : ℕ))
    have hd : 0 ≤ d := Real.rpow_nonneg hLpos.le _
    have hK := hFine φ L hφ h₁ hL₂ hg κ C hForm hTower i k h j X hhj hjk hX
    obtain ⟨hm, hb⟩ := liftKernelAct_schur Bg.MixedNorm.proof.2.2.1 μ p
      (B₂ / s * d) (B₂ * s * d) K f hp₁ (by positivity) (by positivity) hf hK
    rw [fine_sqrt hB₂.le hs hd] at hb
    rw [bandGap_reverse hhj.le]
    have hpow : d ≤ (L : ℝ) ^ (-a * (j - h - 1 : ℕ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hLreal
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)
    refine ⟨hm, hb.trans (mul_le_mul_of_nonneg_right ?_ hn)⟩
    exact mul_le_mul (le_max_right _ _) hpow hd (hB₂.le.trans (le_max_right _ _))

end SigmaModel
