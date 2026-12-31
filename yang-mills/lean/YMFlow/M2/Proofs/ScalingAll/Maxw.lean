module

public import YMFlow.M2.Proofs.ScalingAll.Step4
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus10

/-!
# The Maxwell coefficient of `J_{m,j}^*k`

For a kernel `k` with `|k̂ - πK̂₀| ≤ B|k|⁴`: `J^*k = J^*(k - πK_m) + π(J^*K_m - K_{m+j}) + πK_{m+j}`; the first
two have symbols `O(|h|⁴)` (`pk_symbol_le`, `resid`), the last has Maxwell coefficient `π`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

theorem hsq2_le_kEuc3 (q : Dir → ℝ) : hsq q ^ 2 ≤ 4 * kEuc q ^ 3 := by
  have h1 := hsq2_le_kEuc4 q
  have h2 := Lib.Misc.hsq_le q
  have h0 := Lib.Misc.hsq_nonneg q
  have hk : 0 ≤ kEuc q := Real.sqrt_nonneg _
  by_cases h : kEuc q ≤ 4
  · calc hsq q ^ 2 ≤ kEuc q ^ 4 := h1
      _ = kEuc q * kEuc q ^ 3 := by ring
      _ ≤ 4 * kEuc q ^ 3 := by gcongr
  · push Not at h
    have : (64 : ℝ) ≤ kEuc q ^ 3 := by
      have : (4 : ℝ) ^ 3 ≤ kEuc q ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
      norm_num at this; linarith
    nlinarith

theorem smul_transInv {A : Kern} (hA : A.TransInv) (c : ℝ) : (c • A).TransInv := by
  intro v e e'
  simp only [Pi.smul_apply, smul_eq_mul, hA v e e']

theorem RowB.smul {A : Kern} {a : ℝ} (hA : Lib.Torus.RowB A a) (c : ℝ) : Lib.Torus.RowB (c • A) (|c| * a) := by
  intro e
  have h : ∀ f, |(c • A) e f| = |c| * |A e f| := fun f => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  simp only [h]
  refine ⟨(hA e).1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hA e).2 (abs_nonneg _)

theorem ColB.smul {A : Kern} {a : ℝ} (hA : Lib.Series.ColB A a) (c : ℝ) : Lib.Series.ColB (c • A) (|c| * a) := by
  rw [Lib.Torus.colB_iff_rowB]
  exact RowB.smul ((Lib.Torus.colB_iff_rowB _ _).1 hA) c

theorem pk_smul (J k : Kern) (c : ℝ) : pk J (c • k) = c • pk J k := by
  funext f f'
  rw [pk_eq_tsum, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, pk_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun e => ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  rw [show (∑' e', J e f * ((c • k) e e' * J e' f')) = ∑' e', c * (J e f * (k e e' * J e' f')) from
    tsum_congr fun e' => by simp only [Pi.smul_apply, smul_eq_mul]; ring, tsum_mul_left]

theorem proj_sub_smul {A B : Matrix Dir Dir ℂ} {P : Matrix Dir Dir ℂ} (hA : A = P * A * P)
    (hB : B = P * B * P) (c : ℂ) : A - c • B = P * (A - c • B) * P := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hA, ← hB]

end YMFlow.M2.Proofs.ScalingAll
