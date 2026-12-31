module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Basics

/-!
# Statement 6.4(a)

`Weak` gives `β_m - 2κ_b ≤ β_{m+1} < β_m`; `Side` at the levels `m`, `m+1` gives the sides at least
`exp((β/2 - β_* - κ_b)/κ)`; for `β_m ≥ 4β_* + 8κ_b` this is at least `exp(β_m/(4κ))`.
For `N = 0`, `κ = 0` and `Weak` is contradictory, so no level `m+1` is defined.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Data

open YMFlow

theorem partA {N : ℕ} {ε : ℝ} {K : Construction N ε} (hW : Weak.Stmt N ε K)
    (hS : Side.Stmt N ε K) : Data.PartA N ε K := by
  have hb : (0 : ℝ) ≤ Real.log K.b :=
    Real.log_nonneg (by exact_mod_cast (by have := K.three_le_b; omega : 1 ≤ K.b))
  refine ⟨fun F m hm => ?_, ?_⟩
  · have := hW F m hm
    exact ⟨by linarith [this.2], this.1⟩
  · have hβs := K.three_le_βstar
    have hκ0 : 0 ≤ kappa N := by unfold kappa; positivity
    have hκ : 0 < kappa N ∨ kappa N = 0 := hκ0.lt_or_eq.imp id Eq.symm
    have hκb : 0 ≤ kappa N * Real.log K.b := mul_nonneg hκ0 hb
    rcases hκ with hκ | hκ
    · refine ⟨1 / (4 * kappa N), 4 * K.βstar + 8 * (kappa N * Real.log K.b), by positivity,
        by linarith, ?_⟩
      intro F m hm hA
      have hw := hW F m hm
      have hm0 : F.Def m := hm.prev
      obtain ⟨-, h2, h3⟩ := hS F m hm0
      obtain ⟨-, h2', h3'⟩ := hS F (m + 1) hm
      have hq : ∀ x : ℝ, 1 / (4 * kappa N) * x = (x / 4) / kappa N := fun x => by
        field_simp
      have e1 : 1 / (4 * kappa N) * F.βs m ≤
          (F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N := by
        rw [hq]; exact div_le_div_of_nonneg_right (by linarith) hκ.le
      have e2 : 1 / (4 * kappa N) * F.βs m ≤
          (F.βs (m + 1) / 2 - K.βstar - kappa N * Real.log K.b) / kappa N := by
        rw [hq]; exact div_le_div_of_nonneg_right (by linarith [hw.2]) hκ.le
      exact ⟨(Real.exp_le_exp.mpr e1).trans (h3.trans h2),
        (Real.exp_le_exp.mpr e2).trans (h3'.trans h2'), by linarith [hw.2]⟩
    · refine ⟨1, 3, one_pos, le_refl _, fun F m hm _ => ?_⟩
      exfalso
      have := hW F m hm
      rw [hκ] at this
      linarith [this.1, this.2]
end YMFlow.M1.Data
