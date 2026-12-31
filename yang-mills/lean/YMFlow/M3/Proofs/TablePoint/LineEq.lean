module

public import YMFlow.M3.Proofs.TablePoint.Lines
public import YMFlow.M3.Proofs.TablePoint.Zp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# x.table.point, helper: the lines of AppB are the polynomials of `Lines`

`S̊_R`, `G̊_R`, `𝒢̇`, `G̊^χ`, `G̊^χ_x` are `κ•Σ_{n<5} c_n•𝔷ⁿ` with the coefficients `ScF`, `GcF`, `GdF`, `GhF`, `GxF`
(on `U0`, where `χ^{⟨1⟩}|y|⁻² = k₁`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

variable {N : ℕ}

theorem om_eq (a b : Fin 4) : ((om a.val b.val : ℚ) : ℝ) = OmegaM a b := by
  fin_cases a <;> fin_cases b <;> simp [ud_om, OmegaM]

theorem om2_eq (a b : Fin 4) : ((om2 a.val b.val : ℚ) : ℝ) = (OmegaM * OmegaM) a b := by
  fin_cases a <;> fin_cases b <;> simp [ud_om2, OmegaM, Matrix.mul_apply]

theorem dl_eq (a b : Fin 4) : ((dl a.val b.val : ℚ) : ℝ) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [ud_dl]

theorem rF_eq (y : Dir → ℝ) : rF y = esq y := (esq_eq y).symm

theorem qF_eq (y : Dir → ℝ) : qF y = qfrak y := by
  simp only [qF, qfrak]
  push_cast
  ring

theorem wpF_eq (R : ℝ) (y : Dir → ℝ) : wpF R y = esq y / 64 + qfrak y * varsig R y / 48 := by
  simp only [wpF, rF_eq, qF_eq]
  push_cast
  ring

variable (X : Lie N) (t R : ℝ)

theorem Scirc_zp : IsZp X t (Scirc X t R) (ScF R) := by
  intro y _
  simp only [Scirc, Lib.Laplace.kap, Finset.sum_range_succ, Finset.sum_range_zero, ScF, wpF_eq, pow_zero, pow_one, sq]
  push_cast
  module

theorem Gcirc_zp (a b : Fin 4) : IsZp X t (Gcirc X t R a b) (GcF R a b) := by
  intro y _
  simp only [Gcirc, Scirc, Lib.Laplace.kap, Finset.sum_range_succ, Finset.sum_range_zero, GcF, wpF_eq, rF_eq, pow_zero,
    pow_one, sq]
  push_cast
  simp only [dl_eq, om_eq, om2_eq]
  by_cases h : a = b
  · simp only [h, if_true]
    module
  · simp only [h, if_false]
    module

theorem Gdot_zp (a b : Fin 4) : IsZp X t (Gdot X t a b) (GdF a b) := by
  intro y _
  simp only [Gdot, Lib.Laplace.kap, Finset.sum_range_succ, Finset.sum_range_zero, GdF, rF_eq, qF_eq, pow_zero,
    pow_one, sq]
  push_cast
  simp only [dl_eq, om_eq, om2_eq]
  by_cases h : a = b
  · simp only [h, if_true]
    module
  · simp only [h, if_false]
    module

variable (χ : ℝ → ℝ)

theorem GchiCirc_zp (a b : Fin 4) : IsZp X t (GchiCirc χ X t R a b) (GhF χ R a b) := by
  intro y hy
  have h0 := (esq_pos hy).ne'
  have hk : chiBr χ R 1 y / esq y = kF χ R 1 y := by
    rw [chiBr_eq, pow_one]
    field_simp
  simp only [GchiCirc, Lib.Laplace.kap, Finset.sum_range_succ, Finset.sum_range_zero, GhF, rF_eq, pow_zero,
    pow_one, sq, hk]
  push_cast
  module

theorem GchiLine_zp (x : Dir → ℝ) (a b : Fin 4) : IsZp X t (GchiLine χ X t R x a b) (GxF χ R x a b) := by
  intro y hy
  rw [GchiLine, GchiCirc_zp X t R χ a b y hy, Gdot_zp X t a b y hy]
  simp only [GxF, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  module

end YMFlow.M3.Proofs.TablePoint
