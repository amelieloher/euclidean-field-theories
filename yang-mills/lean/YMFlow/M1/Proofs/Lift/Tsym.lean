module

public import YMFlow.M1.Defs.Aliases
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus11

/-!
# Lift: the symbol `T̂_j` (helper of Lift)

`T̂_0 = 1`, `T̂_{j+1}(k) = T̂_1(ℓ_jk) T̂_j(k)` for odd `b` (the Dirichlet averages are multiplicative),
`T̂_j` is diagonal and `2π`-periodic in each coordinate.
-/

public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

theorem That_zero (b r : ℕ) (k : Dir → ℂ) : That b r 0 k = 1 := by
  unfold That whatJ
  convert diagonal_one (n := Dir) (α := ℂ) using 2
  funext i
  simp [dirichletAvg]

theorem whatJ_succ {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℂ) :
    whatJ b r (j + 1) k =
      whatJ b r 1 (fun i => ((b ^ j : ℕ) : ℂ) * k i) * whatJ b r j k := by
  unfold whatJ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← mul_pow, pow_succ', pow_one]
  congr 1
  have := Lib.Torus.dirichletAvg_mul_Symbols hb (hb.pow (n := j)) (k α)
  simpa using this

theorem That_succ {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℂ) :
    That b r (j + 1) k = That b r 1 (fun i => ((b ^ j : ℕ) : ℂ) * k i) * That b r j k := by
  unfold That
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [whatJ_succ hb]
  have hg := Lib.Torus.pathSum_mul b (b ^ j) (k i)
  have e1 : (b ^ (j + 1)) = b * b ^ j := pow_succ' b j
  have h2 : ∑ n ∈ Finset.range (b ^ (j + 1)), Complex.exp (Complex.I * (n : ℂ) * k i) =
      Lib.Torus.pathSum (b * b ^ j) (k i) := by rw [e1]; rfl
  rw [h2, hg]
  unfold Lib.Torus.pathSum
  simp only [pow_one]
  ring

theorem That_shift (b r j : ℕ) (q : Dir → ℝ) (z : Dir → ℤ) :
    That b r j (realK fun a => q a + 2 * Real.pi * (z a : ℝ)) = That b r j (realK q) := by
  have h : ∀ a : Dir, realK (fun a => q a + 2 * Real.pi * (z a : ℝ)) a =
      realK q a + 2 * Real.pi * (z a : ℂ) := fun a => by simp [realK]
  unfold That whatJ
  congr 1
  funext i
  simp only [h]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [Lib.Torus.dirichletAvg_period]
  · refine Finset.sum_congr rfl fun n _ => ?_
    have := Lib.Torus.exp_int_period (n : ℤ) (z i) (realK q i)
    simpa using this

end YMFlow.M1.Lift

end
