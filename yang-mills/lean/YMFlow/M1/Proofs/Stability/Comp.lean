module

public import YMFlow.M1.Proofs.Stability.Arith

/-!
# Stability: linearity and composition of the conjugated symbols
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix

theorem conj_sub (b r j : ℕ) (Y Y' : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) :
    conjSymbol b r j (fun u => Y u - Y' u) k = conjSymbol b r j Y k - conjSymbol b r j Y' k := by
  unfold conjSymbol
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem conj_finset_sum {ι : Type} (s : Finset ι) (b r j : ℕ) (Y : ι → (Dir → ℝ) → Matrix Dir Dir ℂ)
    (k : Dir → ℝ) :
    conjSymbol b r j (fun u => ∑ i ∈ s, Y i u) k = ∑ i ∈ s, conjSymbol b r j (Y i) k := by
  unfold conjSymbol
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem conj_zero_scale (b r : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) :
    conjSymbol b r 0 Y k = Y k := by
  unfold conjSymbol
  have hT : ∀ u : Dir → ℝ, That b r 0 (realK u) = 1 := by
    intro u
    unfold That whatJ
    simp [dirichletAvg_one]
  have hk : fineMom b 0 k 0 = k := by
    funext a
    simp [fineMom]
  simp [centredCube_one, hT, ellC, hk]

theorem fineMom_succ (b j : ℕ) (hb0 : 0 < b) (k : Dir → ℝ) (z z' : Pt ℤ) :
    fineMom b j (fineMom b 1 k z) z' = fineMom b (j + 1) k (z + (b : ℤ) • z') := by
  funext a
  simp only [fineMom, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ, pow_zero, one_mul,
    Nat.cast_mul]
  have hb : (b : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem conj_succ (b r j : ℕ) (hb : Odd b) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) :
    conjSymbol b r (j + 1) Y k = conjSymbol b r 1 (conjSymbol b r j Y) k := by
  have hb0 : 0 < b := hb.pos
  unfold conjSymbol
  rw [pow_one, Finset.smul_sum]
  simp only [Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [sum_centredCube_succ b j hb]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [smul_smul, ← mul_pow]
  have hl : (ellC b (j + 1))⁻¹ = (ellC b 1)⁻¹ * (ellC b j)⁻¹ := by
    unfold ellC
    rw [pow_succ', ← mul_inv]
    push_cast
    rw [pow_one]
  rw [hl]
  rw [fineMom_succ b j hb0 k z z']
  congr 1
  have hT : That b r (j + 1) (realK (fineMom b (j + 1) k (z + (b : ℤ) • z'))) =
      That b r 1 (realK (fineMom b 1 k z)) *
        That b r j (realK (fineMom b (j + 1) k (z + (b : ℤ) • z'))) := by
    rw [That_succ b r j hb]
    congr 1
    refine That_period b r 1 _ _ fun i => ⟨z' i, ?_⟩
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    simp only [realK, fineMom, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hT, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end YMFlow.M1.Stability
