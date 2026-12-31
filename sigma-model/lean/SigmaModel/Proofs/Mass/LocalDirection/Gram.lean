module

public import SigmaModel.Defs.Mob.Direction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Trace of the derivative Gram matrix in L6262 (MassLocalDirection). -/

public section

namespace SigmaModel.MassLocalDirection

open scoped Matrix.Norms.L2Operator

/-- A matrix entry is bounded by the Euclidean operator norm. -/
theorem entry_le_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  classical
  let v := EuclideanSpace.single j (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have h := A.l2_opNorm_mulVec v
  rw [hv, mul_one] at h
  let w : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (A.mulVec v.ofLp)
  have hwi : w i = A i j := by
    change (A.mulVec v.ofLp) i = _
    simp [v, EuclideanSpace.single, Matrix.col]
  have hsq : |w i| ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs] using
      (Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ i))
  rw [← hwi]
  exact ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq).trans h

/-- The Hilbert–Schmidt size of the tangential derivative. -/
@[expose] noncomputable def jacobianSize {n : ℕ} {ι : Type*} [Fintype ι]
    (y : (ι → Amb n) → Amb n) (q : Config ι n) : ℝ :=
  Real.sqrt (∑ a : Fin n, ∑ d : ι × Fin n, (mobJacobian y q a d) ^ 2)

theorem jacobianSize_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (y : (ι → Amb n) → Amb n) (q : Config ι n) : 0 ≤ jacobianSize y q :=
  Real.sqrt_nonneg _

/-- The trace of the actual Gram matrix bounds the squared derivative. -/
theorem jacobianSize_le {n : ℕ} {ι : Type*} [Fintype ι]
    (y : (ι → Amb n) → Amb n) (q : Config ι n) (e : Amb n)
    {t : ℝ} (ht : 0 < t * Fintype.card ι) :
    jacobianSize y q ≤ (n : ℝ) / Real.sqrt (t * Fintype.card ι) *
      (1 + ‖mobGram t y q - mobProjection e‖) := by
  classical
  let G := mobGram t y q
  let E := ‖G - mobProjection e‖
  let x := ∑ a : Fin n, ∑ d : ι × Fin n, (mobJacobian y q a d) ^ 2
  have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG (a : Fin n) : G a a = (t * Fintype.card ι) *
      ∑ d : ι × Fin n, (mobJacobian y q a d) ^ 2 := by
    simp only [G, mobGram, mobDirectionAdjoint, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    calc
      _ = (Real.sqrt (t * Fintype.card ι)) ^ 2 * (mobJacobian y q a d) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]
  have hdiag (a : Fin n) : G a a ≤ 1 + E := by
    have h := (le_abs_self ((G - mobProjection e) a a)).trans
      (entry_le_opNorm (G - mobProjection e) a a)
    simp [mobProjection, Matrix.sub_apply, Matrix.vecMulVec_apply, E] at h ⊢
    nlinarith [sq_nonneg (e a)]
  have hsum : (t * Fintype.card ι) * x ≤ (n : ℝ) * (1 + E) := by
    calc
      _ = ∑ a : Fin n, G a a := by simp [x, hG, Finset.mul_sum]
      _ ≤ ∑ _ : Fin n, (1 + E) := Finset.sum_le_sum fun a _ => hdiag a
      _ = _ := by simp [mul_add]
  have hE : 0 ≤ E := norm_nonneg _
  have hn : (1 : ℝ) ≤ n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (by exact_mod_cast h)
  change Real.sqrt x ≤ _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Real.sqrt_pos.2 ht)).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt ht.le]
  rcases hn with hn | hn
  · nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) * (1 + E) by positivity)
      (show 0 ≤ (n : ℝ) * (1 + E) - 1 by nlinarith)]
  · subst n
    simp [x]
end SigmaModel.MassLocalDirection
