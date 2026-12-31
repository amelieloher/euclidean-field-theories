module

public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore
public import SigmaModel.Proofs.Cost.Copied.Scales

/-! Numerical collar propagation, L4938 and L4958. -/

public section

namespace SigmaModel.CostFixedRotation

open CostLiftOne

private theorem room_terms {x A S C p z : ℝ} {l : ℕ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hS : 1 ≤ S) (hC : 1 ≤ C) (_hp : 0 ≤ p)
    (hlog : p ≤ A*S^18)
    (h : (x+A+C+1)*x^l*S^30 ≤ z/8) :
    x^l*(x+p) ≤ z/8 ∧ C*x^l*S^18 ≤ z/8 := by
  have hpow : S^18 ≤ S^30 := pow_le_pow_right₀ hS (by norm_num)
  have hpow1 : 1 ≤ S^30 := one_le_pow₀ hS
  have hLpow : 0 ≤ x^l := pow_nonneg hx _
  constructor
  · calc
      _ ≤ x^l*(x+A*S^18) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hLpow
      _ ≤ x^l*(x*S^30+A*S^30) := mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_right hx hpow1)
          (mul_le_mul_of_nonneg_left hpow hA)) hLpow
      _ = (x+A)*x^l*S^30 := by ring
      _ ≤ (x+A+C+1)*x^l*S^30 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hLpow)
          (by positivity)
      _ ≤ _ := h
  · calc
      _ ≤ C*x^l*S^30 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (x+A+C+1)*x^l*S^30 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hLpow)
          (by positivity)
      _ ≤ _ := h

private theorem room_ceil {x y z : ℝ} (hz : 8 ≤ z) (hxb : x ≤ z/8) (hy : y ≤ z/8) :
    x + (⌈z/2⌉₊ : ℝ) ≤ ⌈z⌉₊ ∧ x + (⌈y⌉₊ : ℝ) ≤ ⌈z⌉₊ := by
  have hhalf := Nat.ceil_lt_add_one (show 0 ≤ z/2 by linarith)
  have hf := Nat.le_ceil z
  have h₁ : x + (⌈z/2⌉₊ : ℝ) ≤ ⌈z⌉₊ := by linarith
  refine ⟨h₁,?_⟩
  have hceil : ⌈y⌉₊ ≤ ⌈z/2⌉₊ := Nat.ceil_mono (by linarith)
  exact (add_le_add_right (by exact_mod_cast hceil) _).trans h₁

theorem room_of_scale {n L j : ℕ} {β M : ℝ} {b B : ℕ → ℝ}
    (sc : ScaleBounds n L j β M b B) (hM : 0 ≤ M) (Csupp : ℝ) (hCsupp : 1 ≤ Csupp)
    (inc : ℝ) (hinc : inc = increment n L)
    (z : ℝ) (hz : 8 ≤ z) (l : ℕ) (hl : l ≤ j)
    (hC : ((L : ℝ) + (1+inc+M)^18 + Csupp + 1) *
      (L : ℝ)^l * (1+Real.log (B l))^30 ≤ z/8) :
    (L : ℝ)^l * (L+Real.log (b l)^18) + (⌈z/2⌉₊ : ℝ) ≤ ⌈z⌉₊ ∧
    (L : ℝ)^l * (L+Real.log (b l)^18) +
      (⌈Csupp*(L : ℝ)^l*(1+Real.log (B l))^18⌉₊ : ℝ) ≤ ⌈z⌉₊ := by
  have hσ : 1 ≤ 1+Real.log (B l) := le_add_of_nonneg_right (Real.log_nonneg (sc.strength l hl))
  have hlog := sc.log_bound hM (show l ≤ l from le_rfl) hl
  simp only [Nat.sub_self,Nat.cast_zero,add_zero,mul_one,← hinc] at hlog
  have hlog' := pow_le_pow_left₀ (Real.log_nonneg (sc.nominal l hl)) hlog 18
  rw [mul_pow] at hlog'
  have h := room_terms (x := L) (A := (1+inc+M)^18) (S := 1+Real.log (B l))
    (C := Csupp) (p := Real.log (b l)^18) (z := z) (l := l)
    (by positivity) (by positivity) hσ hCsupp (by positivity) hlog' hC
  exact room_ceil hz h.1 h.2

end SigmaModel.CostFixedRotation
