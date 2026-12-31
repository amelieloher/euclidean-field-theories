module

public import Phi44.Statements.S8a.StepKernels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence of the moments in Proposition 8.12

The decrease bound at paper line 1804 is summable against every fixed coordinate
power, in particular the weights at lines 2148 and 2172.
-/

namespace Phi44.Proofs

private theorem abs_coord_le_norm (z : Site) (i : Fin 4) : |(z i : ℝ)| ≤ siteNorm z := by
  unfold siteNorm
  rw [Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_abs]
  exact Finset.single_le_sum (f := fun j => ((z j : ℤ) : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem exp_int_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * |(z : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)
  constructor
  · refine h.congr fun n => ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]
  · refine h.congr fun n => ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      mul_comm]

private theorem exp_sum_abs_summable {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Summable (fun z : Fin d → ℤ => Real.exp (-a * ∑ i, |((z i : ℤ) : ℝ)|)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    apply e.summable_iff.mp
    refine ((exp_int_summable ha).mul_of_nonneg ih
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)).congr ?_
    intro z
    change _ = Real.exp (-a * ∑ i, |((Fin.cons (α := fun _ => ℤ) z.1 z.2 i : ℤ) : ℝ)|)
    rw [Fin.sum_univ_succ, Fin.cons_zero, mul_add, Real.exp_add]
    simp only [Fin.cons_succ]

private theorem exp_siteNorm_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Site => Real.exp (-a * siteNorm z)) := by
  refine (exp_sum_abs_summable (half_pos (half_pos ha)) 4).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _) fun z => Real.exp_le_exp.mpr ?_
  have h := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => abs_coord_le_norm z i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hh := mul_le_mul_of_nonneg_left h ha.le
  linarith

/-- An exponential bound in the Euclidean separation allows any fixed polynomial
moment to be taken as an absolutely convergent sum. -/
public theorem coef_summable_moment_of_exp {f : Site → ℝ} {a A : ℝ}
    (ha : 0 < a) (hf : ∀ z, |f z| ≤ A * Real.exp (-a * siteNorm z))
    (p : ℕ) : Summable (fun z : Site => (z 0 : ℝ) ^ p * f z) := by
  let c := (p.factorial : ℝ) / (a / 2) ^ p
  refine ((exp_siteNorm_summable (half_pos ha)).mul_left (A * c)).of_norm_bounded fun z => ?_
  have ha2 : 0 < a / 2 := half_pos ha
  have hz : 0 ≤ siteNorm z := Real.sqrt_nonneg _
  have hp := Real.pow_div_factorial_le_exp (a / 2 * siteNorm z) (mul_nonneg ha2.le hz) p
  have hw : |(z 0 : ℝ)| ^ p ≤ c * Real.exp (a / 2 * siteNorm z) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm z 0) p).trans ?_
    dsimp [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha2 _), mul_comm (_ ^ p) (_ ^ p), ← mul_pow]
    simpa only [mul_comm (p.factorial : ℝ)] using
      (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos p)).mp hp
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ (c * Real.exp (a / 2 * siteNorm z)) * (A * Real.exp (-a * siteNorm z)) :=
      mul_le_mul hw (hf z) (abs_nonneg _) (by dsimp [c]; positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.exp_add, show a / 2 * siteNorm z + -a * siteNorm z =
        -(a / 2) * siteNorm z by ring, mul_comm c A]

/-- The mass-zero decrease in the variable `z = y - x` has summable moments. -/
public theorem coef_summable_stepDecreaseZ4 (h : StepKernels.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) (m : ℕ)
    (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) (x : Site) (p : ℕ) :
    Summable (fun z : Site => (z 0 : ℝ) ^ p * stepDecreaseZ4 b m ν 0 k x (x + z)) := by
  obtain ⟨a, ha, A, hA, hbnd⟩ := h b hb hodd
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine coef_summable_moment_of_exp (a := a / (b : ℝ) ^ (m + 1))
    (A := A * (((b : ℝ) ^ m) ^ (2 * k))⁻¹) (by positivity) ?_ p
  intro z
  have hd := (hbnd m ν hν 0 ⟨le_rfl, by positivity⟩).2.2.2.2 k hk x (x + z)
  have he : siteNorm (x - (x + z)) = siteNorm z := by
    rw [show x - (x + z) = -z by abel]
    unfold siteNorm
    simp only [Pi.neg_apply, Int.cast_neg, neg_sq]
  rw [← neg_div, div_mul_eq_mul_div]
  simpa only [he] using hd

end Phi44.Proofs
