module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Four copies of a system of signs

The proof of the inequality of Griffiths, Hurst and Sherman (paper `paper/phi44eps.tex`, line 960) by four independent copies, after Ellis and Monroe. For four signs
`a, b, c, d` put `α = a+b+c+d`, `β = a+b-c-d`, `γ = a-b+c-d`, `δ = -a+b+c-d`. If an even number of the signs is `-1`, then only one of the four numbers is not zero, and otherwise all are
`±2` and their product is positive. Hence the sum of every monomial `α^i β^j γ^k δ^l` over the signs is nonnegative (`sum_rot_pow_nonneg`). So is the sum over all sites of a monomial
times the exponential of a combination of monomials with nonnegative coefficients (`sum_mono_mul_exp_nonneg`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.ThirdCumulant

/-- The signs of the four copies at one site. -/
abbrev FourSigns := ℤˣ × ℤˣ × ℤˣ × ℤˣ

/-- The coordinates `α, β, γ, δ`. -/
@[expose] def rot (u : FourSigns) : Fin 4 → ℝ :=
  ![((u.1 : ℤ) : ℝ) + ((u.2.1 : ℤ) : ℝ) + ((u.2.2.1 : ℤ) : ℝ) + ((u.2.2.2 : ℤ) : ℝ),
    ((u.1 : ℤ) : ℝ) + ((u.2.1 : ℤ) : ℝ) - ((u.2.2.1 : ℤ) : ℝ) - ((u.2.2.2 : ℤ) : ℝ),
    ((u.1 : ℤ) : ℝ) - ((u.2.1 : ℤ) : ℝ) + ((u.2.2.1 : ℤ) : ℝ) - ((u.2.2.2 : ℤ) : ℝ),
    -((u.1 : ℤ) : ℝ) + ((u.2.1 : ℤ) : ℝ) + ((u.2.2.1 : ℤ) : ℝ) - ((u.2.2.2 : ℤ) : ℝ)]

private theorem sum_units (f : ℤˣ → ℝ) : ∑ u, f u = f 1 + f (-1) := by
  rw [UnitsInt.univ, sum_pair (by decide)]

/-- The sum of a monomial over the signs at one site. -/
private theorem sum_rot_pow_nonneg (n : Fin 4 → ℕ) : 0 ≤ ∑ u : FourSigns, ∏ c, rot u c ^ n c := by
  simp only [Fintype.sum_prod_type, sum_units, Fin.prod_univ_four, rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  have h4 : (-4 : ℝ) = -1 * 4 := by norm_num
  have h2 : (-2 : ℝ) = -1 * 2 := by norm_num
  rw [h4, h2]
  simp only [mul_pow]
  rcases Nat.even_or_odd (n 0) with h0 | h0 <;> rcases Nat.even_or_odd (n 1) with h1 | h1 <;>
    rcases Nat.even_or_odd (n 2) with h2 | h2 <;> rcases Nat.even_or_odd (n 3) with h3 | h3 <;>
    simp only [h0.neg_one_pow, h1.neg_one_pow, h2.neg_one_pow, h3.neg_one_pow] <;> ring_nf <;> positivity

variable {X : Type*} [Fintype X]

/-- The monomial with the exponents `n` in the coordinates at all sites. -/
@[expose] def mono (n : X → Fin 4 → ℕ) (s : X → FourSigns) : ℝ := ∏ x, ∏ c, rot (s x) c ^ n x c

private theorem mono_add (n m : X → Fin 4 → ℕ) (s : X → FourSigns) : mono (n + m) s = mono n s * mono m s := by
  simp only [mono, Pi.add_apply, pow_add, prod_mul_distrib]

private theorem mono_nsmul (k : ℕ) (n : X → Fin 4 → ℕ) (s : X → FourSigns) : mono (k • n) s = mono n s ^ k := by
  simp only [mono, Pi.smul_apply, smul_eq_mul, mul_comm k, pow_mul, prod_pow]

/-- Every coordinate is a monomial, and so is a product of monomials. -/
theorem exists_mono_rot [DecidableEq X] (x : X) (c : Fin 4) : ∃ n : X → Fin 4 → ℕ, ∀ s, mono n s = rot (s x) c := by
  refine ⟨fun x' c' => if x' = x then (if c' = c then 1 else 0) else 0, fun s => ?_⟩
  rw [mono, prod_eq_single x (fun x' _ h => by simp [h]) (by simp), prod_eq_single c (fun c' _ h => by simp [h]) (by simp)]
  simp

theorem exists_mono_mul {f g : (X → FourSigns) → ℝ} (hf : ∃ n, ∀ s, mono n s = f s) (hg : ∃ n, ∀ s, mono n s = g s) :
    ∃ n, ∀ s, mono n s = f s * g s := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨n + m, fun s => by rw [mono_add, hn, hm]⟩

variable [DecidableEq X]

private theorem sum_mono_nonneg (n : X → Fin 4 → ℕ) : 0 ≤ ∑ s, mono n s := by
  have h : ∑ s, mono n s = ∏ x, ∑ u : FourSigns, ∏ c, rot u c ^ n x c :=
    (Fintype.prod_sum fun x (u : FourSigns) => ∏ c, rot u c ^ n x c).symm
  rw [h]
  exact prod_nonneg fun x _ => sum_rot_pow_nonneg (n x)

/-- The sum of a monomial times the exponential of a combination of monomials with nonnegative coefficients. -/
theorem sum_mono_mul_exp_nonneg {κ : Type*} (S : Finset κ) (a : κ → ℝ) (F : κ → (X → FourSigns) → ℝ) (ha : ∀ j ∈ S, 0 ≤ a j)
    (hF : ∀ j ∈ S, ∃ n, ∀ s, mono n s = F j s) (n : X → Fin 4 → ℕ) : 0 ≤ ∑ s, mono n s * Real.exp (∑ j ∈ S, a j * F j s) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simpa only [sum_empty, Real.exp_zero, mul_one] using sum_mono_nonneg n
  | insert j S hj ih =>
    have ih' := ih (fun k hk => ha k (mem_insert_of_mem hk)) fun k hk => hF k (mem_insert_of_mem hk)
    obtain ⟨m, hm⟩ := hF j (mem_insert_self j S)
    have h1 (s : X → FourSigns) : HasSum (fun k : ℕ => a j ^ k / k.factorial * (mono (n + k • m) s * Real.exp (∑ j ∈ S, a j * F j s)))
        (mono n s * Real.exp (∑ j ∈ insert j S, a j * F j s)) := by
      have h2 := (NormedSpace.expSeries_div_hasSum_exp (a j * F j s)).mul_left (mono n s * Real.exp (∑ j ∈ S, a j * F j s))
      rw [← Real.exp_eq_exp_ℝ] at h2
      rw [sum_insert hj, add_comm, Real.exp_add, ← mul_assoc]
      refine h2.congr_fun fun k => ?_
      rw [mono_add, mono_nsmul, hm, mul_pow]
      ring
    refine (hasSum_sum fun s (_ : s ∈ univ) => h1 s).nonneg fun k => ?_
    rw [← mul_sum]
    exact mul_nonneg (div_nonneg (pow_nonneg (ha j (mem_insert_self j S)) k) (Nat.cast_nonneg _)) (ih' _)

end Phi44Eps.Proofs.ThirdCumulant
