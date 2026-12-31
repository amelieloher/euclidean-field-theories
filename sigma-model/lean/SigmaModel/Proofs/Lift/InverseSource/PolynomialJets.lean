module

public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Statements.Lift.Expansion

/-!
# Degree-bounded polynomial evaluation jets

Used to transfer the low-degree source polynomials through the Gaussian angle
integral at L4034–L4040.
-/

public section

namespace SigmaModel.LiftInverseSource

open LiftFlatScore MvPolynomial

private theorem power_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f : E → ℝ} {x : E} {B : ℝ} (hf : JetAt r f x B) (k : ℕ) :
    JetAt r (fun z => f z ^ k) x ((2 ^ r * B) ^ k) := by
  induction k with
  | zero => simpa using JetAt.const r (1 : ℝ) x
  | succ k ih =>
    have h := ih.mul hf
    rw [show 2 ^ r * (2 ^ r * B) ^ k * B = (2 ^ r * B) ^ (k + 1) by
      rw [pow_succ]; ring] at h
    simpa only [pow_succ] using h

/-- A polynomial of fixed degree has dimension-independent jets under a family
of linear coordinate readouts of operator norm at most one. -/
theorem polynomial_eval_jet {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : MvPolynomial I ℝ) (L : I → E →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (r D : ℕ) (hD : p.totalDegree ≤ D) (x : E) :
    JetAt r (fun z => p.eval (fun i => L i z)) x
      ((max 1 (D : ℝ)) ^ r * (2 ^ r * max 1 ‖x‖) ^ D *
        liftPolyNorm (fun _ => 1) p) := by
  classical
  let T := max 1 ‖x‖
  have hT : 1 ≤ T := le_max_left _ _
  have hS : 1 ≤ (2 : ℝ) ^ r * T := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) hT
  have hcoord (i : I) : JetAt r (L i) x T := (JetAt.linear (L i) x).mono
    (mul_le_of_le_one_left (by positivity) (hL i))
  have hmono (a : I →₀ ℕ) (ha : a ∈ p.support) :
      JetAt r (fun z => (monomial a (p.coeff a)).eval (fun i => L i z)) x
        ((max 1 (D : ℝ)) ^ r * (2 ^ r * T) ^ D * |p.coeff a|) := by
    have hsum : ∑ i ∈ a.support, a i ≤ D := (le_totalDegree ha).trans hD
    have hcard : a.support.card ≤ D := by
      calc
        a.support.card = ∑ i ∈ a.support, (1 : ℕ) := by simp
        _ ≤ ∑ i ∈ a.support, a i := Finset.sum_le_sum fun i hi =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        _ ≤ D := hsum
    have hprod := Tools.jetAt_finset_prod a.support
      (fun i _ => power_jet (hcoord i) (a i))
    have hprod' := hprod.smul (p.coeff a)
    have he : (fun z => (monomial a (p.coeff a)).eval (fun i => L i z)) =
        fun z => p.coeff a • ∏ i ∈ a.support, L i z ^ a i := by
      funext z
      rw [eval_monomial]
      rfl
    rw [he]
    refine hprod'.mono ?_
    rw [Real.norm_eq_abs, Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ |p.coeff a| * ((max 1 (D : ℝ)) ^ r * (2 ^ r * T) ^ D) := by
        gcongr
      _ = _ := by ring
  have hsum := JetAt.sum p.support hmono
  have he : (fun z => p.eval (fun i => L i z)) =
      fun z => ∑ a ∈ p.support, (monomial a (p.coeff a)).eval (fun i => L i z) := by
    funext z
    rw [← map_sum, p.support_sum_monomial_coeff]
  rw [he]
  refine hsum.mono ?_
  unfold liftPolyNorm
  simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, Finset.mul_sum]
  rfl

end SigmaModel.LiftInverseSource
