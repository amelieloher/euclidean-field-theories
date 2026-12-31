module

public import KPZ.Statements.Sec06.Analysis

/-! The local polynomial approximation extended to the full sampling cube. -/

namespace KPZ

public theorem sampledFunctionExpansion_partPointwise :
    SampledFunctionExpansion.partPointwise.Stmt := by
  classical
  intro k m
  let d := 2 * k + 1
  let N := Fintype.card (Fin m → Fin (d + 1))
  let C : ℝ := ((N : ℝ) + 1) * 2 ^ (d + 1)
  have hc : 1 ≤ C := by
    dsimp [C]
    have hpow : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
    exact hpow.trans (le_mul_of_one_le_left (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  refine ⟨C, zero_lt_one.trans_le hc, ?_⟩
  intro U hU Υ Q hdeg hcoeff hlocal z hz
  change _ ≤ C * (U ^ (d + 1) + |Υ z|) * ‖z - 1‖ ^ (d + 1)
  have hu : 0 ≤ U := zero_le_one.trans hU
  have hUp := le_self_pow₀ hU (show d + 1 ≠ 0 by omega)
  by_cases hnear : ‖z - 1‖ ≤ 1 / 2
  · apply (hlocal z hnear).trans
    gcongr
    calc
      U ≤ U ^ (d + 1) + |Υ z| := le_add_of_le_of_nonneg hUp (abs_nonneg _)
      _ ≤ C * (U ^ (d + 1) + |Υ z|) := le_mul_of_one_le_left (by positivity) hc
  have hdegree (p : Q.support) : ∑ i, p.val i ≤ d := by
    have h := (MvPolynomial.le_totalDegree p.property).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h
  let encode (p : Q.support) (i : Fin m) : Fin (d + 1) :=
    ⟨p.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun i => p.val i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hdegree p))⟩
  have hn : Q.support.card ≤ N := by
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective encode
    intro p q hpq
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hpq i)
  have hpoly : |MvPolynomial.eval z Q| ≤ (N : ℝ) * U ^ (d + 1) := by
    rw [MvPolynomial.eval_eq']
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _p ∈ Q.support, U ^ (d + 1) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hz i).1 _)]
        have hprod : (∏ i, z i ^ p i) ≤ U ^ d := by
          calc
            _ ≤ ∏ i, U ^ p i :=
              Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hz i).1 _) fun i _ =>
                pow_le_pow_left₀ (hz i).1 (hz i).2 _
            _ = U ^ (∑ i, p i) := Finset.prod_pow_eq_pow_sum ..
            _ ≤ _ := pow_le_pow_right₀ hU (hdegree ⟨p, hp⟩)
        rw [pow_succ, mul_comm (U ^ d)]
        exact mul_le_mul (hcoeff _) hprod (Finset.prod_nonneg fun i _ => pow_nonneg (hz i).1 _) hu
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have hfar : 1 ≤ 2 ^ (d + 1) * ‖z - 1‖ ^ (d + 1) := by
    rw [← mul_pow, ← one_pow (d + 1)]
    exact pow_le_pow_left₀ zero_le_one (by linarith [lt_of_not_ge hnear]) _
  calc
    _ ≤ |Υ z| + (N : ℝ) * U ^ (d + 1) := (abs_sub _ _).trans (add_le_add_right hpoly _)
    _ ≤ ((N : ℝ) + 1) * (U ^ (d + 1) + |Υ z|) := by
      have hN : 0 ≤ (N : ℝ) := by positivity
      nlinarith only [mul_nonneg hN (abs_nonneg (Υ z)), pow_nonneg hu (d + 1)]
    _ ≤ _ := by
      dsimp only [C]
      rw [mul_right_comm ((N : ℝ) + 1), mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hfar

end KPZ
