module

public import Phi44.Proofs.Foundations.GPPS.Limit.Box
public import Phi44.Proofs.Foundations.GPPS.Limit.LocalTests

/-! # Spin tests for a prescribed finite bond assignment

The test keeps the endpoint counts and the exponential of the removed
interactions (GPPS (5.1)–(5.3), pp. 46–47).
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

/-- The two endpoints of each removed bond are in the test volume.
The exponents can be the endpoint counts of any fixed assignment. -/
@[expose] public noncomputable def bondRemovalTest {V : Finset Site} {ι : Type*}
    (E : Finset ι) (u v : ι → V) (J : ι → ℝ) (A : V → ℕ) (z : V → ℝ) : ℝ :=
  (∏ x, z x ^ A x) * Real.exp (-(∑ e ∈ E, J e * z (u e) * z (v e)))

private theorem bondRemovalTest_continuous {V : Finset Site} {ι : Type*}
    (E : Finset ι) (u v : ι → V) (J : ι → ℝ) (A : V → ℕ) :
    Continuous (bondRemovalTest E u v J A) := by
  unfold bondRemovalTest
  fun_prop

private theorem abs_coord_le_sum_squares {V : Finset Site} (z : V → ℝ) (x : V) :
    |z x| ≤ Real.exp (∑ y : V, z y ^ 2) := by
  have hx : z x ^ 2 ≤ ∑ y : V, z y ^ 2 :=
    Finset.single_le_sum (fun y _ => sq_nonneg (z y)) (Finset.mem_univ x)
  calc
    |z x| ≤ 1 + z x ^ 2 := by nlinarith only [sq_nonneg (|z x| - 1 / 2), sq_abs (z x)]
    _ ≤ 1 + ∑ y : V, z y ^ 2 := by gcongr
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

private theorem abs_pair_le_sum_squares {V : Finset Site} (z : V → ℝ) (x y : V) :
    |z x * z y| ≤ ∑ w : V, z w ^ 2 := by
  have hx : z x ^ 2 ≤ ∑ w : V, z w ^ 2 :=
    Finset.single_le_sum (fun w _ => sq_nonneg (z w)) (Finset.mem_univ x)
  have hy : z y ^ 2 ≤ ∑ w : V, z w ^ 2 :=
    Finset.single_le_sum (fun w _ => sq_nonneg (z w)) (Finset.mem_univ y)
  rw [abs_mul]
  nlinarith only [sq_nonneg (|z x| - |z y|), sq_abs (z x), sq_abs (z y), hx, hy]

private theorem bondRemovalTest_square_bound {V : Finset Site} {ι : Type*}
    (E : Finset ι) (u v : ι → V) (J : ι → ℝ) (A : V → ℕ) :
    ∃ N : ℕ, ∀ z, bondRemovalTest E u v J A z ^ 2 ≤
      Real.exp ((N : ℝ) * ∑ x : V, z x ^ 2) := by
  let T := ((∑ x : V, A x) : ℝ) + ∑ e ∈ E, |J e|
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * T)
  refine ⟨N, fun z => ?_⟩
  let S := ∑ x : V, z x ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg (z x)
  have hprod : |∏ x, z x ^ A x| ≤ Real.exp (((∑ x : V, A x) : ℝ) * S) := by
    rw [Finset.abs_prod, ← Nat.cast_sum, Real.exp_nat_mul, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [abs_pow]
    exact Finset.prod_le_prod₀ (fun x _ => pow_nonneg (abs_nonneg (z x)) _) fun x _ => by
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_sum_squares z x) _
  have hs : -(∑ e ∈ E, J e * z (u e) * z (v e)) ≤ (∑ e ∈ E, |J e|) * S := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    calc
      -(J e * z (u e) * z (v e)) ≤ |J e * (z (u e) * z (v e))| := by
        rw [mul_assoc]
        exact neg_le_abs _
      _ ≤ |J e| * S := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_pair_le_sum_squares z _ _) (abs_nonneg _)
  have htest : |bondRemovalTest E u v J A z| ≤ Real.exp (T * S) := by
    unfold bondRemovalTest
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), show T * S =
      ((∑ x : V, A x) : ℝ) * S + (∑ e ∈ E, |J e|) * S from add_mul _ _ _, Real.exp_add]
    exact mul_le_mul hprod (Real.exp_le_exp.mpr hs) (Real.exp_nonneg _) (Real.exp_nonneg _)
  calc
    _ = |bondRemovalTest E u v J A z| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.exp (T * S)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htest _
    _ = Real.exp ((2 * T) * S) := by rw [← Real.exp_nat_mul, mul_assoc]; norm_cast
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN hS)

private theorem sum_restrict_squares (V : Finset Site) (φ : Field) :
    (∑ x : V, restrictTo V φ x ^ 2) = ∑ x ∈ V, φ x ^ 2 := by
  rw [← Finset.attach_eq_univ]
  exact Finset.sum_attach V (fun x => φ x ^ 2)

/-- With the constant positive exterior, local moment convergence controls
the full spin test in the bond-removal identity. -/
public theorem plus_bond_removal_test_limit (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ν : Measure Field} [IsFiniteMeasure ν]
    (hc : ConvergesLocallyWithMoments
      (fun r => specification g lam 0 (box r) (plusBoundary r)) ν)
    {V : Finset Site} {ι : Type*} (E : Finset ι) (u v : ι → V)
    (J : ι → ℝ) (A : V → ℕ) :
    let F (φ : Field) := bondRemovalTest E u v J A (restrictTo V φ)
    Integrable F ν ∧
    (∀ᶠ r in atTop, Integrable F (specification g lam 0 (box r) (plusBoundary r))) ∧
    Tendsto (fun r => ∫ φ, F φ ∂specification g lam 0 (box r) (plusBoundary r)) atTop
      (𝓝 (∫ φ, F φ ∂ν)) := by
  intro F
  obtain ⟨N, hN⟩ := bondRemovalTest_square_bound E u v J A
  obtain ⟨B, hB, hb⟩ := plus_box_exponential_moment hm hg lam N V
  exact local_test_limit_of_square_bound hc (bondRemovalTest_continuous E u v J A) hB <|
    hb.mono fun r hr =>
      (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (hN (restrictTo V φ))).trans
        (by simpa only [sum_restrict_squares] using hr)

/-- The same test converges in the zero-exterior boxes. -/
public theorem free_bond_removal_test_limit (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ν : Measure Field} [IsFiniteMeasure ν]
    (hc : ConvergesLocallyWithMoments (boxGibbs g lam) ν)
    {V : Finset Site} {ι : Type*} (E : Finset ι) (u v : ι → V)
    (J : ι → ℝ) (A : V → ℕ) :
    let F (φ : Field) := bondRemovalTest E u v J A (restrictTo V φ)
    Integrable F ν ∧
    (∀ᶠ r in atTop, Integrable F (boxGibbs g lam r)) ∧
    Tendsto (fun r => ∫ φ, F φ ∂boxGibbs g lam r) atTop (𝓝 (∫ φ, F φ ∂ν)) := by
  intro F
  obtain ⟨N, hN⟩ := bondRemovalTest_square_bound E u v J A
  obtain ⟨C, hC⟩ := local_exponential_moment hm hg lam 0 N
  have hV : ∀ᶠ r in atTop, V ⊆ box r :=
    (Filter.eventually_all_finset V).mpr (fun x _ => eventually_mem_box x)
  let B := Real.exp ((N : ℝ) * (C * V.card))
  let inst (n : ℕ) : IsFiniteMeasure (boxGibbs g lam n) :=
    specification_isFiniteMeasure g lam 0 (box n) 0
  refine local_test_limit_of_square_bound (B := B) hc (bondRemovalTest_continuous E u v J A)
    (Real.exp_nonneg _) ?_
  filter_upwards [hV] with r hr
  have h := hC (box r) V hr 0 0 (fun x _ => by simp)
  have hB : (∫⁻ φ, ENNReal.ofReal (Real.exp ((N : ℝ) * ∑ x ∈ V, φ x ^ 2))
      ∂boxGibbs g lam r) ≤ ENNReal.ofReal B := by simpa [B, boxGibbs] using h
  exact (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (hN (restrictTo V φ))).trans
    (by simpa only [sum_restrict_squares] using hB)

end Phi44.Proofs.GPPSLimit
