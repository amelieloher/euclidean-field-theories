module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.ZeroSourceForm.Midpoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Products of unit tests in the midpoint rule at paper line 3423. -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ZeroSourceForm

theorem unitTest_compact {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) :
    HasCompactSupport q :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a 1) fun z hz => by
    by_contra h
    exact hz (hq.eq_zero z (lt_of_not_ge (fun hle => h (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hle))))

private theorem unitTest_abs_le {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) (z : Space) :
    |q z| ≤ 1 := by
  simpa only [coordDeriv, iteratedFDeriv_zero_apply] using hq.bound 0 (by decide) Fin.elim0 z

private theorem unitTest_deriv_opNorm {a z : Space} {q : Space → ℝ} (hq : IsUnitTest a q)
    {k : ℕ} (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k q z‖ ≤ 9 := by
  let L := iteratedFDeriv ℝ k q z
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change ‖L‖ ≤ 9
  refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun v => ?_
  have hrepr (i : Fin k) : (∑ j, ((v i) j) • e j) = v i := by
    simpa only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using e.sum_repr (v i)
  have heval (j : Fin k → Fin 3) : ‖L (fun i => e (j i))‖ ≤ 1 := by
    simpa only [L, e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Real.norm_eq_abs, coordDeriv] using hq.bound k hk j z
  have hv : L v = ∑ j : Fin k → Fin 3, (∏ i, (v i) (j i)) * L (fun i => e (j i)) := by
    calc
      L v = L.toMultilinearMap (fun i => ∑ j, (v i) j • e j) := by simp only [hrepr]; rfl
      _ = _ := by
        rw [L.toMultilinearMap.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl
  calc
    ‖L v‖ ≤ ∑ j : Fin k → Fin 3, ‖(∏ i, (v i) (j i)) * L (fun i => e (j i))‖ := by
      rw [hv]
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin k → Fin 3, ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_right (by positivity) (heval j) |>.trans
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (j i))
    _ = (3 : ℝ) ^ k * ∏ i, ‖v i‖ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 9 * ∏ i, ‖v i‖ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)) (by positivity)

private noncomputable def testBound (m : ℕ) : ℝ :=
  ∑ p ∈ (univ : Finset (Fin m)).sym 2, ((p : Multiset (Fin m)).countPerms : ℝ) * 9 ^ m

private theorem testBound_nonneg (m : ℕ) : 0 ≤ testBound m := by
  unfold testBound
  positivity

private theorem product_contDiff {m : ℕ} {a z : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) :
    ContDiff ℝ 2 (fun t : Space => ∏ i, q i (t + z i)) :=
  contDiff_prod fun i _ => (hq i).contDiff.comp (contDiff_id.add contDiff_const)

private theorem product_deriv_bound {m : ℕ} {a z : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) (t : Space) :
    ‖iteratedFDeriv ℝ 2 (fun t : Space => ∏ i, q i (t + z i)) t‖ ≤ testBound m := by
  classical
  refine (norm_iteratedFDeriv_prod_le (u := univ) (f := fun i t => q i (t + z i))
    (fun i _ => (hq i).contDiff.comp (contDiff_id.add contDiff_const))
    (n := 2) (x := t) (by norm_num)).trans ?_
  unfold testBound
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∏ _i : Fin m, (9 : ℝ) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [iteratedFDeriv_comp_add_right]
      exact unitTest_deriv_opNorm (hq i)
        ((Multiset.count_le_card i (p : Multiset (Fin m))).trans_eq p.card_coe)
    _ = _ := by simp

private theorem product_abs_le {m : ℕ} {a z : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) (t : Space) :
    ‖∏ i, q i (t + z i)‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => unitTest_abs_le (hq i) _

private theorem product_zero {m : ℕ} {a z : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) (i : Fin m) (t : Space)
    (ht : 1 < ‖t - (a i - z i)‖) : ∏ j, q j (t + z j) = 0 := by
  refine prod_eq_zero (mem_univ i) ((hq i).eq_zero _ ?_)
  rwa [show t + z i - a i = t - (a i - z i) by abel]

/-- The continuum form is bounded by the volume of a unit ball. -/
theorem product_integral_le {m : ℕ} {a z : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) (i : Fin m) :
    ‖∫ t : Space, ∏ j, q j (t + z j)‖ ≤
      (volume : Measure Space).real (Metric.closedBall 0 1) := by
  have hz (t : Space) (ht : t ∉ Metric.closedBall (a i - z i) 1) :
      ∏ j, q j (t + z j) = 0 :=
    product_zero hq i t (by simpa [Metric.mem_closedBall, dist_eq_norm] using ht)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure Space)) (s := Metric.closedBall (a i - z i) 1)
    measure_closedBall_lt_top (C := 1) fun t _ => product_abs_le (z := z) hq t
  rw [one_mul, Measure.real, Measure.addHaar_closedBall_center] at h
  exact h

/-- Uniform midpoint constant for a product of a fixed number of unit tests. -/
theorem exists_product_midpoint (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {a z : Fin m → Space}
        {q : Fin m → Space → ℝ}, (∀ i, IsUnitTest (a i) (q i)) → (i : Fin m) →
      ‖R ^ (-3 : ℝ) * ∑' x : Site, ∏ j, q j (scaledSite R x + z j) -
        ∫ t : Space, ∏ j, q j (t + z j)‖ ≤ C * R ^ (-2 : ℝ) := by
  refine ⟨4 * testBound m * (volume : Measure Space).real (Metric.closedBall 0 5),
    mul_nonneg (mul_nonneg (by norm_num) (testBound_nonneg m)) ENNReal.toReal_nonneg, ?_⟩
  intro R hR a z q hq i
  exact midpoint_bound hR (a i - z i) (product_contDiff hq)
    (product_zero hq i) (testBound_nonneg m) (product_deriv_bound hq)

end Phi44Eps.Proofs.ZeroSourceForm
