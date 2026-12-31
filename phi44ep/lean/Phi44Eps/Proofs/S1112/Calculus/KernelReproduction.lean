module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S1112.Calculus.KernelBounds
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! Polynomial reproduction for the kernel of paper lines 4146–4157. -/

noncomputable section

open MeasureTheory Polynomial Polynomial.Chebyshev Real Set

namespace Phi44Eps.Proofs.KernelCalculus

private def cheb (j : ℕ) (x : ℝ) : ℝ := (T ℝ j).eval x

private def spectral (m : ℕ) (x : ℝ) : ℝ :=
  1 / π * (cheb 0 x + ∑ j ∈ Finset.Icc 1 m, (2 * cheb j 0) * cheb j x)

private lemma continuousCheb (j : ℕ) : Continuous (cheb j) :=
  (T ℝ j).continuous

private lemma continuousSpectral (m : ℕ) : Continuous (spectral m) := by
  unfold spectral
  exact continuous_const.mul ((continuousCheb 0).add
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuousCheb j)))

private lemma orthogonal (j k : ℕ) :
    (∫ x, cheb j x * cheb k x ∂measureT) =
      if j = k then (if j = 0 then π else π / 2) else 0 := by
  by_cases h : j = k
  · subst k
    by_cases hj : j = 0
    · subst j
      simpa only [ite_true, eq_self, cheb, Nat.cast_zero] using integral_eval_T_real_mul_self_measureT_zero
    · simpa only [ite_true, eq_self, ite_eq_right hj, cheb] using integral_T_real_mul_self_measureT_of_ne_zero hj
  · simpa only [ite_eq_right h, cheb] using integral_eval_T_real_mul_eval_T_real_measureT_of_ne h

private lemma spectralCheb {m k : ℕ} (hk : k ≤ m) :
    (∫ x, spectral m x * cheb k x ∂measureT) = cheb k 0 := by
  have hi (j : ℕ) : Integrable (fun x => cheb j x * cheb k x) measureT :=
    integrable_measureT ((continuousCheb j).mul (continuousCheb k)).continuousOn
  have he (x : ℝ) : spectral m x * cheb k x =
      (1 / π) * (cheb 0 x * cheb k x +
        ∑ j ∈ Finset.Icc 1 m, (2 * cheb j 0) * (cheb j x * cheb k x)) := by
    unfold spectral
    rw [mul_assoc, add_mul, Finset.sum_mul]
    simp_rw [mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_add (hi 0)
    (integrable_finsetSum _ (fun j _ => (hi j).const_mul _)), integral_finsetSum]
  · simp_rw [integral_const_mul, orthogonal]
    by_cases h : k = 0
    · subst k
      have hz : (∑ j ∈ Finset.Icc 1 m,
          (2 * cheb j 0) * (if j = 0 then (if j = 0 then π else π / 2) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simp only [ite_eq_right hj', mul_zero]
      rw [hz]
      simp [cheb, pi_ne_zero]
    · have h' : 0 ≠ k := Ne.symm h
      rw [ite_eq_right h', zero_add, Finset.sum_eq_single k]
      · simp only [ite_true, eq_self, ite_eq_right h]
        field_simp [pi_ne_zero]
      · intro j _ hj
        rw [ite_eq_right hj, mul_zero]
      · intro hh
        exact (hh (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h, hk⟩)).elim
  · exact fun j _ => (hi j).const_mul _

private def chebSequence : Polynomial.Sequence ℝ where
  elems' j := T ℝ j
  degree_eq' j := by simpa only [Int.natAbs_natCast] using degree_T ℝ (j : ℤ)

private lemma spectralPoly (m : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ m) :
    (∫ x, spectral m x * p.eval x ∂measureT) = p.eval 0 := by
  have hi (f : Polynomial ℝ) : Integrable (fun x => spectral m x * f.eval x) measureT :=
    integrable_measureT ((continuousSpectral m).mul f.continuous).continuousOn
  have hspan : p ∈ Submodule.span ℝ (chebSequence '' Iic m) := by
    rw [chebSequence.span_degreeLE (fun j _ =>
      isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (chebSequence.ne_zero j))), mem_degreeLE]
    exact degree_le_of_natDegree_le hp
  clear hp
  induction hspan using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    exact spectralCheb hj
  | zero => simp
  | add f g _ _ hf hg =>
    simp_rw [eval_add, mul_add]
    rw [integral_add (hi f) (hi g), hf, hg]
  | smul a f _ hf =>
    simp only [eval_smul, smul_eq_mul]
    simp_rw [mul_left_comm (spectral m _)]
    rw [integral_const_mul, hf]

private lemma chebArccos (j : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    cheb j x = cos (j * arccos x) := by
  simpa only [cheb, cos_arccos hl hu, Int.cast_natCast] using
    (T_real_cos (θ := arccos x) (n := (j : ℤ)))

private lemma polynomialWeightDegree (f : Polynomial ℝ) :
    (((1 - X ^ 2) ^ 3) * f).natDegree ≤ f.natDegree + 6 := by
  have h : ((1 : Polynomial ℝ) - X ^ 2).natDegree ≤ 2 := by
    exact natDegree_sub_le_of_le (m := 2) (n := 2) (by simp) (le_of_eq (natDegree_X_pow 2))
  have h' : (((1 : Polynomial ℝ) - X ^ 2) ^ 3).natDegree ≤ 6 := by
    rw [natDegree_pow]
    omega
  exact natDegree_mul_le.trans (by omega)

private lemma kernelReproduces (n : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ n) :
    ∫ t, Phi44Eps.reproducingKernel n t * f.eval t = f.eval 0 := by
  let p : Polynomial ℝ := (1 - X ^ 2) ^ 3 * f
  have hp : p.natDegree ≤ n + 6 := (polynomialWeightDegree f).trans (Nat.add_le_add_right hf _)
  have he := spectralPoly (n + 6) p hp
  rw [integral_measureT, intervalIntegral.integral_of_le (by norm_num)] at he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 1)]
  · refine (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_).trans (he.trans ?_)
    · have ht' : -1 < t ∧ t ≤ 1 := ht
      rcases ht'.2.eq_or_lt with rfl | hu
      · simp [Phi44Eps.reproducingKernel]
      · have ht₀ := abs_lt.mpr ⟨ht'.1, hu⟩
        have hz : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t]
        have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 hz
        have hw : (1 - t ^ 2) ^ (5 / 2 : ℝ) = (1 - t ^ 2) ^ 2 * √(1 - t ^ 2) := by
          rw [show (5 / 2 : ℝ) = 1 / 2 + (2 : ℕ) by norm_num,
            rpow_add_natCast hz.ne', ← sqrt_eq_rpow, mul_comm]
        unfold Phi44Eps.reproducingKernel spectral
        rw [ite_eq_left ht₀, hw]
        simp only [p, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
        rw [show cheb 0 t = 1 by simp [cheb], Finset.mul_sum]
        have hsum : (∑ j ∈ Finset.Icc 1 (n + 6), 2 * cheb j 0 * cheb j t) =
            ∑ j ∈ Finset.Icc 1 (n + 6), 2 * (cos (j * π / 2) * cos (j * arccos t)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [chebArccos j ht'.1.le hu.le, chebArccos j (by norm_num) (by norm_num),
            arccos_zero, mul_div_assoc, mul_assoc]
        rw [hsum, ← Finset.mul_sum, sqrt_inv]
        let d := 1 + 2 * ∑ j ∈ Finset.Icc 1 (n + 6), cos (j * π / 2) * cos (j * arccos t)
        change ((1 - t ^ 2) ^ 2 * √(1 - t ^ 2) / π * d) * f.eval t =
          (1 / π * d * ((1 - t ^ 2) ^ 3 * f.eval t)) * (√(1 - t ^ 2))⁻¹
        apply (mul_left_inj' hs.ne').mp
        calc
          _ = ((1 - t ^ 2) ^ 2 / π * d * f.eval t) * (√(1 - t ^ 2)) ^ 2 := by ring
          _ = _ := by rw [sq_sqrt hz.le]; field_simp
    · simp [p]
  · intro t ht
    rw [Phi44Eps.reproducingKernel_eq_zero, zero_mul]
    by_contra! h
    exact ht ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

end Phi44Eps.Proofs.KernelCalculus

namespace Phi44Eps.Proofs

public theorem reproducingKernel : Phi44Eps.ReproducingKernel.Stmt := by
  obtain ⟨C, hC⟩ := KernelCalculus.kernelDifferentiabilityAndBounds
  refine ⟨C, fun n hn => ⟨(hC n hn).1, (hC n hn).2, ?_⟩⟩
  exact KernelCalculus.kernelReproduces n

end Phi44Eps.Proofs
