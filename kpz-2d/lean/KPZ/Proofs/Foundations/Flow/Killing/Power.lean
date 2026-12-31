module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Scalar power tests for interpolation

The powers of the positive mass corresponding to the exponential weights
in the proof of Lemma 5.8.
-/

open Filter Set
open scoped Topology

namespace KPZ.Foundations.Killing

private noncomputable def evalOne : (Fin 1 → ℝ) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := LinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)
  norm_map' x := le_antisymm (norm_le_pi_norm x _) ((pi_norm_le_iff_of_nonneg
    (norm_nonneg (x default))).2 fun i => by rw [Subsingleton.elim i default])

private theorem iteratedDeriv_rpow_pos (p : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun z : ℝ => z ^ p) x =
      (∏ i ∈ Finset.range j, (p - i)) * x ^ (p - j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (fun z : ℝ => z ^ p) =ᶠ[𝓝 x]
        fun z => (∏ i ∈ Finset.range j, (p - i)) * z ^ (p - j) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [he.deriv_eq]
    rw [((Real.hasDerivAt_rpow_const (p := p - j) (Or.inl hx.ne')).const_mul _).deriv,
      Finset.prod_range_succ, Nat.cast_succ, ← sub_sub, mul_assoc]

private theorem rpow_growth {x : ℝ} (hx : 0 < x) (q : ℝ) (N : ℕ) (hN : |q| ≤ N) :
    x ^ q ≤ (1 + (x + x⁻¹)) ^ N := by
  let B := 1 + (x + x⁻¹)
  have hB : 1 ≤ B := le_add_of_nonneg_right (add_nonneg hx.le (inv_nonneg.mpr hx.le))
  have hBx : x ≤ B := by dsimp only [B]; linarith only [inv_nonneg.mpr hx.le]
  have hBi : x⁻¹ ≤ B := by dsimp only [B]; linarith only [hx.le]
  rw [← Real.rpow_natCast]
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.rpow_le_rpow hx.le hBx hq).trans
      (Real.rpow_le_rpow_of_exponent_le hB ((le_abs_self q).trans hN))
  · rw [show q = -(-q) by ring, Real.rpow_neg_eq_inv_rpow]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hBi (neg_nonneg.mpr hq.le)).trans
      (Real.rpow_le_rpow_of_exponent_le hB ((neg_le_abs q).trans hN))

public theorem power_admissible (p : ℝ) :
    ContDiffOn ℝ 3 (fun m : Fin 1 → ℝ => m 0 ^ p) {m | ∀ a, 0 < m a} ∧
      ∃ (C : ℝ) (N : ℕ), ∀ j ≤ 3, ∀ m : Fin 1 → ℝ, (∀ a, 0 < m a) →
        ‖iteratedFDeriv ℝ j (fun m : Fin 1 → ℝ => m 0 ^ p) m‖ ≤
          C * (1 + ∑ a, (m a + (m a)⁻¹)) ^ N := by
  let g (x : ℝ) := x ^ p
  let e := evalOne
  have he (m : Fin 1 → ℝ) : e m = m 0 := rfl
  constructor
  · intro m hm
    change ContDiffWithinAt ℝ 3 (g ∘ e) _ m
    exact ((Real.contDiffAt_rpow_const_of_ne (p := p) (ne_of_gt (hm 0))).comp m
      e.toContinuousLinearEquiv.contDiff.contDiffAt).contDiffWithinAt
  obtain ⟨N, hN⟩ := exists_nat_ge (|p| + 3)
  let c (j : ℕ) := |∏ i ∈ Finset.range j, (p - i)|
  refine ⟨∑ j ∈ Finset.range 4, c j, N, ?_⟩
  intro j hj m hm
  change ‖iteratedFDeriv ℝ j (g ∘ e) m‖ ≤ _
  rw [e.norm_iteratedFDeriv_comp_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv, he,
    iteratedDeriv_rpow_pos p j (hm 0), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (hm 0).le _), Fin.sum_univ_one]
  have hc : c j ≤ ∑ i ∈ Finset.range 4, c i :=
    Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  have hq : |p - (j : ℝ)| ≤ N := by
    refine (abs_sub _ _).trans ?_
    have hJ : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
    rw [hJ]
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    linarith only [hj', hN]
  exact mul_le_mul hc (rpow_growth (hm 0) _ _ hq) (Real.rpow_nonneg (hm 0).le _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem power_iterated_apply (p : ℝ) (j : ℕ) {m : Fin 1 → ℝ} (hm : 0 < m 0)
    (w : Fin j → Fin 1 → ℝ) :
    iteratedFDeriv ℝ j (fun m : Fin 1 → ℝ => m 0 ^ p) m w =
      ((∏ i ∈ Finset.range j, (p - i)) * m 0 ^ (p - j)) * ∏ i, w i 0 := by
  let g (x : ℝ) := x ^ p
  let e := evalOne.toContinuousLinearEquiv
  have he (m' : Fin 1 → ℝ) : e m' = m' 0 := rfl
  have hc := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ
    (x := m) (mem_univ (e m)) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hc
  change iteratedFDeriv ℝ j (g ∘ e) m w = _
  rw [hc, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ j g (e m) (fun i => e (w i)) = _
  simp only [he]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedDeriv_rpow_pos p j hm, smul_eq_mul, mul_comm]

public theorem power_fderiv (p : ℝ) {m : Fin 1 → ℝ} (hm : 0 < m 0) :
    fderiv ℝ (fun m : Fin 1 → ℝ => m 0 ^ p) m (Pi.single 0 1) = p * m 0 ^ (p - 1) := by
  have h := power_iterated_apply p 1 hm (fun _ => Pi.single 0 1)
  simpa only [iteratedFDeriv_one_apply, Finset.prod_range_one, Nat.cast_zero, sub_zero,
    Nat.cast_one, Fin.prod_univ_one, Pi.single_eq_same, mul_one] using h

public theorem power_fderiv_two (p : ℝ) {m : Fin 1 → ℝ} (hm : 0 < m 0) :
    iteratedFDeriv ℝ 2 (fun m : Fin 1 → ℝ => m 0 ^ p) m ![Pi.single 0 1, Pi.single 0 1] =
      p * (p - 1) * m 0 ^ (p - 2) := by
  have h := power_iterated_apply p 2 hm (fun _ => Pi.single 0 1)
  have he : (![Pi.single 0 1, Pi.single 0 1] : Fin 2 → Fin 1 → ℝ) =
      fun _ => Pi.single 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, one_mul, Pi.single_eq_same, Finset.prod_const_one,
    mul_one] using h

end KPZ.Foundations.Killing
