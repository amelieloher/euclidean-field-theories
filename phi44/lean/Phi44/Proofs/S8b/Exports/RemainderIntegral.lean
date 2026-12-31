module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S8b.Exports.EnvelopeIntegral

/-!
# The wave contraction of the expected remainder Hessian

The error term in the curvature identity of Proposition 8.22,
paper line 2635.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ComplexConjugate ContDiff

private theorem exports_env_pair_row {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    (x : TorusSite N) : (∑ y, env r 1 ![x, y]) ≤ (coerciveExpMass r) ^ 2 := by
  let W (z u : TorusSite N) := Real.exp (-r * torusDist z u)
  have he (y : TorusSite N) : env r 1 ![x, y] = ∑ z, W z x * W z y := by
    simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, W, mul_add, Real.exp_add]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ z, W z x * coerciveExpMass r := Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (coercive_sum_exp r hr z) (Real.exp_nonneg _)
    _ = (∑ z, W x z) * coerciveExpMass r := by
      simp only [W, coercive_dist_comm x, Finset.sum_mul]
    _ ≤ (coerciveExpMass r) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (coercive_sum_exp r hr x) (coerciveExpMass_pos hr).le

/-- The normalized wave coefficients and row summability remove the volume
factor in the expected Hessian error. -/
public theorem exports_remainder_wave_integral {N : ℕ} [NeZero N] {r A B : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    (hsite : ∀ x : TorusSite N, MemLp (fun φ => Real.exp |φ x|) 2 μ)
    (hmean : ∀ x : TorusSite N, (∫ φ, Real.exp |φ x| ∂μ) ≤ A)
    {R : TorusField N → ℝ} (hR : ContDiff ℝ 2 R) (h₂ : DerivBound r 2 R B)
    (j : TorusSite N) :
    (∀ x y, Integrable (fun φ => hessian R φ x y) μ) ∧
    (∫ φ, ‖∑ x, ∑ y, conj (waveCoeff j x) * (hessian R φ x y : ℂ) * waveCoeff j y‖ ∂μ)
      ≤ B * A * (coerciveExpMass r) ^ 3 := by
  let w := waveCoeff j
  let E (x y : TorusSite N) (φ : TorusField N) := envGrowth r 1 ![x, y] φ
  have hE (x y : TorusSite N) : Integrable (E x y) μ ∧
      (∫ φ, E x y φ ∂μ) ≤ A * coerciveExpMass r * env r 1 ![x, y] := by
    obtain ⟨hl, hm⟩ := exports_envGrowth_integral hr hsite hmean hA ![x, y]
    exact ⟨hl.integrable (by norm_num), hm⟩
  have hI (x y : TorusSite N) : Integrable (fun φ => hessian R φ x y) μ := by
    have hc : Continuous (fun φ => hessian R φ x y) := by
      change Continuous (fun φ => iteratedFDeriv ℝ 2 R φ (fun i => Pi.single (![x, y] i) 1))
      have hc := hR.continuous_iteratedFDeriv (m := 2) le_rfl
      fun_prop
    refine ((hE x y).1.const_mul B).mono' hc.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    exact h₂ φ ![x, y]
  refine ⟨hI, ?_⟩
  let a := ((N : ℝ) ^ 4)⁻¹
  have ha : 0 ≤ a := by positivity
  have hW (x y : TorusSite N) (φ : TorusField N) :
      ‖conj (w x) * (hessian R φ x y : ℂ) * w y‖ = a * |hessian R φ x y| := by
    simp only [w, waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, a, pow_succ]
    ring
  have hpoint (φ : TorusField N) :
      ‖∑ x, ∑ y, conj (w x) * (hessian R φ x y : ℂ) * w y‖ ≤
        (a * B) * ∑ x, ∑ y, E x y φ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => norm_sum_le _ _).trans ?_)
    simp_rw [hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₂ φ ![x, y]) ha
  have hterm (x y : TorusSite N) :
      Integrable (fun φ => conj (w x) * (hessian R φ x y : ℂ) * w y) μ :=
    (((hI x y).ofReal).const_mul _).mul_const _
  have hbound :
      (∫ φ, (a * B) * ∑ x, ∑ y, E x y φ ∂μ) ≤ B * A * (coerciveExpMass r) ^ 3 := by
    rw [integral_const_mul,
      integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => (hE x y).1)]
    simp_rw [integral_finsetSum _ (fun y _ => (hE _ y).1)]
    calc
      _ ≤ (a * B) * ∑ x : TorusSite N, (A * coerciveExpMass r) * (coerciveExpMass r) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hB)
        refine Finset.sum_le_sum fun x _ => ?_
        calc
          _ ≤ ∑ y, A * coerciveExpMass r * env r 1 ![x, y] :=
            Finset.sum_le_sum fun y _ => (hE x y).2
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (exports_env_pair_row hr x) (mul_nonneg hA (coerciveExpMass_pos hr).le)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite], Nat.cast_pow]
        have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
        dsimp only [a]
        field_simp
  exact (integral_mono (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    hterm x y).norm ((integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (hE x y).1).const_mul _) hpoint).trans hbound

end Phi44.Proofs
