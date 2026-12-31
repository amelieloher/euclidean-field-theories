module

public import Phi44.Defs.S7.Capacity
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Phi44.Proofs.S7.Capacity.Weighted
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuation of the perturbation symbol

The entrywise error in the hypotheses of Proposition 7.7 yields the
uniform strip bound used in paper line 1062.
-/

open Matrix Finset Complex
open scoped Matrix

namespace Phi44.Proofs

@[expose] public noncomputable def capacityShortWave {N : ℕ} [NeZero N] (q : Fin 4 → ℂ) (z : TorusSite N) : ℂ :=
  exp ((∑ k, q k * ((z k).valMinAbs : ℤ)) * I)

/-- Fourier polynomial of the perturbation using shortest displacements. -/
@[expose] public noncomputable def capacityPerturbationSymbol {N : ℕ} [NeZero N]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (q : Fin 4 → ℂ) : ℂ :=
  ∑ z, (F 0 z : ℂ) * capacityShortWave q z

/-- The finite Fourier polynomial can be used on complex momenta. -/
public theorem capacityPerturbationSymbol_differentiable {N : ℕ} [NeZero N]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) : Differentiable ℂ (capacityPerturbationSymbol F) := by
  unfold capacityPerturbationSymbol capacityShortWave
  fun_prop

private theorem shortWave_grid {N : ℕ} [NeZero N] (j z : TorusSite N) :
    capacityShortWave (fun k => (torusMomentum j k : ℂ)) z =
      ∏ k, ZMod.stdAddChar (j k * z k) := by
  rw [capacityShortWave, Finset.sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun k _ => ?_
  have hcast : ((((j k).val : ℤ) * (z k).valMinAbs : ℤ) : ZMod N) = j k * z k := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
  rw [← hcast, ZMod.stdAddChar_coe]
  simp only [torusMomentum]
  push_cast
  ring_nf

/-- On the real Fourier grid the continuation gives the finite Fourier sum
of the perturbation row. -/
public theorem capacityPerturbationSymbol_grid {N : ℕ} [NeZero N]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (j : TorusSite N) :
    capacityPerturbationSymbol F (fun k => (torusMomentum j k : ℂ)) =
      ∑ z, (F 0 z : ℂ) * ∏ k, ZMod.stdAddChar (j k * z k) := by
  simp only [capacityPerturbationSymbol, shortWave_grid]

private theorem abs_lift_le_dist {N : ℕ} [NeZero N] (z : TorusSite N) (k : Fin 4) :
    |((z k).valMinAbs : ℝ)| ≤ torusDist z 0 := by
  have he : |((z k).valMinAbs : ℝ)| = (cdist (z k) 0 : ℝ) := by
    rw [capacity_cdist_valMinAbs, sub_zero, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [he, torusDist]
  refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
  exact single_le_sum (f := fun c => (cdist (z c) ((0 : TorusSite N) c) : ℝ) ^ 2)
    (fun c _ => sq_nonneg _) (mem_univ k)

private theorem shortWave_norm_le {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    {q : Fin 4 → ℂ} (hq : ∀ k, |(q k).im| ≤ r / 8) (z : TorusSite N) :
    ‖capacityShortWave q z‖ ≤ Real.exp (r / 2 * torusDist z 0) := by
  rw [capacityShortWave, Complex.norm_exp, Real.exp_le_exp]
  simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub]
  change -(imAddGroupHom (∑ k, q k * ((z k).valMinAbs : ℤ))) ≤ _
  simp only [map_sum, ← sum_neg_distrib]
  calc
    _ ≤ ∑ _k : Fin 4, (r / 8) * torusDist z 0 := by
      apply sum_le_sum
      intro k _
      change -(q k * ((z k).valMinAbs : ℤ)).im ≤ _
      simp only [mul_im, intCast_re, intCast_im, mul_zero, zero_add]
      calc
        _ ≤ |(q k).im * ((z k).valMinAbs : ℝ)| := neg_le_abs _
        _ = |(q k).im| * |((z k).valMinAbs : ℝ)| := abs_mul _ _
        _ ≤ _ := mul_le_mul (hq k) (abs_lift_le_dist z k) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- The perturbation symbol is (O_r(epsilon)) on a strip of width (r/8),
with a constant independent of the side of the torus. -/
public theorem capacityPerturbationSymbol_le {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (F : Matrix (TorusSite N) (TorusSite N) ℝ)
      (ε : ℝ), 0 ≤ ε →
      (∀ z, |F 0 z| ≤ ε * env r 1 ![(0 : TorusSite N), z]) →
      ∀ q : Fin 4 → ℂ, (∀ k, |(q k).im| ≤ r / 8) →
        ‖capacityPerturbationSymbol F q‖ ≤ C * ε := by
  obtain ⟨K, hK₀, hK⟩ := capacity_exp_mass (half_pos hr)
  refine ⟨K ^ 2, by positivity, ?_⟩
  intro N _ F ε hε hF q hq
  let e (x y : TorusSite N) := Real.exp (-(r / 2) * torusDist x y)
  have hsym (x y : TorusSite N) : torusDist x y = torusDist y x := by
    simp only [torusDist, cdist, min_comm]
  have he (z x : TorusSite N) :
      Real.exp (-r * (torusDist x 0 + torusDist x z)) *
          Real.exp (r / 2 * torusDist z 0) ≤ e x 0 * e x z := by
    have h : torusDist z 0 ≤ torusDist x z + torusDist x 0 := by
      simpa only [hsym z x] using capacity_dist_triangle z x 0
    simp only [e, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h (half_pos hr).le]
  have hrow (x : TorusSite N) : ∑ z, e x z ≤ K := hK N x
  have hcol : ∑ x, e x 0 ≤ K := by
    simpa only [e, hsym 0] using hrow 0
  calc
    _ ≤ ∑ z, |F 0 z| * ‖capacityShortWave q z‖ := by
      unfold capacityPerturbationSymbol
      simpa only [norm_mul, norm_real, Real.norm_eq_abs] using
        norm_sum_le univ (fun z => (F 0 z : ℂ) * capacityShortWave q z)
    _ ≤ ∑ z, ε * ∑ x, e x 0 * e x z := by
      apply sum_le_sum
      intro z _
      calc
        _ ≤ (ε * env r 1 ![(0 : TorusSite N), z]) * Real.exp (r / 2 * torusDist z 0) :=
          mul_le_mul (hF z) (shortWave_norm_le hr hq z) (norm_nonneg _)
            (mul_nonneg hε (sum_nonneg fun x _ => by simp only [Pi.one_apply]; positivity))
        _ ≤ _ := by
          simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc, sum_mul]
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => he z x) hε
    _ = ε * ∑ x, e x 0 * ∑ z, e x z := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ K ^ 2 * ε := by
      have hh : (∑ x, e x 0 * ∑ z, e x z) ≤ K * K := calc
        _ ≤ ∑ x, e x 0 * K := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hrow x) (Real.exp_pos _).le
        _ ≤ K * K := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcol hK₀.le
      exact (mul_le_mul_of_nonneg_left hh hε).trans_eq (by ring)

end Phi44.Proofs
