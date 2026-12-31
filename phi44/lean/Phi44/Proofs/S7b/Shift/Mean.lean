module

public import Phi44.Statements.S7b.ConditionalLawBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Averaging the old difference at the conditional mean (paper line 1628). -/

public section

open MeasureTheory
open scoped Matrix
open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)}

/-- Both signs of the centered moment bound control the exponential of the absolute field. -/
theorem shift_absolute_exp_mean (zbar : TorusField N) (u : TorusSite N) {C : ℝ}
    (hplus : Integrable (fun z => Real.exp (z u - zbar u)) μ)
    (hminus : Integrable (fun z => Real.exp (-(z u - zbar u))) μ)
    (hplus_le : (∫ z, Real.exp (z u - zbar u) ∂μ) ≤ Real.exp C)
    (hminus_le : (∫ z, Real.exp (-(z u - zbar u)) ∂μ) ≤ Real.exp C) :
    Integrable (fun z => Real.exp |z u|) μ ∧
      (∫ z, Real.exp |z u| ∂μ) ≤ (2 * Real.exp C) * Real.exp |zbar u| := by
  let G := fun z : TorusField N => Real.exp |zbar u| *
    (Real.exp (z u - zbar u) + Real.exp (-(z u - zbar u)))
  have hi : Integrable G μ := (hplus.add hminus).const_mul _
  have hdom (z : TorusField N) : Real.exp |z u| ≤ G z := by
    calc
      _ ≤ Real.exp (|zbar u| + |z u - zbar u|) := by
        apply Real.exp_le_exp.mpr
        have h := abs_add_le (zbar u) (z u - zbar u)
        rwa [add_sub_cancel] at h
      _ = Real.exp |zbar u| * Real.exp |z u - zbar u| := Real.exp_add _ _
      _ ≤ G z := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rcases le_total 0 (z u - zbar u) with h | h
        · rw [abs_of_nonneg h]
          exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [abs_of_nonpos h]
          exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have he : Integrable (fun z : TorusField N => Real.exp |z u|) μ := by
    apply hi.mono' (Real.continuous_exp.comp (continuous_apply u).abs).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hdom z
  refine ⟨he, (integral_mono he hi hdom).trans ?_⟩
  rw [show (∫ z, G z ∂μ) = Real.exp |zbar u| *
      ((∫ z, Real.exp (z u - zbar u) ∂μ) + (∫ z, Real.exp (-(z u - zbar u)) ∂μ)) by
    unfold G
    rw [integral_const_mul, integral_add hplus hminus]]
  calc
    _ ≤ Real.exp |zbar u| * (Real.exp C + Real.exp C) :=
      mul_le_mul_of_nonneg_left (add_le_add hplus_le hminus_le) (Real.exp_nonneg _)
    _ = _ := by ring

/-- An integrable entry dominated by a variation envelope can be averaged
by replacing the growing factor with its bound at the mean field. -/
theorem shift_average_envelope {k : ℕ} {r B E : ℝ} (hB : 0 ≤ B)
    {w : TorusField N} (hw : ∀ u, 0 ≤ w u) (xs : Fin k → TorusSite N)
    (zbar : TorusField N) {F : TorusField N → ℝ} (hF : Integrable F μ)
    (hdom : ∀ z, |F z| ≤ B * envGrowth r w xs z)
    (he : ∀ u, Integrable (fun z => Real.exp |z u|) μ)
    (hmean : ∀ u, (∫ z, Real.exp |z u| ∂μ) ≤ E * Real.exp |zbar u|) :
    |∫ z, F z ∂μ| ≤ E * B * envGrowth r w xs zbar := by
  let a := fun u => w u * Real.exp (-r * ∑ i, torusDist u (xs i))
  let q := fun u v : TorusSite N => Real.exp (-r * torusDist u v)
  have henv (z : TorusField N) :
      envGrowth r w xs z = ∑ u, a u * ∑ v, q u v * Real.exp |z v| := by
    unfold envGrowth a q
    simp only [Real.exp_add]
  have hi (u : TorusSite N) : Integrable (fun z => ∑ v, q u v * Real.exp |z v|) μ :=
    integrable_finsetSum _ (fun v _ => (he v).const_mul _)
  have hi' : Integrable (fun z => B * envGrowth r w xs z) μ := by
    simp only [henv]
    exact (integrable_finsetSum _ fun u _ => (hi u).const_mul (a u)).const_mul B
  calc
    _ ≤ ∫ z, |F z| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ z, B * envGrowth r w xs z ∂μ := integral_mono hF.abs hi' hdom
    _ = B * ∑ u, a u * ∑ v, q u v * ∫ z, Real.exp |z v| ∂μ := by
      simp only [henv, integral_const_mul, integral_finsetSum _ (fun u _ => (hi u).const_mul (a u)),
        integral_finsetSum _ (fun v _ => (he v).const_mul (q _ v))]
    _ ≤ B * ∑ u, a u * ∑ v, q u v * (E * Real.exp |zbar v|) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmean v) (Real.exp_nonneg _))
        (mul_nonneg (hw u) (Real.exp_nonneg _))
    _ = _ := by
      rw [henv]
      simp only [mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- The contribution with two deterministic columns, with the column
contraction applied to the entrywise conditional mean (paper lines 1628–1630). -/
theorem shift_old_deterministic {N' : ℕ} [NeZero N']
    {r B E L : ℝ} (hB : 0 ≤ B) (hE : 0 < E)
    {w : TorusField N} (hw : ∀ u, 0 ≤ w u) (wbar : TorusField N')
    (zbar : TorusField N) (z' : TorusField N')
    (v : Matrix (TorusSite N) (TorusSite N') ℝ)
    (F : TorusField N → (Fin 2 → TorusSite N) → ℝ)
    (hF : ∀ xs, Integrable (fun z => F z xs) μ)
    (hdom : ∀ z xs, |F z xs| ≤ B * envGrowth r w xs z)
    (he : ∀ u, Integrable (fun z => Real.exp |z u|) μ)
    (hmean : ∀ u, (∫ z, Real.exp |z u| ∂μ) ≤ E * Real.exp |zbar u|)
    (hcontract : ∀ f : (Fin 2 → TorusSite N) → ℝ,
      (∀ xs, |f xs| ≤ envGrowth r w xs zbar) → ∀ y : Fin 2 → TorusSite N',
        |contract (fun _ => v) f y| ≤ L * envGrowth (4 * r) wbar y z')
    (y : Fin 2 → TorusSite N') :
    |∫ z, contract (fun _ => v) (F z) y ∂μ| ≤ E * B * L * envGrowth (4 * r) wbar y z' := by
  let G := fun xs => ∫ z, F z xs ∂μ
  have hint : (∫ z, contract (fun _ => v) (F z) y ∂μ) = contract (fun _ => v) G y := by
    unfold contract G
    rw [integral_finsetSum _ (fun xs _ => (hF xs).mul_const _)]
    exact sum_congr rfl fun xs _ => integral_mul_const _ _
  have hG (xs) : |G xs| ≤ E * B * envGrowth r w xs zbar :=
    shift_average_envelope hB hw xs zbar (hF xs) (fun z => hdom z xs) he hmean
  rw [hint]
  by_cases hb : B = 0
  · have hz (xs) : G xs = 0 := by
      have hh := hG xs
      simpa only [hb, mul_zero, zero_mul, abs_nonpos_iff] using hh
    simp only [hb, mul_zero, zero_mul, contract, hz, sum_const_zero, abs_zero, le_refl]
  · have hp : 0 < E * B := mul_pos hE (lt_of_le_of_ne hB (Ne.symm hb))
    let g : (Fin 2 → TorusSite N) → ℝ := fun xs => G xs / (E * B)
    have hg (xs) : |g xs| ≤ envGrowth r w xs zbar := by
      dsimp only [g]
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm]
      exact hG xs
    have hg' (xs) : G xs = (E * B) * g xs := by
      dsimp only [g]
      rw [mul_div_left_comm, div_self hp.ne', mul_one]
    have hcontr : contract (fun _ => v) G y = (E * B) * contract (fun _ => v) g y := by
      unfold contract
      rw [mul_sum]
      exact sum_congr rfl fun xs _ => by rw [← mul_assoc, ← hg']
    rw [hcontr, abs_mul, abs_of_pos hp, mul_assoc (E * B) L]
    exact mul_le_mul_of_nonneg_left (hcontract g hg y) hp.le

/-- The factor (b^{-ζ}) allows the exponent of the conditional mean to
be bounded by a weighted average of exponentials on the coarse torus. -/
theorem shift_exp_of_weighted_mean {ι : Type*} [Fintype ι]
    (q a : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i)
    {C β l : ℝ} (hM : 0 < ∑ i, q i) (hsmall : β * (∑ i, q i) ≤ l) :
    Real.exp (C + β * ∑ i, q i * a i) ≤
      Real.exp C * ((∑ i, q i * Real.exp (l * a i)) / ∑ i, q i) := by
  let M := ∑ i, q i
  have hn : ∀ i, 0 ≤ q i / M := fun i => div_nonneg (hq i) hM.le
  have hsum : ∑ i, q i / M = 1 := by rw [← sum_div, div_self hM.ne']
  have hj := convexOn_exp.map_sum_le (w := fun i => q i / M) (p := fun i => l * a i)
    (fun i _ => hn i) hsum (fun _ _ => Set.mem_univ _)
  have heq : ∑ i, (q i / M) • (l * a i) = (l / M) * ∑ i, q i * a i := by
    simp only [smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have heq' : ∑ i, (q i / M) • Real.exp (l * a i) =
      (∑ i, q i * Real.exp (l * a i)) / M := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [heq, heq'] at hj
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine (Real.exp_le_exp.mpr ?_).trans hj
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hM).mpr hsmall)
    (sum_nonneg fun i _ => mul_nonneg (hq i) (ha i))

end Phi44.Proofs
