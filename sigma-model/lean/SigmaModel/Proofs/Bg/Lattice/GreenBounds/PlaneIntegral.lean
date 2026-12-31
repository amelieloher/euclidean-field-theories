module

public import SigmaModel.Statements.Bg.Lattice.GreenEstimates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrability of the subtracted plane Green function

The plane integral in `GreenDifferenceBounds.Stmt` at L2578 has a numerator
that vanishes to second order at zero.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace SigmaModel.Bg.GreenBounds

theorem abs_le_pi_mul_sin_half {p : ℝ} (hp : |p| ≤ Real.pi) :
    |p| ≤ Real.pi * |Real.sin (p / 2)| := by
  have hhalf : |p / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin := Real.mul_le_sin (abs_nonneg (p / 2)) hhalf
  rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (hhalf.trans (by linarith [Real.pi_pos])),
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  calc
    |p| = Real.pi * (2 / Real.pi * (|p| / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsin Real.pi_pos.le

private theorem abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
  have h := Real.abs_sin_le_abs (x := t / 2)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [sq_abs] at hsq
  rw [show Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 by
    convert Real.cos_two_mul_eq_one_sub (t / 2) using 2; ring]
  rw [show 1 - 2 * Real.sin (t / 2) ^ 2 - 1 = -(2 * Real.sin (t / 2) ^ 2) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  nlinarith only [hsq]

private theorem momentum_sq_bound (x : Lattice) (p : Fin 2 → ℝ)
    (hp : ∀ i, |p i| ≤ Real.pi) :
    |Real.cos (∑ i, p i * (x i : ℝ)) - 1| ≤
      (Real.pi ^ 2 * ∑ i, (x i : ℝ) ^ 2) * latticeOmega p := by
  have h (i : Fin 2) : (p i * (x i : ℝ)) ^ 2 ≤
      (Real.pi ^ 2 * (x i : ℝ) ^ 2) * Real.sin (p i / 2) ^ 2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_le_pi_mul_sin_half (hp i)) 2
    simp only [mul_pow, sq_abs] at hs
    calc
      _ = p i ^ 2 * (x i : ℝ) ^ 2 := mul_pow _ _ _
      _ ≤ (Real.pi ^ 2 * Real.sin (p i / 2) ^ 2) * (x i : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (∑ i, p i * (x i : ℝ)) ^ 2 / 2 := abs_cos_sub_one_le _
    _ ≤ ∑ i, (p i * (x i : ℝ)) ^ 2 := by
      simp only [Fin.sum_univ_two]
      nlinarith only [sq_nonneg (p 0 * (x 0 : ℝ) - p 1 * (x 1 : ℝ))]
    _ ≤ ∑ i, (Real.pi ^ 2 * (x i : ℝ) ^ 2) * Real.sin (p i / 2) ^ 2 :=
      Finset.sum_le_sum fun i _ => h i
    _ ≤ _ := by
      have hc (i : Fin 2) : (x i : ℝ) ^ 2 ≤ ∑ j, (x j : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2)
          (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i)
      unfold latticeOmega
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ (Real.pi ^ 2 * ∑ j, (x j : ℝ) ^ 2) * Real.sin (p i / 2) ^ 2 := by
          gcongr
          exact hc i
        _ ≤ _ := by
          gcongr
          nlinarith only [sq_nonneg (Real.sin (p i / 2))]

/-- The subtraction of the zero value makes the plane integrand integrable. -/
theorem planeGreenIntegrand_integrable (x : Lattice) :
    IntegrableOn (planeGreenIntegrand x) unitMomentumCube := by
  let M : ℝ := Real.pi ^ 2 * ∑ i, (x i : ℝ) ^ 2
  have hM : IntegrableOn (fun _ : Fin 2 → ℝ => M) unitMomentumCube :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hmeas : Measurable (planeGreenIntegrand x) := by
    unfold planeGreenIntegrand latticeOmega
    fun_prop
  refine hM.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (by exact measurableSet_Icc)).2 (Filter.Eventually.of_forall ?_)
  intro u hu
  let p (i : Fin 2) := 2 * Real.pi * u i
  have hp (i : Fin 2) : |p i| ≤ Real.pi := by
    change (∀ i, -(1 : ℝ) / 2 ≤ u i) ∧ (∀ i, u i ≤ 1 / 2) at hu
    dsimp [p]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hi : |u i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1 i], hu.2 i⟩
    nlinarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * Real.pi by positivity)]
  have hn : 0 ≤ latticeOmega p := Finset.sum_nonneg fun _ _ => by positivity
  change |(Real.cos (∑ i, p i * (x i : ℝ)) - 1) / latticeOmega p| ≤ M
  by_cases hz : latticeOmega p = 0
  · rw [hz, div_zero, abs_zero]
    dsimp [M]
    positivity
  · rw [abs_div, abs_of_nonneg hn, div_le_iff₀ (lt_of_le_of_ne hn (Ne.symm hz))]
    exact momentum_sq_bound x p hp

private theorem greenDiff_integrable (f : Lattice → (Fin 2 → ℝ) → ℝ)
    (hf : ∀ x, IntegrableOn (f x) unitMomentumCube) (us : List (Fin 2 × Bool))
    (x : Lattice) :
    IntegrableOn (fun p => greenDiff us (fun y => f y p) x) unitMomentumCube := by
  induction us generalizing x with
  | nil => exact hf x
  | cons u us ih => exact (ih (x + signedStep u)).sub (ih x)

/-- A lattice difference can be taken under the integral of the subtracted function. -/
theorem planeGreen_diff_integral (us : List (Fin 2 × Bool)) (x : Lattice) :
    greenDiff us planeGreen x =
      ∫ u in unitMomentumCube, greenDiff us (fun y => planeGreenIntegrand y u) x := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    simp only [greenDiff, ih]
    exact (integral_sub (greenDiff_integrable planeGreenIntegrand planeGreenIntegrand_integrable
      us (x + signedStep u))
      (greenDiff_integrable planeGreenIntegrand planeGreenIntegrand_integrable us x)).symm

private theorem latticeWave_add (p : Fin 2 → ℂ) (x y : Lattice) :
    latticeWave p (x + y) = latticeWave p x * latticeWave p y := by
  simp only [latticeWave, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

private theorem wave_re (p : Fin 2 → ℝ) (x : Lattice) :
    (latticeWave (fun i => (p i : ℂ)) x).re =
      Real.cos (∑ i, p i * (x i : ℝ)) := by
  rw [latticeWave, mul_comm Complex.I]
  have h : ((↑(∑ i, p i * (x i : ℝ)) : ℂ)) =
      ∑ i, (p i : ℂ) * (x i : ℂ) := by push_cast; rfl
  rw [← h, Complex.exp_ofReal_mul_I_re]

/-- The Fourier multiplier of a sequence of signed differences of the Green function. -/
@[expose] noncomputable def differenceMultiplier (us : List (Fin 2 × Bool)) (p : Fin 2 → ℝ) : ℂ :=
  (us.map fun u => latticeWave (fun i => (p i : ℂ)) (signedStep u) - 1).prod /
    (latticeOmega p : ℂ)

private theorem differenceMultiplier_cons (u : Fin 2 × Bool)
    (us : List (Fin 2 × Bool)) (p : Fin 2 → ℝ) :
    differenceMultiplier (u :: us) p =
      (latticeWave (fun i => (p i : ℂ)) (signedStep u) - 1) *
        differenceMultiplier us p := by
  simp only [differenceMultiplier, List.map_cons, List.prod_cons, mul_div_assoc]

/-- The renormalizing constant disappears after the first difference. -/
theorem planeGreen_diff_integrand_eq (u : Fin 2 × Bool) (us : List (Fin 2 × Bool))
    (t : Fin 2 → ℝ) (x : Lattice) :
    let p : Fin 2 → ℝ := fun i => 2 * Real.pi * t i
    greenDiff (u :: us) (fun y => planeGreenIntegrand y t) x =
      (differenceMultiplier (u :: us) p * latticeWave (fun i => (p i : ℂ)) x).re := by
  intro p
  induction us generalizing u x with
  | nil =>
    simp only [greenDiff, planeGreenIntegrand]
    change ((Real.cos (∑ i, p i * ((x + signedStep u) i : ℝ)) - 1) / latticeOmega p) -
        ((Real.cos (∑ i, p i * (x i : ℝ)) - 1) / latticeOmega p) = _
    rw [← wave_re, ← wave_re, latticeWave_add, ← sub_div, sub_sub_sub_cancel_right,
      ← Complex.sub_re, ← Complex.div_ofReal_re]
    congr 1
    simp only [differenceMultiplier, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, div_mul_eq_mul_div, sub_mul, one_mul]
    rw [mul_comm]
  | cons v us ih =>
    change greenDiff (v :: us) (fun y => planeGreenIntegrand y t) (x + signedStep u) -
      greenDiff (v :: us) (fun y => planeGreenIntegrand y t) x = _
    rw [ih v (x + signedStep u), ih v x, latticeWave_add, ← Complex.sub_re]
    simp only [differenceMultiplier_cons]
    congr 1
    ring

end SigmaModel.Bg.GreenBounds
