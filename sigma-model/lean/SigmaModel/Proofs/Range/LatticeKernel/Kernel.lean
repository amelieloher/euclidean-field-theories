module

public import SigmaModel.Statements.Range.Bonds
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Finite spatial heat, P2:L6391–6397

The Poisson series of the cyclic nearest-neighbour average.
-/

public section

namespace SigmaModel

open scoped BigOperators
open ContinuousLinearMap

noncomputable section

namespace RelaxBondLatticeKernel

variable {R : ℕ} [NeZero R]

private def average : (Site R R → ℝ) →L[ℝ] (Site R R → ℝ) :=
  ContinuousLinearMap.pi fun x =>
    (1 / 4 : ℝ) • ∑ i : Fin 2,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => ℝ) (x + step R R i) +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => ℝ) (x - step R R i))

omit [NeZero R] in
private theorem average_apply (f : Site R R → ℝ) :
    average f = relaxBondAverage f := by
  funext x
  simp [average, relaxBondAverage, div_eq_mul_inv, mul_comm, mul_add]

omit [NeZero R] in
private theorem pow_apply (j : ℕ) (f : Site R R → ℝ) :
    (average ^ j : (Site R R → ℝ) →L[ℝ] _) f = (relaxBondAverage^[j]) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih,
      Function.iterate_succ_apply', average_apply]

private theorem exponential_sum (t : ℝ) (f : Site R R → ℝ) (x : Site R R) :
    HasSum (fun j : ℕ =>
      (4 * t) ^ j / (j.factorial : ℝ) * (relaxBondAverage^[j]) f x)
      (NormedSpace.exp ((4 * t) • average) f x) := by
  let ev : ((Site R R → ℝ) →L[ℝ] (Site R R → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj x).comp
      (ContinuousLinearMap.apply ℝ (Site R R → ℝ) f)
  have h := ev.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ)
    ((4 * t) • average : (Site R R → ℝ) →L[ℝ] _))
  have hav : (⇑(average (R := R))) = relaxBondAverage := funext average_apply
  simpa [ev, NormedSpace.expSeries_apply_eq, smul_pow, pow_apply, hav,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

private theorem heat_eq (t : ℝ) (f : Site R R → ℝ) (x : Site R R) :
    relaxBondHeat t f x = Real.exp (-4 * t) * NormedSpace.exp ((4 * t) • average) f x := by
  rw [relaxBondHeat, (exponential_sum t f x).tsum_eq]

private theorem heat_deriv (t : ℝ) (f : Site R R → ℝ) (x : Site R R) :
    HasDerivAt (fun s => relaxBondHeat s f x)
      (-4 * (relaxBondHeat t f x - relaxBondAverage (relaxBondHeat t f) x)) t := by
  have h := hasDerivAt_exp_smul_const' ((4 : ℝ) • average : (Site R R → ℝ) →L[ℝ] _) t
  have h' : HasDerivAt (fun s : ℝ => NormedSpace.exp ((4 * s) • average) f)
      ((4 : ℝ) • average (NormedSpace.exp ((4 * t) • average) f)) t := by
    have h₁ := h.clm_apply (hasDerivAt_const t f)
    simpa [smul_smul, mul_comm, mul_apply_eq_comp] using h₁
  have h₂ := ((hasDerivAt_id t).const_mul (-4)).exp
  have h₃ := h₂.smul h'
  have h₄ := (ContinuousLinearMap.proj (R := ℝ) x).hasFDerivAt.comp_hasDerivAt t h₃
  convert h₄ using 1
  · funext s
    simp [heat_eq]
  · simp only [ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      id, heat_eq]
    have heq : relaxBondHeat t f =
        Real.exp (-4 * t) • NormedSpace.exp ((4 * t) • average) f := by
      funext y
      simp [heat_eq]
    rw [← average_apply, heq, map_smul, Pi.smul_apply, smul_eq_mul]
    ring

private def delta (x : Site R R) : ℝ := if x = 0 then 1 else 0

omit [NeZero R] in
private theorem iterate_nonneg (j : ℕ) (f : Site R R → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ (relaxBondAverage^[j]) f x := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro x
    unfold relaxBondAverage
    exact div_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (ih _) (ih _)) (by norm_num)

private theorem sum_shift (f : Site R R → ℝ) (a : Site R R) :
    (∑ x, f (x + a)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight a) f

private theorem sum_average (f : Site R R → ℝ) :
    (∑ x, relaxBondAverage f x) = ∑ x, f x := by
  simp only [relaxBondAverage, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, sub_eq_add_neg, sum_shift, Fin.sum_univ_two]
  ring

private theorem sum_iterate (j : ℕ) (f : Site R R → ℝ) :
    (∑ x, (relaxBondAverage^[j]) f x) = ∑ x, f x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', sum_average, ih]

omit [NeZero R] in
private theorem heat_nonneg (t : ℝ) (ht : 0 ≤ t) (f : Site R R → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : Site R R) : 0 ≤ relaxBondHeat t f x := by
  unfold relaxBondHeat
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun j => ?_)
  exact mul_nonneg (by positivity) (iterate_nonneg j f hf x)

private theorem heat_mass (t : ℝ) (f : Site R R → ℝ) :
    (∑ x, relaxBondHeat t f x) = ∑ x, f x := by
  simp only [relaxBondHeat, ← Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (fun x _ => (exponential_sum t f x).summable)]
  simp only [← Finset.mul_sum, sum_iterate]
  rw [Summable.tsum_mul_right _ (Real.summable_pow_div_factorial (4 * t))]
  rw [(NormedSpace.expSeries_div_hasSum_exp (4 * t)).tsum_eq, ← Real.exp_eq_exp_ℝ,
    ← mul_assoc, ← Real.exp_add]
  simp

private theorem iterate_conv (j : ℕ) (f : Site R R → ℝ) (x : Site R R) :
    (relaxBondAverage^[j]) f x =
      ∑ y, (relaxBondAverage^[j]) (delta (R := R)) (x - y) * f y := by
  induction j generalizing x with
  | zero =>
    simp [delta, sub_eq_zero, eq_comm (a := x)]
  | succ j ih =>
    simp only [Function.iterate_succ_apply', relaxBondAverage, ih, Fin.sum_univ_two,
      ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    simp only [show x + step R R 0 - y = x - y + step R R 0 by abel,
      show x + step R R 1 - y = x - y + step R R 1 by abel,
      show x - step R R 0 - y = x - y - step R R 0 by abel,
      show x - step R R 1 - y = x - y - step R R 1 by abel]
    ring

private theorem heat_conv (t : ℝ) (f : Site R R → ℝ) (x : Site R R) :
    relaxBondHeat t f x = ∑ y, relaxBondHeat t (delta (R := R)) (x - y) * f y := by
  simp only [relaxBondHeat, iterate_conv (f := f), Finset.mul_sum, mul_assoc]
  rw [Summable.tsum_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Summable.tsum_mul_right _ (exponential_sum t delta (x - y)).summable]
    congr 2
    funext j
    ring
  · intro y _
    exact ((exponential_sum t delta (x - y)).summable.mul_right (f y)).congr (fun j => by ring)

private theorem heat_convolution (t : ℝ) (f : Site R R → ℝ) (x : Site R R) :
    relaxBondHeat t f x = ∑ y, relaxBondHeat t (delta (R := R)) y * f (x - y) := by
  rw [heat_conv]
  let e : Site R R ≃ Site R R :=
    { toFun := fun y => x - y
      invFun := fun y => x - y
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  simpa [e] using Equiv.sum_comp e (fun y => relaxBondHeat t delta y * f (x - y))

private theorem heat_l1 (t : ℝ) (ht : 0 ≤ t) (f : Site R R → ℝ) :
    (∑ x, |relaxBondHeat t f x|) ≤ ∑ x, |f x| := by
  have hn (y : Site R R) : 0 ≤ relaxBondHeat t delta y :=
    heat_nonneg t ht delta (fun y => by simp [delta]; split <;> norm_num) y
  calc
    _ = ∑ x, |∑ y, relaxBondHeat t delta y * f (x - y)| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [heat_convolution t f x]
    _ ≤ ∑ x, ∑ y, relaxBondHeat t delta y * |f (x - y)| := by
      apply Finset.sum_le_sum
      intro x _
      have h := Finset.abs_sum_le_sum_abs
        (fun y => relaxBondHeat t delta y * f (x - y)) Finset.univ
      have ha (y : Site R R) := abs_of_nonneg (hn y)
      simp_rw [abs_mul, ha] at h
      exact h
    _ = ∑ x, |f x| := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have h (y : Site R R) : (∑ x, |f (x - y)|) = ∑ x, |f x| := by
        simpa [sub_eq_add_neg] using sum_shift (fun x => |f x|) (-y)
      simp_rw [h]
      rw [← Finset.sum_mul, heat_mass]
      simp [delta]

private theorem heat_zero (f : Site R R → ℝ) (x : Site R R) :
    relaxBondHeat 0 f x = f x := by
  simp [heat_eq, NormedSpace.exp_zero]

end RelaxBondLatticeKernel

open RelaxBondLatticeKernel in
theorem RelaxBondLatticeKernel.proof : RelaxBondLatticeKernel.Stmt := by
  intro R _ _ t ht f
  refine ⟨fun x => (exponential_sum t f x).summable, ⟨?_, ?_, ?_⟩,
    heat_l1 t ht f, heat_zero f, fun x => (heat_deriv t f x).hasDerivWithinAt⟩
  · exact heat_nonneg t ht delta (fun x => by simp [delta]; split <;> norm_num)
  · change (∑ x, relaxBondHeat t delta x) = 1
    rw [heat_mass]
    simp [delta]
  · exact heat_convolution t f

end

end SigmaModel
