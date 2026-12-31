module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.PlaneIntegral
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.Sampling

/-!
# The differentiated Green Fourier formula

At L2578 the Fourier multiplier of an increment contains one factor
for each signed coordinate step. On the torus the zero mode vanishes.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg.GreenBounds

private theorem wave_add_lattice (p : Fin 2 → ℂ) (x y : Lattice) :
    latticeWave p (x + y) = latticeWave p x * latticeWave p y := by
  simp only [latticeWave, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

theorem greenDiff_sub (us : List (Fin 2 × Bool)) (f g : Lattice → ℝ) (x : Lattice) :
    greenDiff us (fun y => f y - g y) x = greenDiff us f x - greenDiff us g x := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    simp only [greenDiff, ih]
    ring

private theorem greenDiff_mul_const (us : List (Fin 2 × Bool)) (f : Lattice → ℝ)
    (c : ℝ) (x : Lattice) :
    greenDiff us (fun y => c * f y) x = c * greenDiff us f x := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih => simp only [greenDiff, ih, mul_sub]

private theorem greenDiff_sum {ι : Type*} (us : List (Fin 2 × Bool)) (S : Finset ι)
    (f : ι → Lattice → ℝ) (x : Lattice) :
    greenDiff us (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, greenDiff us (f i) x := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih => simp only [greenDiff, ih, Finset.sum_sub_distrib]

private theorem greenDiff_wave (us : List (Fin 2 × Bool)) (p : Fin 2 → ℝ) (x : Lattice) :
    greenDiff us (fun y => (latticeWave (fun i => (p i : ℂ)) y /
      (latticeOmega p : ℂ)).re) x =
      (differenceMultiplier us p * latticeWave (fun i => (p i : ℂ)) x).re := by
  induction us generalizing x with
  | nil => simp [greenDiff, differenceMultiplier, div_eq_mul_inv, mul_comm]
  | cons u us ih =>
    simp only [greenDiff, ih, wave_add_lattice, ← Complex.sub_re,
      differenceMultiplier, List.map_cons, List.prod_cons, mul_div_assoc]
    congr 1
    ring

/-- The signed differences of a lifted torus Green row are sampled multipliers. -/
theorem torusGreen_diff_fourier (us : List (Fin 2 × Bool)) (s : ℕ) [NeZero s] (x : Lattice) :
    greenDiff us (fun y => torusGreen (reduceSite s s y)) x =
      ((((s : ℂ) * (s : ℂ))⁻¹) *
        ∑ k : Site s s, differenceMultiplier us (torusMomentum k) *
          latticeWave (fun i => (torusMomentum k i : ℂ)) x).re := by
  have hWave (k : Site s s) (y : Lattice) :
      rectWave k (reduceSite s s y) = latticeWave (fun i => (torusMomentum k i : ℂ)) y :=
    (TorusFourier.proof s s).1 k y
  have hzero : torusMomentum (0 : Site s s) = 0 := by
    ext i
    fin_cases i <;> simp [torusMomentum]
  have hzero' : latticeOmega (torusMomentum (0 : Site s s)) = 0 := by
    simp [hzero, latticeOmega]
  simp only [torusGreen, hWave, greenDiff_mul_const, greenDiff_sum]
  simp_rw [← Complex.div_ofReal_re, greenDiff_wave, ← Complex.re_sum]
  have hC : ((↑(((s : ℝ) * (s : ℝ))⁻¹) : ℂ)) = ((s : ℂ) * (s : ℂ))⁻¹ := by
    push_cast
    rfl
  rw [← hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 2
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Site s s))]
  simp [differenceMultiplier, hzero']

/-- The negative coefficient uses the positive exponential present in the Green integral. -/
theorem planeGreen_diff_fourier (u : Fin 2 × Bool) (us : List (Fin 2 × Bool)) (x : Lattice)
    (h : IntegrableOn
      (fun p => differenceMultiplier (u :: us) (fun i => 2 * Real.pi * p i) *
        latticeWave (fun i => ((2 * Real.pi * p i : ℝ) : ℂ)) x) unitMomentumCube) :
    greenDiff (u :: us) planeGreen x = (planeCoeff (differenceMultiplier (u :: us)) (-x)).re := by
  rw [planeGreen_diff_integral]
  simp_rw [planeGreen_diff_integrand_eq]
  unfold planeCoeff
  have hw (p : Fin 2 → ℝ) :
      latticeWave (fun i => -((2 * Real.pi * p i : ℝ) : ℂ)) (-x) =
        latticeWave (fun i => ((2 * Real.pi * p i : ℝ) : ℂ)) x := by
    simp only [latticeWave, Pi.neg_apply, Int.cast_neg, neg_mul_neg]
  simp_rw [hw]
  exact Complex.reCLM.integral_comp_comm h

end SigmaModel.Bg.GreenBounds
