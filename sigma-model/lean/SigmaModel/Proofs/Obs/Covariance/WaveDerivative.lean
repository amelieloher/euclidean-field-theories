module

public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Derivatives of absolutely summable Fourier series on real lines, for affine reproduction
at L867. -/

public section

namespace SigmaModel.ObsPrediction

open FreeStep

/-- The momentum line in a real direction. -/
@[expose] def lineMomentum (v : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℂ :=
  realMomentum (fun i => t * v i)

/-- The real dot product of the momentum direction and a lattice point. -/
@[expose] def momentumDot (v : Fin 2 → ℝ) (x : Lattice) : ℝ :=
  ∑ i, v i * (x i : ℝ)

theorem lineMomentum_zero (v : Fin 2 → ℝ) : lineMomentum v 0 = 0 := by
  funext i
  simp [lineMomentum, realMomentum]

theorem wave_line (v : Fin 2 → ℝ) (x : Lattice) (t : ℝ) :
    Bg.latticeWave (lineMomentum v t) x =
      Complex.exp (Complex.I * (t : ℂ) * (momentumDot v x : ℂ)) := by
  unfold lineMomentum realMomentum Bg.latticeWave momentumDot
  push_cast
  rw [Finset.mul_sum]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem wave_line_hasDerivAt (v : Fin 2 → ℝ) (x : Lattice) (t : ℝ) :
    HasDerivAt (fun t => Bg.latticeWave (lineMomentum v t) x)
      (Bg.latticeWave (lineMomentum v t) x * (Complex.I * (momentumDot v x : ℂ))) t := by
  simp_rw [wave_line]
  have h := ((hasDerivAt_id (t : ℂ)).const_mul Complex.I).mul_const (momentumDot v x : ℂ)
  simpa only [id_eq, mul_one] using h.cexp.comp_ofReal

/-- Exponentially weighted absolute summability implies summability of a first moment. -/
theorem momentumDot_summable {a : ℝ} (ha : 0 < a) {k : Lattice → ℝ}
    (hs : Summable (fun x => Real.exp (a * latticeSize x) * |k x|)) (v : Fin 2 → ℝ) :
    Summable (fun x => |k x * momentumDot v x|) := by
  refine (hs.mul_left (‖v‖ / a)).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  have hd : |momentumDot v x| ≤ ‖v‖ * latticeSize x := by
    unfold momentumDot latticeSize
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (abs_nonneg _)
  have hn : latticeSize x ≤ 1 / a * Real.exp (a * latticeSize x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [Real.add_one_le_exp (a * latticeSize x)]
  rw [abs_mul]
  calc
    _ ≤ |k x| * (‖v‖ * latticeSize x) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ ≤ |k x| * (‖v‖ * (1 / a * Real.exp (a * latticeSize x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/-- Differentiation of an absolutely summable Fourier series with an absolute first moment
at zero momentum along a real line. -/
theorem waveSymbol_line_hasDerivAt {k : Lattice → ℝ}
    (hs : Summable (fun x => |k x|)) (v : Fin 2 → ℝ)
    (hm : Summable (fun x => |k x * momentumDot v x|)) :
    HasDerivAt (fun t => waveSymbol k (lineMomentum v t))
      (Complex.I * ((∑' x, k x * momentumDot v x : ℝ) : ℂ)) 0 := by
  let f (x : Lattice) (t : ℝ) := (k x : ℂ) * Bg.latticeWave (lineMomentum v t) x
  let f' (x : Lattice) (t : ℝ) := (k x : ℂ) *
    (Bg.latticeWave (lineMomentum v t) x * (Complex.I * (momentumDot v x : ℂ)))
  have hderiv (x : Lattice) (t : ℝ) : HasDerivAt (f x) (f' x t) t :=
    (wave_line_hasDerivAt v x t).const_mul _
  have hnorm (x : Lattice) (t : ℝ) : ‖f' x t‖ ≤ |k x * momentumDot v x| := by
    simp only [f', norm_mul, Complex.norm_real, Real.norm_eq_abs, lineMomentum, wave_real_norm,
      Complex.norm_I, one_mul, abs_mul, le_refl]
  have hf0 : Summable (fun x => f x 0) := by
    apply Summable.of_norm
    simpa only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, lineMomentum, wave_real_norm,
      mul_one] using hs
  have h := hasDerivAt_tsum hm hderiv hnorm hf0 (0 : ℝ)
  have he : (∑' x, f' x 0) = Complex.I * ((∑' x, k x * momentumDot v x : ℝ) : ℂ) := by
    simp only [f', lineMomentum_zero, Bg.latticeWave, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro x
    push_cast
    ring
  rw [he] at h
  exact h

end SigmaModel.ObsPrediction
