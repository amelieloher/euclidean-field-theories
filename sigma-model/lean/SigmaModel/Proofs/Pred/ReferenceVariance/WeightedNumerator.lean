module

public import SigmaModel.Proofs.Bg.Lattice.Green.Fourier
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Fourier pair numerator and its two bounds, P2:L5461. -/

public section

namespace SigmaModel.Pred

open Bg Bg.TorusGreenLemmas Bg.PathGeometry Finset

/-- The squared pair difference of a Fourier mode, divided by two. -/
@[expose] noncomputable def pairNumerator {R : ℕ} [NeZero R] (k x y : Site R R) : ℝ :=
  1 - (rectWave k (x-y)).re

theorem pairNumerator_nonneg {R : ℕ} [NeZero R] (k x y : Site R R) :
    0 ≤ pairNumerator k x y := by
  have h := Complex.re_le_norm (rectWave k (x-y))
  rw [wave_norm] at h
  exact sub_nonneg.mpr h

/-- A squared frequency bound in terms of the shortest lattice displacement. -/
theorem pairNumerator_le {R : ℕ} [NeZero R] (k x y : Site R R) :
    pairNumerator k x y ≤ (siteDist x y : ℝ)^2 / 2 * (∑ j, torusMomentum k j ^ 2) := by
  let z := centeredSite (x-y)
  let p := torusMomentum k
  have hz : reduceSite R R z = x-y := TorusGreenLemmas.reduce_centered _
  have hw : (rectWave k (x-y)).re = Real.cos (∑ j, p j * (z j : ℝ)) := by
    rw [← hz]
    change (rectWave k ((z 0 : ZMod R), (z 1 : ZMod R))).re = _
    rw [(TorusFourier.proof R R).1, latticeWave]
    rw [show (∑ j, (torusMomentum k j : ℂ) * (z j : ℂ)) =
        ((∑ j, p j * (z j : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hd : ∑ j, (z j : ℝ)^2 ≤ (siteDist x y : ℝ)^2 := by
    have he : (siteDist x y : ℝ) = |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
      rw [dist_comm x y, dist_centered]
      push_cast
      simp only [z, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [he, Fin.sum_univ_two]
    nlinarith only [sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ),
      mul_nonneg (abs_nonneg (z 0 : ℝ)) (abs_nonneg (z 1 : ℝ))]
  have hcs := sum_mul_sq_le_sq_mul_sq univ p (fun j => (z j : ℝ))
  have hsq := hcs.trans (mul_le_mul_of_nonneg_left hd (sum_nonneg fun _ _ => sq_nonneg _))
  have hc := Real.one_sub_sq_div_two_le_cos (x := ∑ j, p j * (z j : ℝ))
  unfold pairNumerator
  rw [hw]
  nlinarith only [hc, hsq]

/-- The mean of pair numerators for a probability vector is at most one. -/
theorem weighted_pairNumerator_le {R : ℕ} [NeZero R] (f : Site R R → ℝ)
    (hf : ∑ x, f x = 1) (k : Site R R) :
    (∑ x, ∑ y, f x * f y * pairNumerator k x y) ≤ 1 := by
  have hre (x y : Site R R) : (rectWave k (x-y)).re =
      (rectWave k x).re * (rectWave k y).re +
        (rectWave k x).im * (rectWave k y).im := by
    rw [wave_sub]
    simp [Complex.mul_re]
  have hprod (u v : Site R R → ℝ) :
      (∑ x, ∑ y, u x * v y) = (∑ x, u x) * ∑ y, v y := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have he (x y : Site R R) : f x * f y * pairNumerator k x y =
      f x * f y - (f x * (rectWave k x).re) * (f y * (rectWave k y).re) -
        (f x * (rectWave k x).im) * (f y * (rectWave k y).im) := by
    rw [pairNumerator, hre]
    ring
  simp only [he, sum_sub_distrib, hprod, hf]
  nlinarith only [sq_nonneg (∑ x, f x * (rectWave k x).re),
    sq_nonneg (∑ x, f x * (rectWave k x).im)]

/-- The mean pair numerator is quadratic at low frequency, with the support diameter. -/
theorem weighted_pairNumerator_small {R : ℕ} [NeZero R] (f : Site R R → ℝ)
    (hf : ∑ x, f x = 1) (hn : ∀ x, 0 ≤ f x) (D : ℝ)
    (hs : ∀ x y, f x ≠ 0 → f y ≠ 0 → (siteDist x y : ℝ) ≤ D) (k : Site R R) :
    (∑ x, ∑ y, f x * f y * pairNumerator k x y) ≤
      D^2 / 2 * (∑ j, torusMomentum k j ^ 2) := by
  let A := D^2 / 2 * (∑ j, torusMomentum k j ^ 2)
  calc
    _ ≤ ∑ x, ∑ y, f x * f y * A := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      by_cases hx : f x = 0
      · simp [hx]
      by_cases hy : f y = 0
      · simp [hy]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn x) (hn y))
      apply (pairNumerator_le k x y).trans
      dsimp [A]
      gcongr
      exact hs x y hx hy
    _ = _ := by
      calc
        _ = ∑ x, f x * (∑ y, f y) * A := by
          apply sum_congr rfl
          intro x _
          rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by rw [hf]; simp [← Finset.sum_mul, hf, A]

end SigmaModel.Pred
