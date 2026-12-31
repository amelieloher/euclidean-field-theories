module

public import SigmaModel.Statements.Bg.Lattice.TorusGreen
public import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier and difference identities for the torus Green function

Common lemmas for `TorusGreen`, `TorusGreenSquares`, `TorusGreenDoubling` and
`TorusGreenDiagonal`, at L2513, L2553–L2558 and L2578–L2584.
-/

public section

open scoped BigOperators Matrix
open Finset

namespace SigmaModel.Bg.TorusGreenLemmas

variable {t w : ℕ} [NeZero t] [NeZero w]

theorem site_card : (Fintype.card (Site t w) : ℝ) = (t : ℝ) * w := by
  simp [ZMod.card]

omit [NeZero t] [NeZero w] in
theorem reduce_centered (x : Site t w) : reduceSite t w (centeredSite x) = x := by
  exact Prod.ext (by simp [reduceSite, centeredSite]) (by simp [reduceSite, centeredSite])

omit [NeZero t] [NeZero w] in
theorem reduce_step (i : Fin 2) : reduceSite t w (latticeStep i) = step t w i := by
  fin_cases i <;> simp [reduceSite, latticeStep, step]

omit [NeZero t] [NeZero w] in
theorem reduce_signed (i : Fin 2) (b : Bool) :
    reduceSite t w (signedStep (i, b)) = if b then step t w i else -step t w i := by
  cases b <;> simp [signedStep, reduce_step]

theorem gradient_apply (f : Site t w → ℝ) (e : Site t w × Fin 2) :
    (siteGradient t w *ᵥ f) e = f (e.1 + step t w e.2) - f e.1 := by
  simp [Matrix.mulVec_apply, dotProduct, siteGradient, sub_mul, sum_sub_distrib, ite_mul]

theorem gradient_transpose_apply (f : Site t w × Fin 2 → ℝ) (x : Site t w) :
    ((siteGradient t w)ᵀ *ᵥ f) x = ∑ i, (f (x - step t w i, i) - f (x, i)) := by
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : Site t w,
    ((if x = y + step t w i then 1 else 0) - (if x = y then 1 else 0)) * f (y, i)) = _
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp_rw [eq_comm (a := x), ← eq_sub_iff_add_eq]
  simp

/-- The positive nearest-neighbour difference operator, over either real or complex scalars. -/
@[expose] def laplacian {R : Type*} [Ring R] (f : Site t w → R) (x : Site t w) : R :=
  ∑ i, (2 * f x - f (x + step t w i) - f (x - step t w i))

theorem laplacian_apply (f : Site t w → ℝ) (x : Site t w) :
    (((siteGradient t w)ᵀ * siteGradient t w) *ᵥ f) x = laplacian f x := by
  rw [← Matrix.mulVec_mulVec, gradient_transpose_apply, laplacian]
  apply sum_congr rfl
  intro i _
  simp only [gradient_apply, sub_add_cancel]
  ring

theorem wave_zero (k : Site t w) : rectWave k 0 = 1 := by
  simp [rectWave]

theorem zero_wave (x : Site t w) : rectWave 0 x = 1 := by
  simp [rectWave]

theorem wave_symm (k x : Site t w) : rectWave k x = rectWave x k := by
  simp only [rectWave, mul_comm k.1 x.1, mul_comm k.2 x.2]

theorem wave_add (k x y : Site t w) : rectWave k (x + y) = rectWave k x * rectWave k y := by
  simp only [rectWave, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ac_rfl

theorem wave_norm (k x : Site t w) : ‖rectWave k x‖ = 1 := by
  simp [rectWave, AddChar.norm_apply]

theorem wave_neg (k x : Site t w) : rectWave k (-x) = star (rectWave k x) := by
  have h := Complex.mul_conj' (rectWave k x)
  rw [wave_norm] at h
  have hx : rectWave k x ≠ 0 := by
    intro hzero
    simpa [hzero] using wave_norm k x
  apply mul_left_cancel₀ hx
  rw [← wave_add, add_neg_cancel, wave_zero]
  simpa using h.symm

theorem wave_sub (k x y : Site t w) :
    rectWave k (x - y) = rectWave k x * star (rectWave k y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

theorem wave_step (k : Site t w) (i : Fin 2) :
    rectWave k (step t w i) = Complex.exp (Complex.I * (torusMomentum k i : ℂ)) := by
  rw [← reduce_step]
  change rectWave k (((latticeStep i 0 : ℤ) : ZMod t), ((latticeStep i 1 : ℤ) : ZMod w)) = _
  rw [(TorusFourier.proof t w).1]
  fin_cases i <;> simp [latticeWave, latticeStep]

theorem wave_sum (k : Site t w) :
    (∑ x, rectWave k x) = if k = 0 then ((t : ℝ) * w : ℂ) else 0 := by
  simpa [zero_wave, eq_comm (a := (0 : Site t w))] using (TorusFourier.proof t w).2.1 0 k

theorem omega_eq_steps (k : Site t w) :
    latticeOmega (torusMomentum k) = ∑ i, (2 - 2 * (rectWave k (step t w i)).re) := by
  unfold latticeOmega
  apply sum_congr rfl
  intro i _
  rw [wave_step, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  conv_rhs => rw [show torusMomentum k i = 2 * (torusMomentum k i / 2) by ring,
    Real.cos_two_mul_eq_one_sub]
  ring

private theorem wave_pair (k x : Site t w) (i : Fin 2) :
    2 * rectWave k x - rectWave k (x + step t w i) - rectWave k (x - step t w i) =
      ((2 - 2 * (rectWave k (step t w i)).re : ℝ) : ℂ) * rectWave k x := by
  rw [wave_add, wave_sub]
  push_cast
  have h := Complex.add_conj (rectWave k (step t w i))
  rw [show (2 : ℂ) * ↑(rectWave k (step t w i)).re =
      rectWave k (step t w i) + star (rectWave k (step t w i)) by simpa using h.symm]
  ring

theorem laplacian_wave (k x : Site t w) :
    laplacian (rectWave k) x = (latticeOmega (torusMomentum k) : ℂ) * rectWave k x := by
  simp only [laplacian, wave_pair, omega_eq_steps, Complex.ofReal_sum, sum_mul]

theorem momentum_bound (k : Site t w) (i : Fin 2) :
    |torusMomentum k i| ≤ Real.pi := by
  have bound {m : ℕ} [NeZero m] (a : ZMod m) :
      |2 * Real.pi * (a.valMinAbs : ℝ) / (m : ℝ)| ≤ Real.pi := by
    have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have ha : (2 : ℝ) * |(a.valMinAbs : ℝ)| ≤ m := by
      have h := ZMod.natAbs_valMinAbs_le a
      have h' : 2 * a.valMinAbs.natAbs ≤ m := by omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h'
    rw [abs_div, abs_of_pos hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]
  fin_cases i
  · exact bound k.1
  · exact bound k.2

theorem momentum_ne_zero (k : Site t w) (hk : k ≠ 0) :
    ∃ i, torusMomentum k i ≠ 0 := by
  by_contra! h
  apply hk
  have coord {m : ℕ} [NeZero m] (a : ZMod m)
      (ha : 2 * Real.pi * (a.valMinAbs : ℝ) / m = 0) : a = 0 := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hz : (a.valMinAbs : ℝ) = 0 := by
      rcases div_eq_zero_iff.mp ha with h' | h'
      · exact (mul_eq_zero.mp h').resolve_left (by positivity)
      · exact (hm h').elim
    exact (ZMod.valMinAbs_eq_zero a).mp (by exact_mod_cast hz)
  exact Prod.ext (coord k.1 (h 0)) (coord k.2 (h 1))

theorem omega_lower (k : Site t w) :
    (4 / Real.pi ^ 2) * (∑ i, torusMomentum k i ^ 2) ≤ latticeOmega (torusMomentum k) := by
  rw [latticeOmega, mul_sum]
  apply sum_le_sum
  intro i _
  let p := torusMomentum k i
  have hp : |p / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (momentum_bound k i) (by norm_num)
  have h := Real.mul_abs_le_abs_sin hp
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / Real.pi * |p / 2|) h 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  change (4 / Real.pi ^ 2) * p ^ 2 ≤ 4 * Real.sin (p / 2) ^ 2
  convert mul_le_mul_of_nonneg_left hsq (by norm_num : 0 ≤ (4 : ℝ)) using 1
  ring

theorem omega_pos (k : Site t w) (hk : k ≠ 0) : 0 < latticeOmega (torusMomentum k) := by
  obtain ⟨i, hi⟩ := momentum_ne_zero k hk
  have hp : 0 < ∑ j, torusMomentum k j ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  exact (mul_pos (by positivity) hp).trans_le (omega_lower k)

theorem green_even (x : Site t w) : torusGreen (-x) = torusGreen x := by
  simp [torusGreen, wave_neg]

theorem green_mean : (∑ x : Site t w, torusGreen x) = 0 := by
  simp only [torusGreen, ← mul_sum]
  rw [sum_comm]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro k hk
  simp_rw [div_eq_mul_inv, ← sum_mul]
  have h := congrArg Complex.re (wave_sum k)
  simp [(mem_erase.mp hk).1] at h
  rw [h, zero_mul]

private theorem laplacian_real_wave (k x : Site t w) :
    laplacian (fun y => (rectWave k y).re) x =
      latticeOmega (torusMomentum k) * (rectWave k x).re := by
  have h := congrArg Complex.re (laplacian_wave k x)
  simpa [laplacian, Complex.re_sum, Complex.mul_re] using h

private theorem laplacian_fourier_sum (S : Finset (Site t w)) (c : Site t w → ℝ)
    (x : Site t w) :
    laplacian (fun y => ∑ k ∈ S, c k * (rectWave k y).re) x =
      ∑ k ∈ S, c k * laplacian (fun y => (rectWave k y).re) x := by
  simp only [laplacian, mul_sum, ← sum_sub_distrib]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

theorem laplacian_green (x : Site t w) :
    laplacian torusGreen x = (if x = 0 then 1 else 0) - ((t : ℝ) * w)⁻¹ := by
  have hv : ((t : ℝ) * w) ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne t)
    (by exact_mod_cast NeZero.ne w)
  have hfun : (torusGreen : Site t w → ℝ) =
      fun y => ∑ k ∈ univ.erase (0 : Site t w),
        (((t : ℝ) * w)⁻¹ / latticeOmega (torusMomentum k)) * (rectWave k y).re := by
    funext y
    rw [torusGreen, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hfull : (∑ k : Site t w, (rectWave k x).re) =
      if x = 0 then (t : ℝ) * w else 0 := by
    have h := congrArg Complex.re (wave_sum x)
    calc
      _ = ∑ k, (rectWave x k).re :=
        sum_congr rfl fun k _ => congrArg Complex.re (wave_symm k x)
      _ = _ := by
        rw [Complex.re_sum] at h
        by_cases hx : x = 0 <;> simpa [hx] using h
  rw [hfun, laplacian_fourier_sum]
  simp_rw [laplacian_real_wave]
  calc
    _ = ((t : ℝ) * w)⁻¹ * ∑ k ∈ univ.erase (0 : Site t w), (rectWave k x).re := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      field_simp [(omega_pos k (mem_erase.mp hk).1).ne']
    _ = _ := by
      rw [sum_erase_eq_sub (mem_univ (0 : Site t w)), zero_wave, Complex.one_re, hfull]
      rw [mul_sub, mul_one]
      split
      · rw [inv_mul_cancel₀ hv]
      · rw [mul_zero]

theorem green_swap {s : ℕ} [NeZero s] (x : Site s s) :
    torusGreen x.swap = torusGreen x := by
  have hw (k : Site s s) : rectWave k x.swap = rectWave k.swap x := by
    simp [rectWave, mul_comm]
  have hs (k : Site s s) :
      latticeOmega (torusMomentum k.swap) = latticeOmega (torusMomentum k) := by
    simp [latticeOmega, Fin.sum_univ_two, torusMomentum, add_comm]
  unfold torusGreen
  congr 1
  have hm (k : Site s s) (hk : k ∈ univ.erase 0) : k.swap ∈ univ.erase 0 := by
    simpa [Prod.ext_iff, and_comm] using hk
  exact sum_bij' (fun k _ => k.swap) (fun k _ => k.swap) hm hm
    (fun _ _ => rfl) (fun _ _ => rfl) (fun k _ => by rw [hw, hs])

end SigmaModel.Bg.TorusGreenLemmas
