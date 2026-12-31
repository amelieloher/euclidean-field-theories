module

public import SigmaModel.Proofs.Pred.HeatKernel.Symbol
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Quadratic variation of a real-on-real symbol under an imaginary shift
(P2:L2423). The first-order terms of the two Cauchy expansions cancel.
-/

public section

namespace SigmaModel.CutHeat

open Bg FreeStep Complex

/-- A real even kernel has conjugate symbols at conjugate momenta. -/
theorem waveSymbol_conjugate {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x)
    (p : Fin 2 → ℂ) (hs : Summable fun x => (κ x : ℂ) * latticeWave p x) :
    starRingEnd ℂ (waveSymbol κ p) =
      waveSymbol κ (fun i => starRingEnd ℂ (p i)) := by
  unfold waveSymbol
  change Complex.conjCLE.toContinuousLinearMap (∑' x, (κ x : ℂ) * latticeWave p x) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hs]
  rw [← (Equiv.neg Lattice).tsum_eq
    (fun x => (κ x : ℂ) * latticeWave (fun i => starRingEnd ℂ (p i)) x)]
  apply tsum_congr
  intro x
  change starRingEnd ℂ ((κ x : ℂ) * latticeWave p x) =
    (κ (-x) : ℂ) * latticeWave (fun i => starRingEnd ℂ (p i)) (-x)
  simp only [map_mul, conj_ofReal, he, latticeWave, ← Complex.exp_conj, Complex.conj_I,
    map_sum, Pi.neg_apply, Int.cast_neg, map_intCast, mul_neg, Finset.sum_neg_distrib, neg_mul]

private theorem slice_remainder {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {f : (Fin 2 → ℂ) → ℂ} (hf : StripSymbol a M f)
    (q : Fin 2 → ℝ) (v : Fin 2 → ℂ) (hv : ‖v‖ ≤ a / 4) :
    ‖f (realMomentum q + v) - f (realMomentum q) -
      deriv (fun z : ℂ => f (realMomentum q + z • v)) 0‖ ≤
        2 * M * (‖v‖ / (a / 2))^2 := by
  have hq : realMomentum q ∈ momentumStrip (a / 2) := by
    intro i
    simpa [realMomentum] using half_pos ha
  have ht := (StripCauchy.proof a (a / 2) M (by linarith) hM f hf.2.1 hf.2.2
    (realMomentum q) hq v).2 (by linarith : ‖v‖ ≤ (a - a / 2) / 2) 2
  have hwidth : a - a / 2 = a / 2 := by ring
  rw [hwidth] at ht
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, zero_add, zero_smul, add_zero] at ht
  convert ht using 1; ring

/-- The real part changes by a quadratic error under a sufficiently small imaginary tilt. -/
theorem tilted_re_lower {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x)
    (hf : StripSymbol a M (waveSymbol κ))
    (hs : ∀ p ∈ momentumStrip a, Summable fun x => ‖(κ x : ℂ) * latticeWave p x‖)
    (q w : Fin 2 → ℝ) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ a / 4)
    (hw : ∀ i, |w i| ≤ s) :
    (waveSymbol κ (realMomentum q)).re - (2 * M / (a / 2)^2) * s^2 ≤
      (waveSymbol κ (fun i => (q i : ℂ) + w i * I)).re := by
  let v : Fin 2 → ℂ := fun i => (w i : ℂ) * I
  have hv : ‖v‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg hs₀).mpr
    intro i
    simp [v, Real.norm_eq_abs, hw i]
  have hp : realMomentum q + v ∈ momentumStrip a := by
    intro i
    simp only [Pi.add_apply, realMomentum, v, add_im, ofReal_im, mul_im, I_im,
      I_re, mul_one, mul_zero, add_zero, zero_add, ofReal_re]
    exact (hw i).trans_lt (by linarith)
  have hc := waveSymbol_conjugate he _ (hs _ hp).of_norm
  have hc' : (waveSymbol κ (realMomentum q - v)).re =
      (waveSymbol κ (realMomentum q + v)).re := by
    have hp' : (fun i => starRingEnd ℂ ((realMomentum q + v) i)) =
        realMomentum q - v := by
      funext i
      simp [v, realMomentum, sub_eq_add_neg]
    rw [hp'] at hc
    rw [← hc, Complex.conj_re]
  have ht := slice_remainder ha hM hf q v (hv.trans hs₁)
  have hn := slice_remainder ha hM hf q (-v) (by simpa using hv.trans hs₁)
  have hder : deriv (fun z : ℂ => waveSymbol κ (realMomentum q + z • -v)) 0 =
      -deriv (fun z : ℂ => waveSymbol κ (realMomentum q + z • v)) 0 := by
    simpa only [smul_neg, neg_smul, neg_zero] using
      (deriv_comp_neg (f := fun z : ℂ => waveSymbol κ (realMomentum q + z • v)) (x := 0))
  rw [hder, norm_neg, ← sub_eq_add_neg] at hn
  have ht' := (Complex.abs_re_le_norm _).trans ht
  have hn' := (Complex.abs_re_le_norm _).trans hn
  simp only [sub_re, neg_re, hc'] at hn'
  simp only [sub_re] at ht'
  have hcap : 2 * M * (‖v‖ / (a / 2))^2 ≤ (2 * M / (a / 2)^2) * s^2 := by
    rw [div_pow]
    have hh := pow_le_pow_left₀ (norm_nonneg _) hv 2
    calc
      _ = (2 * M / (a / 2)^2) * ‖v‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  change _ ≤ (waveSymbol κ (realMomentum q + v)).re
  linarith [(abs_le.mp ht').1, (abs_le.mp hn').1]

end SigmaModel.CutHeat
