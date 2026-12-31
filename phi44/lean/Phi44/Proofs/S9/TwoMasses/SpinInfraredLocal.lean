module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S9.TwoMasses.TorusScaleLocal
import Phi44.Proofs.S7.Ref.Form

/-! The infrared estimate for a normalized spin wave used at paper lines 2841–2845. -/

namespace Phi44.Proofs.S9.TwoMassesLocal

open Matrix MeasureTheory Complex
open scoped ENNReal

private theorem sum_laplacian_eq_zero {N : ℕ} [NeZero N] (f : TorusField N) :
    ∑ x, (laplacian N *ᵥ f) x = 0 := by
  simp_rw [laplacian_mulVec_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have hp := Equiv.sum_comp (Equiv.addRight (unitSite (N := N) k)) f
  have hm := Equiv.sum_comp (Equiv.subRight (unitSite (N := N) k)) f
  change (∑ x, f (x + unitSite k)) = ∑ x, f x at hp
  change (∑ x, f (x - unitSite k)) = ∑ x, f x at hm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hm, ← Finset.mul_sum]
  ring

private theorem infrared_eigenvector {N : ℕ} [NeZero N] (hIR : InfraredBound.Stmt)
    {g ω : ℝ} (hg : 0 < g) (ho : Even N) (mass : ℝ) (hω : 0 < ω)
    (v : TorusField N) (hv : laplacian N *ᵥ v = (-ω) • v)
    (hi : Integrable (fun φ => (v ⬝ᵥ φ) ^ 2) (torusGibbs N mass g)) :
    (∫ φ, (v ⬝ᵥ φ) ^ 2 ∂torusGibbs N mass g) ≤ ω⁻¹ * ∑ x, v x ^ 2 := by
  have hz := sum_laplacian_eq_zero v
  rw [hv] at hz
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hz
  have hmean := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hω.ne')
  have he : (-laplacian N) *ᵥ (ω⁻¹ • v) = v := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_smul, hv]
    ext x
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hh := hIR g hg N ho mass v (ω⁻¹ • v) hmean he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hh
  have hquad : v ⬝ᵥ (ω⁻¹ • v) = ω⁻¹ * ∑ x, v x ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hquad] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

private theorem normalized_wave_eigen {N : ℕ} [NeZero N] (j x : TorusSite N) :
    (∑ y, (laplacian N x y : ℂ) * waveCoeff j y) =
      -(omegaSymbol (torusMomentum j) : ℂ) * waveCoeff j x := by
  change (∑ y, (laplacian N x y : ℂ) * (((N : ℂ) ^ 2)⁻¹ * formWave j y)) = _
  calc
    _ = ((N : ℂ) ^ 2)⁻¹ * ∑ y, (laplacian N x y : ℂ) * formWave j y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ = _ := by
      rw [laplacian_formWave]
      change ((N : ℂ) ^ 2)⁻¹ * (-(omegaSymbol (torusMomentum j) : ℂ) * formWave j x) =
        -(omegaSymbol (torusMomentum j) : ℂ) * (((N : ℂ) ^ 2)⁻¹ * formWave j x)
      ring

private theorem waveCoeff_sum_sq {N : ℕ} [NeZero N] (j : TorusSite N) :
    (∑ x, (waveCoeff j x).re ^ 2) + ∑ x, (waveCoeff j x).im ^ 2 = 1 := by
  have hnorm (x : TorusSite N) : (waveCoeff j x).re ^ 2 + (waveCoeff j x).im ^ 2 =
      (N : ℝ)⁻¹ ^ 4 := by
    rw [pow_two (waveCoeff j x).re, pow_two (waveCoeff j x).im, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, waveCoeff, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_pow, Complex.norm_natCast,
      inv_pow, ← pow_mul]
    norm_num
  rw [← Finset.sum_add_distrib]
  simp_rw [hnorm]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, TorusSite, Fintype.card_pi,
    ZMod.card, Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
  rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne _)), one_pow]

/-- For nonzero momentum on an even torus, the normalized spin-wave
variance is bounded by the inverse dispersion. The spin coordinates are
square integrable, as supplied by (S3). -/
public theorem spin_wave_infrared {N : ℕ} [NeZero N]
    (hIR : InfraredBound.Stmt) {g : ℝ} (hg : 0 < g) (ho : Even N) (mass : ℝ)
    (hL2 : ∀ x : TorusSite N, MemLp (fun φ : TorusField N => φ x) 2 (torusGibbs N mass g))
    {j : TorusSite N} (hj : j ≠ 0) :
    (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g) ≤ (omegaSymbol (torusMomentum j))⁻¹ := by
  let ω := omegaSymbol (torusMomentum j)
  let a (x : TorusSite N) := (waveCoeff j x).re
  let b (x : TorusSite N) := (waveCoeff j x).im
  have hω : 0 < ω := (show 0 < momNorm j ^ 2 / 4 by have := momNorm_pos hj; positivity).trans_le
    (torus_dispersion j).1
  have ha : laplacian N *ᵥ a = (-ω) • a := by
    funext x
    simpa only [a, ω, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re, neg_im, neg_zero, Pi.smul_apply, smul_eq_mul]
      using congrArg Complex.re (normalized_wave_eigen j x)
  have hb : laplacian N *ᵥ b = (-ω) • b := by
    funext x
    simpa only [b, ω, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
      ofReal_re, ofReal_im, zero_mul, add_zero, neg_re, neg_im, neg_zero, Pi.smul_apply, smul_eq_mul]
      using congrArg Complex.im (normalized_wave_eigen j x)
  have hi (v : TorusField N) :
      Integrable (fun φ => (v ⬝ᵥ φ) ^ 2) (torusGibbs N mass g) := by
    have hh : MemLp (fun φ => v ⬝ᵥ φ) 2 (torusGibbs N mass g) := by
      unfold dotProduct
      exact memLp_finsetSum _ fun i _ => (hL2 i).const_mul _
    exact hh.integrable_sq
  have he (φ : TorusField N) : ‖wave j φ‖ ^ 2 = (a ⬝ᵥ φ) ^ 2 + (b ⬝ᵥ φ) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [wave, dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_add, a, b, pow_two]
  simp_rw [he]
  rw [integral_add (hi a) (hi b)]
  calc
    _ ≤ ω⁻¹ * ∑ x, a x ^ 2 + ω⁻¹ * ∑ x, b x ^ 2 :=
      add_le_add (infrared_eigenvector hIR hg ho mass hω a ha (hi a))
        (infrared_eigenvector hIR hg ho mass hω b hb (hi b))
    _ = ω⁻¹ := by rw [← mul_add, waveCoeff_sum_sq, mul_one]

end Phi44.Proofs.S9.TwoMassesLocal
