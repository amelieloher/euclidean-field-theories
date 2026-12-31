module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Constructions.Pi

/-! The finite-volume two-point function and its wave variances in paper lines 3070 and 3083. -/

namespace Phi44.Proofs

open Complex MeasureTheory Filter
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

private noncomputable def χ (j x : TorusSite N) : ℂ := exp (wavePhase j x * I)

private theorem character_prod (j x : TorusSite N) :
    χ j x = ∏ c, ZMod.stdAddChar (j c * x c) := by
  simp only [χ, wavePhase]
  have hc (c : Fin 4) : ZMod.stdAddChar (j c * x c) =
      exp (((2 * Real.pi * (((j c).val * (x c).val : ℕ) : ℝ) / N : ℝ) : ℂ) * I) := by
    have hcast : (((↑((j c).val * (x c).val) : ℤ) : ZMod N)) = j c * x c := by simp
    rw [← hcast, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  simp_rw [hc, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]

private theorem character_add (j x y : TorusSite N) :
    χ j (x + y) = χ j x * χ j y := by
  simp only [character_prod, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

omit [NeZero N] in
private theorem conj_character (j x : TorusSite N) :
    conj (χ j x) = exp (-(wavePhase j x * I)) := by
  rw [χ, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

private theorem character_sub (j x y : TorusSite N) :
    χ j x * conj (χ j y) = χ j (x - y) := by
  have hh : χ j (x - y) * χ j y = χ j x := by rw [← character_add, sub_add_cancel]
  have hn : ‖χ j y‖ = 1 := norm_exp_ofReal_mul_I _
  rw [← hh, mul_assoc, mul_conj', hn, ofReal_one, one_pow, mul_one]

private theorem gibbsEnergy_translate (mass g : ℝ) (y : TorusSite N) (φ : TorusField N) :
    gibbsEnergy N mass g (fun x => φ (x + y)) = gibbsEnergy N mass g φ := by
  simp only [gibbsEnergy, torusGrad]
  simpa only [add_right_comm] using
    Fintype.sum_equiv (Equiv.addRight y) _ (fun x =>
      1 / 2 * ∑ k, (φ (x + unitSite k) - φ x) ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4) (fun x => by dsimp)

/-- The expectation of a translated observable in the finite Gibbs law is unchanged. -/
public theorem covariance_torusGibbs_translate (mass g : ℝ) (y : TorusSite N)
    (F : TorusField N → ℝ) :
    (∫ φ, F (fun x => φ (x + y)) ∂torusGibbs N mass g) = ∫ φ, F φ ∂torusGibbs N mass g := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight y).symm
  have hpres : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft _ _
  have he (φ : TorusField N) : e φ = fun x => φ (x + y) := by
    ext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  simp only [torusGibbs, integral_tilted]
  have ht := hpres.integral_comp' (fun φ => (Real.exp (-gibbsEnergy N mass g φ) /
    ∫ ψ, Real.exp (-gibbsEnergy N mass g ψ)) • F φ)
  simpa only [Function.comp_def, he, gibbsEnergy_translate] using ht

/-- Diagonal wave variance equals the discrete Fourier transform of the two-point
function. The hypothesis gives integrability of every product appearing in the calculation. -/
public theorem covariance_spin_variance (mass g : ℝ)
    (hI : ∀ x y : TorusSite N, Integrable (fun φ => φ x * φ y) (torusGibbs N mass g))
    (j : TorusSite N) :
    ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) =
      ∑ z : TorusSite N, exp (wavePhase j z * I) * ((∫ φ, φ z * φ 0 ∂torusGibbs N mass g : ℝ) : ℂ) := by
  classical
  let μ := torusGibbs N mass g
  let a := ((N : ℂ) ^ 4)⁻¹
  have he (φ : TorusField N) : ((‖wave j φ‖ ^ 2 : ℝ) : ℂ) =
      a * ∑ y : TorusSite N, ∑ x : TorusSite N, χ j (x - y) * (φ x * φ y : ℝ) := by
    rw [ofReal_pow, ← mul_conj' (wave j φ), mul_comm (wave j φ)]
    have hχ (x : TorusSite N) : exp (wavePhase j x * I) = χ j x := rfl
    simp only [wave, waveCoeff, hχ, a, Finset.sum_mul, map_sum, map_mul, conj_ofReal,
      map_inv₀, map_pow, conj_natCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    rw [← character_sub, ofReal_mul]
    ring
  have hi (x y : TorusSite N) :
      Integrable (fun φ => χ j (x - y) * ((φ x * φ y : ℝ) : ℂ)) μ :=
    (hI x y).ofReal.const_mul _
  have hs (x y : TorusSite N) : (∫ φ, φ x * φ y ∂μ) = ∫ φ, φ (x - y) * φ 0 ∂μ := by
    have hh := covariance_torusGibbs_translate mass g y (fun φ => φ (x - y) * φ 0)
    simpa only [sub_add_cancel, zero_add] using hh
  calc
    _ = ∫ φ, ((‖wave j φ‖ ^ 2 : ℝ) : ℂ) ∂μ := by exact integral_complex_ofReal.symm
    _ = ∫ φ, a * ∑ y : TorusSite N, ∑ x : TorusSite N,
        χ j (x - y) * ((φ x * φ y : ℝ) : ℂ) ∂μ := integral_congr_ae (Eventually.of_forall he)
    _ = a * ∑ y : TorusSite N, ∑ x : TorusSite N,
        χ j (x - y) * ((∫ φ, φ (x - y) * φ 0 ∂μ : ℝ) : ℂ) := by
      rw [integral_const_mul, integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hi x y))]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [integral_finsetSum _ (fun x _ => hi x y)]
      apply Finset.sum_congr rfl
      intro x _
      rw [integral_const_mul, integral_complex_ofReal, hs x y]
    _ = _ := by
      have hreindex (y : TorusSite N) :
          (∑ x : TorusSite N, χ j (x - y) * ((∫ φ, φ (x - y) * φ 0 ∂μ : ℝ) : ℂ)) =
            ∑ z : TorusSite N, χ j z * ((∫ φ, φ z * φ 0 ∂μ : ℝ) : ℂ) :=
        Fintype.sum_equiv (Equiv.addRight (-y)) _ _ (fun x => by
          change χ j (x - y) * _ = χ j (x + -y) * _
          rw [sub_eq_add_neg]
          rfl)
      simp only [hreindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite, ZMod.card]]
      push_cast
      have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      dsimp only [a]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hn), one_mul]
      rfl

/-- The normalized atomic spectral measure on the momentum grid has
the finite-volume two-point functions as Fourier coefficients. -/
public theorem covariance_spin_fourier_inversion (hf : TorusFourier.Stmt) (mass g : ℝ)
    (hI : ∀ x y : TorusSite N, Integrable (fun φ => φ x * φ y) (torusGibbs N mass g))
    (z : TorusSite N) :
    ((∫ φ, φ z * φ 0 ∂torusGibbs N mass g : ℝ) : ℂ) =
      ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
        ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) *
          exp (wavePhase j z * I) := by
  let G (x : TorusSite N) : ℂ := (∫ φ, φ x * φ 0 ∂torusGibbs N mass g : ℝ)
  have he (j : TorusSite N) :
      torusFourier G j = ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) := by
    have hh := congrArg (starRingEnd ℂ) (covariance_spin_variance mass g hI j)
    have hχ (x : TorusSite N) : exp (wavePhase j x * I) = χ j x := rfl
    simp only [map_sum, map_mul, conj_ofReal, hχ, conj_character] at hh
    rw [torusFourier]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans hh.symm
  change G z = _
  rw [(hf N).2.1 G z]
  simp only [he]

end Phi44.Proofs
