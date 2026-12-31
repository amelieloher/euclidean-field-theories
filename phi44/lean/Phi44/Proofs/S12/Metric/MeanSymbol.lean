module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S12.Metric.ScoreIntegration
import Phi44.Proofs.S12.Metric.WaveNorm
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fourier evaluation of the mean Hessian

The convolution step of paper lines 3986–3990 uses the normalized
plane wave to read the symbol of the mean Hessian. Parseval then
converts the uniform symbol bound into a quadratic form bound.
-/

open Finset MeasureTheory
open scoped Matrix ComplexConjugate ENNReal ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private noncomputable def plane (j x : TorusSite N) : ℂ := Complex.exp (wavePhase j x * Complex.I)

private theorem plane_char (j x : TorusSite N) : plane j x = ZMod.stdAddChar (∑ k, j k * x k) := by
  have hc : (∑ k, j k * x k) = ((∑ k, (j k).val * (x k).val : ℕ) : ZMod N) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hc, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold plane wavePhase
  push_cast
  ring_nf

private theorem plane_add (j x y : TorusSite N) : plane j (x + y) = plane j x * plane j y := by
  simp only [plane_char, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

/-- Every convolution matrix is diagonalized by the torus plane waves. -/
public theorem metric_convolution_eigen (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : IsConvolution A) (j x : TorusSite N) :
    ∑ y, (A x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
      convSymbol A j * Complex.exp (wavePhase j x * Complex.I) := by
  change (∑ y, (A x y : ℂ) * plane j y) = (∑ y, (A 0 y : ℂ) * plane j y) * plane j x
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => (A x y : ℂ) * plane j y), sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have h := hA x 0 y
  rw [zero_add] at h
  change (A x (y + x) : ℂ) * plane j (y + x) = _
  rw [h, plane_add, mul_assoc]

/-- The diagonal coefficient in the quadratic form evaluated on the wave
from Section 8.5 has the normalization used in paper line 3988. -/
public theorem metric_wave_symbol (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : IsConvolution A) (j : TorusSite N) :
    (∑ x, ∑ y, conj (waveCoeff j x) * (A x y : ℂ) * waveCoeff j y) = convSymbol A j := by
  have he (x : TorusSite N) :
      ∑ y, (A x y : ℂ) * waveCoeff j y = convSymbol A j * waveCoeff j x := by
    simp only [waveCoeff]
    simp_rw [mul_left_comm _ (((N : ℂ) ^ 2)⁻¹)]
    rw [← mul_sum, metric_convolution_eigen A hA]
  have hn (x : TorusSite N) : conj (waveCoeff j x) * waveCoeff j x = ((N : ℂ) ^ 4)⁻¹ := by
    rw [Complex.conj_mul', waveCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
      norm_pow, Complex.norm_natCast]
    push_cast
    ring
  calc
    _ = ∑ x, conj (waveCoeff j x) * ∑ y, (A x y : ℂ) * waveCoeff j y := by
      simp only [mul_sum, mul_assoc]
    _ = ∑ _ : TorusSite N, convSymbol A j * ((N : ℂ) ^ 4)⁻¹ := by
      refine sum_congr rfl fun x _ => ?_
      rw [he, ← hn x]
      ring
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, TorusSite, Fintype.card_pi, ZMod.card,
        prod_const, Fintype.card_fin, Nat.cast_pow]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp

/-- Parseval for a matrix difference whose symbols are uniformly close,
with precisely the form error needed in Step 4. -/
public theorem metric_symbol_form_bound
    (A B : Matrix (TorusSite N) (TorusSite N) ℝ) (eigA eigB : TorusSite N → ℂ)
    (hA : ∀ j x, ∑ y, (A x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) = eigA j * Complex.exp (wavePhase j x * Complex.I))
    (hB : ∀ j x, ∑ y, (B x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) = eigB j * Complex.exp (wavePhase j x * Complex.I))
    {ε : ℝ} (hclose : ∀ j, ‖eigA j - eigB j‖ ≤ ε) (v : TorusField N) :
    |v ⬝ᵥ ((A - B) *ᵥ v)| ≤ ε * ∑ x, v x ^ 2 := by
  have hD (j x : TorusSite N) : ∑ y, (((A - B) x y : ℝ) : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
      (eigA j - eigB j) * Complex.exp (wavePhase j x * Complex.I) := by
    simp only [Matrix.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib, hA, hB]
  have hFourier := (torusFourier N).2.2.2 (A - B) (fun j => eigA j - eigB j) hD
  have he := congrArg norm (hFourier.2 v)
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_pow, Complex.norm_natCast] at he
  rw [he]
  have hp := (torusFourier N).2.2.1 (fun x => (v x : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
  rw [hp]
  calc
    _ ≤ ((N : ℝ) ^ 4)⁻¹ * ∑ j, ‖(eigA j - eigB j) * ((‖Phi44.torusFourier (fun x => (v x : ℂ)) j‖ ^ 2 : ℝ) : ℂ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((N : ℝ) ^ 4)⁻¹ * ∑ j, ε * ‖Phi44.torusFourier (fun x => (v x : ℂ)) j‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hclose j) (sq_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

/-- Gibbs integration against a translated field for a translation-invariant
energy. -/
private theorem metric_gibbs_translate (H : TorusField N → ℝ)
    (hH : ∀ a (φ : TorusField N), H (fun x => φ (x + a)) = H φ)
    (a : TorusSite N) (F : TorusField N → ℝ) :
    (∫ φ, F (fun x => φ (x + a)) ∂gibbsLaw H) = ∫ φ, F φ ∂gibbsLaw H := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight a).symm
  have he (φ : TorusField N) : e φ = fun x => φ (x + a) := by
    funext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  rw [gibbsLaw, integral_tilted, integral_tilted]
  have ht := hpres.integral_comp' (fun φ => (Real.exp (-H φ) / ∫ ψ, Real.exp (-H ψ)) • F φ)
  simpa only [Function.comp_def, he, hH] using ht

/-- Translation invariance of the averaged Hessian at paper line 3986. -/
public theorem metric_mean_hessian_convolution {H : TorusField N → ℝ}
    (hH : IsRegularEnergy H) :
    IsConvolution (Matrix.of fun (x y : TorusSite N) => ∫ φ, hessian H φ x y ∂gibbsLaw H) := by
  intro a x y
  let L : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)
  have he : H ∘ L = H := funext (hH.2.2.1.1 a)
  have hb (u : TorusSite N) : L (Pi.single (u + a) 1) = Pi.single u 1 := by
    ext i
    change (Pi.single (u + a) 1 : TorusField N) (i + a) = (Pi.single u 1 : TorusField N) i
    simp [Pi.single_apply]
  have hcov (φ : TorusField N) :
      hessian H φ (x + a) (y + a) = hessian H (L φ) x y := by
    have hd := L.iteratedFDeriv_comp_right hH.1 (x := φ) (i := 2) (by norm_num)
    rw [he] at hd
    change iteratedFDeriv ℝ 2 H φ (fun i => Pi.single (![x + a, y + a] i) 1) =
      iteratedFDeriv ℝ 2 H (L φ) (fun i => Pi.single (![x, y] i) 1)
    rw [hd]
    change iteratedFDeriv ℝ 2 H (L φ) (fun i => L (Pi.single (![x + a, y + a] i) 1)) = _
    congr 1
    funext i
    fin_cases i
    · exact hb x
    · exact hb y
  simp only [Matrix.of_apply]
  simp_rw [hcov]
  exact metric_gibbs_translate H hH.2.2.1.1 a (fun φ => hessian H φ x y)

/-- If the positive reference covariance is given by its Fourier symbol,
its inverse has the reciprocal symbol, with the same wave convention. -/
public theorem metric_inverse_eigen (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : IsUnit A.det) (e : TorusSite N → ℂ) (lam : ℂ)
    (he : ∀ x, ∑ y, (A x y : ℂ) * e y = lam * e x) (h₀ : ∃ x, e x ≠ 0)
    (x : TorusSite N) :
    ∑ y, (A⁻¹ x y : ℂ) * e y = lam⁻¹ * e x := by
  let B := A.map Complex.ofRealHom
  let B' := A⁻¹.map Complex.ofRealHom
  have he' : B *ᵥ e = lam • e := funext he
  have hInv : B' * B = 1 := by
    change A⁻¹.map Complex.ofRealHom * A.map Complex.ofRealHom = _
    rw [← Matrix.map_mul (f := Complex.ofRealHom), Matrix.nonsing_inv_mul _ hA]
    exact Matrix.map_one (n := TorusSite N) Complex.ofRealHom (map_zero _) (map_one _)
  have hh : lam • (B' *ᵥ e) = e := by
    rw [← Matrix.mulVec_smul, ← he', Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  have hlam : lam ≠ 0 := by
    intro hz
    obtain ⟨z, hz'⟩ := h₀
    rw [hz, zero_smul] at hh
    exact hz' (congrFun hh.symm z)
  have h := congrFun hh x
  change lam * (∑ y, (A⁻¹ x y : ℂ) * e y) = e x at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]

private theorem metric_wave_partial {N : ℕ} [NeZero N] (j i : TorusSite N) :
    partialAt (wave j) i = fun _ => waveCoeff j i := by
  let L : TorusField N →L[ℝ] ℂ :=
    ∑ x, waveCoeff j x • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj x))
  have hL : (L : TorusField N → ℂ) = wave j := by
    funext z
    simp only [L, wave, _root_.sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
  funext z
  rw [partialAt, ← hL, L.hasFDerivAt.fderiv]
  simp only [L, _root_.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    Pi.single_apply, apply_ite, Complex.ofReal_zero, Complex.ofReal_one,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem metric_generator_wave_eq {N : ℕ} [NeZero N] (j : TorusSite N)
    (H : TorusField N → ℝ) (z : TorusField N) :
    generator H (wave j) z = -(∑ i, waveCoeff j i * (sitePartial i H z : ℂ)) := by
  unfold generator
  simp_rw [metric_wave_partial]
  simp only [partialAt, fderiv_const_apply, zero_apply, zero_sub,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The order-g² quadratic form estimate of paper line 3990, with the
wave part of (S4) at one level. -/
public theorem metric_mean_hessian_form (hAlias : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (j : ℕ)
    {ν t g C : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hC : 0 ≤ C)
    {H : TorusField N → ℝ} (hH : IsRegularEnergy H) (hD : HasGibbsDensity H)
    (hfield : ∀ i, MemLp (fun x => x i) 2 (gibbsLaw H))
    (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H))
    (hHess : ∀ i k, Integrable (fun x => hessian H x i k) (gibbsLaw H))
    (W : TorusSite N → TorusField N → ℂ) :
    let μ := gibbsLaw H
    (∀ p, MemLp (wave p) 2 μ ∧ MemLp (W p) 2 μ ∧
      0 < (sqNorm μ (wave p)).toReal ∧
      ‖(((sqNorm μ (wave p)).toReal)⁻¹ : ℂ) - (convSymbol (refCov b j N ν t) p)⁻¹‖ ≤ C * g ^ 2 ∧
      sqNorm μ (perpPart μ (wave p) (generator H (wave p) + ((ν ^ 2 * g : ℝ) : ℂ) • W p)) ≤
        ENNReal.ofReal ((C * g ^ 2) ^ 2) ∧
      sqNorm μ (perpPart μ (wave p) (W p)) ≤ ENNReal.ofReal (C ^ 2)) →
    ∀ v : TorusField N,
      |v ⬝ᵥ ((Matrix.of (fun x y => ∫ φ, hessian H φ x y ∂μ) - (refCov b j N ν t)⁻¹) *ᵥ v)| ≤
        ((C + (5 * C) ^ 2) * g ^ 2) * ∑ x, v x ^ 2 := by
  intro μ hS v
  let F := fun p (x : TorusField N) => -(∑ i, waveCoeff p i * (sitePartial i H x : ℂ))
  let A := Matrix.of fun (x y : TorusSite N) => ∫ φ, hessian H φ x y ∂μ
  let B := refCov b j N ν t
  have heA := metric_convolution_eigen A (metric_mean_hessian_convolution hH)
  have heB (p x : TorusSite N) :
      ∑ y, (B x y : ℂ) * plane p y = convSymbol B p * plane p x := by
    have hh := hAlias b hb hodd N hN j ν hν t ht p
    have hzero : wavePhase p 0 = 0 := by simp [wavePhase, ZMod.val_zero]
    have hsym := hh 0
    simp only [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hsym
    change convSymbol B p = _ at hsym
    rw [hsym]
    exact hh x
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hB := ((referenceMatricesPosDef N).2 b j ν t hνpos ht).2
  have heBi (p x : TorusSite N) :
      ∑ y, (B⁻¹ x y : ℂ) * plane p y = (convSymbol B p)⁻¹ * plane p x :=
    metric_inverse_eigen B (Matrix.isUnit_iff_isUnit_det _ |>.1 hB.isUnit) (plane p)
      (convSymbol B p) (heB p) ⟨0, Complex.exp_ne_zero _⟩ x
  apply metric_symbol_form_bound A B⁻¹ (convSymbol A) (fun p => (convSymbol B p)⁻¹) heA heBi _ v
  intro p
  obtain ⟨hY, hW, hpos, hVar, hMix, hWick⟩ := hS p
  have hνabs : |ν| ≤ 2 := by rw [abs_of_pos hνpos]; exact hν.2
  obtain ⟨hLp, hq⟩ := metric_mean_hessian_linear (hH.1.of_le (by simp)) hD hscore hHess (waveCoeff p)
  have hf : F p = fun x => -(∑ i, waveCoeff p i * (sitePartial i H x : ℂ)) := rfl
  have hSym : convSymbol A p = ((sqNorm μ (F p)).toReal : ℂ) := by
    have he : (∑ x, ∑ y, conj (waveCoeff p x) * ((∫ φ, hessian H φ x y ∂μ : ℝ) : ℂ) * waveCoeff p y) =
        convSymbol A p := metric_wave_symbol A (metric_mean_hessian_convolution hH) p
    have hReal : (convSymbol A p).im = 0 := by
      have hAself : A.IsSymm := by
        apply Matrix.IsSymm.ext
        intro x y
        unfold A
        simp only [Matrix.of_apply]
        congr 1
        funext φ
        exact (mix_hessian_isSymm hH.1 φ).apply x y
      have hreal : conj (convSymbol A p) = convSymbol A p := by
        rw [← he]
        simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          rw [show (∫ φ, hessian H φ y x ∂μ) = ∫ φ, hessian H φ x y ∂μ from hAself.apply x y]
          ring
      have hh' := congrArg Complex.im hreal
      rw [Complex.conj_im] at hh'
      linarith only [hh']
    have hv (x : TorusField N) : ‖F p x‖ₑ = ‖∑ i, waveCoeff p i * (sitePartial i H x : ℂ)‖ₑ := by
      rw [hf, enorm_neg]
    apply Complex.ext
    · rw [Complex.ofReal_re, sqNorm]
      simp_rw [hv]
      exact (congrArg Complex.re he).symm.trans hq.symm
    · exact hReal
  have hPair : l2Inner μ (wave p) (F p) = -1 :=
    metric_wave_score_pairing (hH.1.differentiable (by simp)) hD hfield hscore p
  rw [hSym]
  have hGen : generator H (wave p) = F p := funext (metric_generator_wave_eq p H)
  rw [hGen] at hMix
  exact metric_wave_symbol_bound hY (by rw [hf]; exact hLp.neg) hW hpos hPair hg hg₁ hC hνabs
    (convSymbol B p)⁻¹ hVar hMix hWick

end Phi44.Proofs
