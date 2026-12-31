module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S7.Ref.Form
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-! The finite-torus spectral weights in paper lines 2892–2896. -/

open Complex MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {g mass : ℝ}

private theorem energy_shift (a : TorusSite N) (φ : TorusField N) :
    gibbsEnergy N mass g (fun z => φ (z + a)) = gibbsEnergy N mass g φ := by
  simp only [gibbsEnergy, torusGrad]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun z => ?_)
  have hz : (Equiv.addRight a) z = z + a := rfl
  rw [hz]
  simp only [add_right_comm z]

private theorem expectation_shift (a : TorusSite N) (F : TorusField N → ℝ) :
    (∫ φ, F (fun z => φ (z + a)) ∂torusGibbs N mass g) = ∫ φ, F φ ∂torusGibbs N mass g := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight a).symm
  have hp : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have he (φ : TorusField N) : e φ = fun z => φ (z + a) := by
    funext z
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  simp only [torusGibbs, integral_tilted]
  simpa only [Function.comp_def, he, energy_shift] using hp.integral_comp'
    (fun φ => (Real.exp (-gibbsEnergy N mass g φ) /
      ∫ ψ, Real.exp (-gibbsEnergy N mass g ψ)) • F φ)

private theorem twoPoint_torus_integrable (hd : DataGibbsIsProbability.Stmt) (hg : 0 < g) (x y : TorusSite N) :
    Integrable (fun φ => φ x * φ y) (torusGibbs N mass g) := by
  have hb : dataTorusGibbs N g (SiteData.uniform mass 0) = torusGibbs N mass g := by
    rw [← torusGibbsField_zero]
    simp only [dataTorusGibbs, torusGibbsField, dataTorusEnergy_uniform]
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hb] using
    ((hd g hg).2.1 N (SiteData.uniform mass 0)).2 2 ![x, y]

private theorem character_add (j x y : TorusSite N) :
    formWave j (x + y) = formWave j x * formWave j y := by
  simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem character_sub (j x y : TorusSite N) :
    formWave j x * conj (formWave j y) = formWave j (x - y) := by
  have hh : formWave j (x - y) * formWave j y = formWave j x := by rw [← character_add, sub_add_cancel]
  have hn : ‖formWave j y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [← hh, mul_assoc, mul_conj', hn, ofReal_one, one_pow, mul_one]

private theorem waveVariance (hd : DataGibbsIsProbability.Stmt) (hg : 0 < g) (j : TorusSite N) :
    ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) =
      ∑ z, formWave j z * ((∫ φ, φ z * φ 0 ∂torusGibbs N mass g : ℝ) : ℂ) := by
  let μ := torusGibbs N mass g
  let d := ((N : ℂ) ^ 4)⁻¹
  have he (φ : TorusField N) : ((‖wave j φ‖ ^ 2 : ℝ) : ℂ) =
      d * ∑ y : TorusSite N, ∑ x : TorusSite N, formWave j (x - y) * (φ x * φ y : ℝ) := by
    rw [ofReal_pow, ← mul_conj' (wave j φ)]
    change (∑ x, ((N : ℂ) ^ 2)⁻¹ * formWave j x * φ x) *
      conj (∑ x, ((N : ℂ) ^ 2)⁻¹ * formWave j x * φ x) = _
    simp only [d, Finset.sum_mul, map_sum, map_mul, conj_ofReal, map_inv₀, map_pow,
      conj_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← character_sub, ofReal_mul]
    ring
  have hi (x y : TorusSite N) :
      Integrable (fun φ => formWave j (x - y) * ((φ x * φ y : ℝ) : ℂ)) μ :=
    (twoPoint_torus_integrable hd hg x y).ofReal.const_mul _
  have hs (x y : TorusSite N) : (∫ φ, φ x * φ y ∂μ) = ∫ φ, φ (x - y) * φ 0 ∂μ := by
    simpa only [sub_add_cancel, zero_add] using
      expectation_shift (mass := mass) (g := g) y (fun φ => φ (x - y) * φ 0)
  rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ he), integral_const_mul,
    integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hi x y))]
  have hin (y : TorusSite N) :
      (∫ φ, ∑ x, formWave j (x - y) * ((φ x * φ y : ℝ) : ℂ) ∂μ) =
        ∑ z, formWave j z * ((∫ φ, φ z * φ 0 ∂μ : ℝ) : ℂ) := by
    rw [integral_finsetSum _ (fun x _ => hi x y)]
    simp_rw [integral_const_mul, integral_complex_ofReal]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Equiv.sum_comp (Equiv.subRight y)
      (fun z => formWave j z * ((∫ φ, φ z * φ 0 ∂μ : ℝ) : ℂ)))
    rw [hs x y]
    rfl
  simp only [hin, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite, ZMod.card]]
  push_cast
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  dsimp only [d]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN), one_mul]

/-- At zero momentum the wave variance is the finite susceptibility. -/
public theorem critical_zero_mode (hd : DataGibbsIsProbability.Stmt) (hg : 0 < g) :
    (∫ φ, ‖wave (0 : TorusSite N) φ‖ ^ 2 ∂torusGibbs N mass g) =
      ∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs N mass g := by
  have h := waveVariance (mass := mass) hd hg (0 : TorusSite N)
  have he (z : TorusSite N) : formWave 0 z = 1 := by
    simp only [formWave_char, Pi.zero_apply, zero_mul, Finset.sum_const_zero, AddChar.map_zero_eq_one]
  simp only [he, one_mul, ← ofReal_sum] at h
  exact (ofReal_injective h).trans (Finset.sum_congr rfl fun _ _ =>
    integral_congr_ae (ae_of_all _ fun φ => mul_comm (φ _) (φ 0)))

/-- The torus wave variances give the Fourier representation of all its two-point functions. -/
public theorem critical_spin_fourier (hd : DataGibbsIsProbability.Stmt) (hf : TorusFourier.Stmt)
    (hg : 0 < g) (z : TorusSite N) :
    ((∫ φ, φ z * φ 0 ∂torusGibbs N mass g : ℝ) : ℂ) =
      ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
        ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) * exp (wavePhase j z * I) := by
  let G (x : TorusSite N) : ℂ := (∫ φ, φ x * φ 0 ∂torusGibbs N mass g : ℝ)
  have he (j : TorusSite N) : torusFourier G j =
      ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) := by
    have hh := congrArg (starRingEnd ℂ) (waveVariance (mass := mass) hd hg j)
    simp only [map_sum, map_mul, conj_ofReal, formWave, ← exp_conj,
      map_mul, conj_I, mul_neg] at hh
    rw [torusFourier]
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hh.symm
  change G z = _
  rw [(hf N).2.1 G z]
  simp only [he]

private theorem dispersion_pos {j : TorusSite N} (hj : j ≠ 0) : 0 < omegaSymbol (torusMomentum j) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hj
  have hv : 0 < (j k).val := ZMod.val_pos.mpr hk
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hlo : 0 < torusMomentum j k := by unfold torusMomentum; positivity
  have hhi : torusMomentum j k < 2 * Real.pi := by
    unfold torusMomentum
    apply (div_lt_iff₀ hN).2
    exact mul_lt_mul_of_pos_left (by exact_mod_cast ZMod.val_lt (j k)) Real.two_pi_pos
  have hcos : Real.cos (torusMomentum j k) < 1 :=
    (Real.cos_le_one _).lt_of_ne fun he =>
      hlo.ne' ((Real.cos_eq_one_iff_of_lt_of_lt ((neg_neg_of_pos Real.two_pi_pos).trans hlo) hhi).mp he)
  exact (show 0 < 2 * (1 - Real.cos (torusMomentum j k)) by linarith).trans_le
    (Finset.single_le_sum (fun i _ => mul_nonneg two_pos.le (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ k))

private theorem sum_laplacian (v : TorusField N) : ∑ x, (laplacian N *ᵥ v) x = 0 := by
  simp only [laplacian_mulVec_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have hp := Equiv.sum_comp (Equiv.addRight (unitSite (N := N) k)) v
  have hm := Equiv.sum_comp (Equiv.subRight (unitSite (N := N) k)) v
  change (∑ x, v (x + unitSite k)) = ∑ x, v x at hp
  change (∑ x, v (x - unitSite k)) = ∑ x, v x at hm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hm, ← Finset.mul_sum]
  ring

private theorem infrared_eigenvector (hIR : InfraredBound.Stmt) (hg : 0 < g) (ho : Even N)
    {ω : ℝ} (hω : 0 < ω) (v : TorusField N) (hv : laplacian N *ᵥ v = (-ω) • v)
    (hi : Integrable (fun φ => (v ⬝ᵥ φ) ^ 2) (torusGibbs N mass g)) :
    (∫ φ, (v ⬝ᵥ φ) ^ 2 ∂torusGibbs N mass g) ≤ ω⁻¹ * ∑ x, v x ^ 2 := by
  have hz := sum_laplacian v
  rw [hv] at hz
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hz
  have hmean := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hω.ne')
  have he : (-laplacian N) *ᵥ (ω⁻¹ • v) = v := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_smul, hv]
    ext x
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hh := hIR g hg N ho mass v (ω⁻¹ • v) hmean he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at hh
  have hquad : v ⬝ᵥ (ω⁻¹ • v) = ω⁻¹ * ∑ x, v x ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hquad] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

/-- At each nonzero momentum on an even torus the wave variance is bounded
above by the inverse symbol of the negative Laplacian. -/
public theorem critical_infrared_modes (hd : DataGibbsIsProbability.Stmt) (hIR : InfraredBound.Stmt)
    (hg : 0 < g) (ho : Even N) {j : TorusSite N} (hj : j ≠ 0) :
    (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g) ≤ (omegaSymbol (torusMomentum j))⁻¹ := by
  let ω := omegaSymbol (torusMomentum j)
  let a (x : TorusSite N) := (waveCoeff j x).re
  let b (x : TorusSite N) := (waveCoeff j x).im
  have hω : 0 < ω := dispersion_pos hj
  have heig (x : TorusSite N) : (∑ y, (laplacian N x y : ℂ) * waveCoeff j y) =
      -(ω : ℂ) * waveCoeff j x := by
    change (∑ y, (laplacian N x y : ℂ) * (((N : ℂ) ^ 2)⁻¹ * formWave j y)) = _
    calc
      _ = ((N : ℂ) ^ 2)⁻¹ * ∑ y, (laplacian N x y : ℂ) * formWave j y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
      _ = _ := by
        rw [laplacian_formWave]
        change ((N : ℂ) ^ 2)⁻¹ * (-(ω : ℂ) * formWave j x) =
          -(ω : ℂ) * (((N : ℂ) ^ 2)⁻¹ * formWave j x)
        ring
  have ha : laplacian N *ᵥ a = (-ω) • a := by
    funext x
    simpa only [a, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re, neg_im, neg_zero, Pi.smul_apply, smul_eq_mul]
      using congrArg Complex.re (heig x)
  have hb : laplacian N *ᵥ b = (-ω) • b := by
    funext x
    simpa only [b, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
      ofReal_re, ofReal_im, zero_mul, add_zero, neg_re, neg_im, neg_zero, Pi.smul_apply, smul_eq_mul]
      using congrArg Complex.im (heig x)
  have hL2 (x : TorusSite N) : MemLp (fun φ : TorusField N => φ x) 2 (torusGibbs N mass g) := by
    apply (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).2
    simpa only [pow_two] using twoPoint_torus_integrable (mass := mass) hd hg x x
  have hi (v : TorusField N) :
      Integrable (fun φ => (v ⬝ᵥ φ) ^ 2) (torusGibbs N mass g) := by
    apply MemLp.integrable_sq
    unfold dotProduct
    exact memLp_finsetSum _ fun i _ => (hL2 i).const_mul _
  have he (φ : TorusField N) : ‖wave j φ‖ ^ 2 = (a ⬝ᵥ φ) ^ 2 + (b ⬝ᵥ φ) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [wave, dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_add, a, b, pow_two]
  have hnorm (x : TorusSite N) : a x ^ 2 + b x ^ 2 = (N : ℝ)⁻¹ ^ 4 := by
    dsimp only [a, b]
    rw [pow_two (waveCoeff j x).re, pow_two (waveCoeff j x).im, ← Complex.normSq_apply,
      Complex.normSq_eq_norm_sq, waveCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul]
    norm_num
  have hsum : (∑ x, a x ^ 2) + ∑ x, b x ^ 2 = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hnorm]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, TorusSite, Fintype.card_pi,
      ZMod.card, Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
    rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne _)), one_pow]
  simp_rw [he]
  rw [integral_add (hi a) (hi b)]
  calc
    _ ≤ ω⁻¹ * ∑ x, a x ^ 2 + ω⁻¹ * ∑ x, b x ^ 2 :=
      add_le_add (infrared_eigenvector hIR hg ho hω a ha (hi a))
        (infrared_eigenvector hIR hg ho hω b hb (hi b))
    _ = ω⁻¹ := by rw [← mul_add, hsum, mul_one]

end Phi44.Proofs
