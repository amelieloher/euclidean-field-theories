module

public import SigmaModel.Proofs.Spin.Source.GaussianRemainder
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Gaussian polynomial moments and truncation errors for L3683–L3687. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinSource SpinContraction
open scoped ENNReal NNReal

private theorem eLpNorm_of_integral_pow {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (f : Ω → E)
    (hf : AEStronglyMeasurable f μ) {p : ℕ} (hp : 0 < p)
    (hi : Integrable (fun z => ‖f z‖^p) μ) {A : ℝ} (hA : 0 ≤ A)
    (h : (∫ z, ‖f z‖^p ∂μ) ≤ A^p) :
    eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal A := by
  have hp' : (p : ℝ≥0) ≠ 0 := by exact_mod_cast hp.ne'
  have H := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => pow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_pow hA] at H
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at H
  have he : eLpNorm f (p : ℝ≥0∞) μ ^ p = ∫⁻ z, ‖f z‖ₑ ^ p ∂μ := by
    simpa only [ENNReal.rpow_natCast, ENNReal.coe_natCast, NNReal.coe_natCast] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (p:ℝ≥0)) hp' hf
  rw [← he] at H
  exact (ENNReal.rpow_le_rpow_iff (show 0 < (p : ℝ) by exact_mod_cast hp)).mp
    (by simpa only [ENNReal.rpow_natCast] using H)

/-- Gaussian moments for polynomially bounded functions and superpolynomial
smallness for functions supported outside the chart radius. -/
theorem gaussian_tail_norms (K : ℝ) (hK : 1 ≤ K) (m h p q : ℕ)
    (hp : 0 < p) (hm : 0 < m) :
    ∃ C b₀ : ℝ, ∃ d : ℕ, 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
      ∀ {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
        (P : Matrix I I ℝ) (u : I → ℝ),
        P.PosSemidef → (∀ i, P i i ≤ K) → (∀ i, |u i| ≤ K*σ^12) →
        (Fintype.card I : ℝ) ≤ K*σ^20 →
        ∀ f : (I → ℝ) → E, AEStronglyMeasurable f (gaussianCoords u P) →
        (∀ z, ‖f z‖ ≤ K*σ^h*(1+‖z‖)^m) →
        eLpNorm f (p : ℝ≥0∞) (gaussianCoords u P) ≤ ENNReal.ofReal (C*σ^d) ∧
        ((∀ z, ‖z‖ ≤ σ^16 → f z = 0) →
          eLpNorm f (p : ℝ≥0∞) (gaussianCoords u P) ≤ ENNReal.ofReal (spinNoise b^q)) := by
  let K₁ := (2*K)^(p*(m+1))
  let d := p*(h+16*m)
  have hK₁ : 1 ≤ K₁ := one_le_pow₀ (by linarith)
  have hKK₁ : K ≤ K₁ := by
    have h := le_self_pow₀ (show 1 ≤ 2*K by linarith)
      (show p*(m+1) ≠ 0 by positivity)
    linarith
  obtain ⟨ba,hba,Ha⟩ := gaussian_integrated_remainder K₁ hK₁ (m*p) d 0 (by positivity)
  obtain ⟨bt,hbt,Ht⟩ := gaussian_integrated_remainder K₁ hK₁ (m*p) d (p*q+1)
    (by positivity)
  obtain ⟨bs,hbs,Hs⟩ := noise_mul_log_pow_small d (ε := (K₁+1)⁻¹) (by positivity)
  refine ⟨K₁+1,max ba (max bt bs),d,by positivity,hba.trans_le (le_max_left _ _),?_⟩
  intro b σ hb hσ hσ' I E _ _ _ P u hP hdiag hu hcard f hf hglobal
  have hb₁ : 1 < b := hba.trans_le ((le_max_left _ _).trans hb)
  have hσ₁ : 1 ≤ σ := by linarith [Real.log_nonneg hb₁.le]
  have hσ₀ : 0 ≤ σ := zero_le_one.trans hσ₁
  have hg : 0 < spinNoise b := by
    unfold spinNoise; exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  let μ := gaussianCoords u P
  let F := fun z => ‖f z‖^p
  have hf₁ : AEStronglyMeasurable F μ := hf.norm.pow _
  have hf₀ (z) : 0 ≤ F z := by positivity
  have hF (z) : F z ≤ K₁*σ^d*(1+‖z‖)^(m*p) := by
    calc
      _ ≤ (K*σ^h*(1+‖z‖)^m)^p := pow_le_pow_left₀ (norm_nonneg _) (hglobal z) _
      _ = K^p*σ^(h*p)*(1+‖z‖)^(m*p) := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
      _ ≤ _ := by
        gcongr
        · calc
            K^p ≤ (2*K)^p := pow_le_pow_left₀ (by positivity) (by linarith) _
            _ ≤ K₁ := pow_le_pow_right₀ (by linarith : 1 ≤ 2*K)
              (Nat.le_mul_of_pos_right _ (by omega))
        · dsimp [d]
          nlinarith
  have hlocal (z) (hz : ‖z‖ ≤ σ^16) : F z ≤ K₁*spinNoise b^0*σ^d := by
    have hh : 1+‖z‖ ≤ 2*σ^16 := by linarith [one_le_pow₀ hσ₁ (n := 16)]
    rw [pow_zero,mul_one]
    calc
      _ ≤ (K*σ^h*(1+‖z‖)^m)^p := pow_le_pow_left₀ (norm_nonneg _) (hglobal z) _
      _ ≤ (K*σ^h*(2*σ^16)^m)^p := by gcongr
      _ = (K*2^m)^p*σ^d := by
        dsimp [d]
        simp only [mul_pow, ← pow_mul, Nat.mul_add, Nat.mul_comm p h,
          Nat.mul_comm p (16*m), pow_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [show K₁ = ((2*K)^(m+1))^p by dsimp [K₁]; rw [← pow_mul,Nat.mul_comm p]]
        apply pow_le_pow_left₀ (by positivity)
        rw [pow_succ,mul_pow]
        have hKp : 1 ≤ K^m := one_le_pow₀ hK
        calc
          K*2^m ≤ (2*K)*2^m := by gcongr; linarith
          _ ≤ (2*K)*2^m*K^m := le_mul_of_one_le_right (by positivity) hKp
          _ = _ := by ring
  have hdiag' : ∀ i, P i i ≤ K₁ := fun i => (hdiag i).trans hKK₁
  have hu' : ∀ i, |u i| ≤ K₁*σ^12 := fun i => (hu i).trans (by gcongr)
  have hcard' : (Fintype.card I : ℝ) ≤ K₁*σ^20 := hcard.trans (by gcongr)
  obtain ⟨hi,hmom⟩ := Ha b σ ((le_max_left _ _).trans hb) hσ hσ' P u hP
    hdiag' hu' hcard' F hf₁ hf₀ hF hlocal
  have hA : 1 ≤ (K₁+1)*σ^d := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ hσ₁)
  have hmom' : (∫ z, F z ∂μ) ≤ ((K₁+1)*σ^d)^p := by
    refine hmom.trans ?_
    rw [pow_zero,mul_one]
    exact le_self_pow₀ hA hp.ne'
  refine ⟨eLpNorm_of_integral_pow μ f hf hp hi (by positivity) hmom',?_⟩
  intro hzero
  have hlocal' (z) (hz : ‖z‖ ≤ σ^16) :
      F z ≤ K₁*spinNoise b^(p*q+1)*σ^d := by
    simp only [F,hzero z hz,norm_zero,zero_pow hp.ne']
    positivity
  obtain ⟨hi',hmom'⟩ := Ht b σ ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
    hσ hσ' P u hP hdiag' hu' hcard' F hf₁ hf₀ hF hlocal'
  have hsmall := Hs b σ ((le_max_right _ _).trans ((le_max_right _ _).trans hb)) hσ₀ hσ'
  have hkpos : 0 < K₁+1 := by positivity
  have hsmall' : (K₁+1)*(spinNoise b*σ^d) ≤ 1 :=
    (le_inv_mul_iff₀ hkpos).mp (by simpa only [mul_one] using hsmall)
  refine eLpNorm_of_integral_pow μ f hf hp hi' (by positivity) (hmom'.trans ?_)
  rw [pow_add,pow_one,←pow_mul,Nat.mul_comm q p]
  calc
    _ = (K₁+1)*(spinNoise b*σ^d)*spinNoise b^(p*q) := by ring
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_right hsmall' (by positivity : 0 ≤ spinNoise b^(p*q))

/-- Any bounded tilt of a probability measure has bounded density, including
singular Gaussian measures with deterministic coordinates. -/
theorem bounded_tilt_measure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Ω → ℝ) (hW : Measurable W)
    (h : ∀ z, |W z| ≤ 1) :
    μ.tilted (fun z => -W z) ≤ ENNReal.ofReal (Real.exp 2) • μ := by
  let ρ (z : Ω) := Real.exp (-W z)
  have hu (z : Ω) : ρ z ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (h z))
  have hl (z : Ω) : Real.exp (-1) ≤ ρ z :=
    Real.exp_le_exp.mpr (by linarith [(le_abs_self (W z)).trans (h z)])
  have hi : Integrable ρ μ := Integrable.of_bound hW.neg.exp.aestronglyMeasurable
    (Real.exp 1) (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hu z)
  let Z := ∫ z, ρ z ∂μ
  have hZ : Real.exp (-1) ≤ Z := by
    simpa using integral_mono (integrable_const (Real.exp (-1))) hi hl
  have hd (z : Ω) : ρ z/Z ≤ Real.exp 2 := by
    apply (div_le_iff₀ ((Real.exp_pos _).trans_le hZ)).2
    calc
      _ ≤ Real.exp 1 := hu z
      _ = Real.exp 2 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [tilted_apply' _ _ hs]
  change (∫⁻ z in s, ENNReal.ofReal (ρ z/Z) ∂μ) ≤ _
  exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hd z)).trans_eq
    (by rw [lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul])

end SigmaModel.SpinSameAncestor
