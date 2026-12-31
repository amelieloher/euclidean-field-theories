module

public import KPZ.Proofs.Foundations.LinearField.Tests
import KPZ.Proofs.Foundations.Flow.Adapted.GaussianMoments
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! From square-integrable Fourier tests to the random Fourier coefficients. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {N : ℝ}

/-- The two real tests used by the real isonormal process. -/
public noncomputable def modeTest (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤)
    (hN : 0 < N) (m : Fin 2 → ℤ) (t : ℝ) (re : Bool) : NoiseSpace l :=
  if re then Complex.reCLM.compLp ((modeProfile_memLp η d hl hlt hN m t).toLp _)
  else Complex.imCLM.compLp ((modeProfile_memLp η d hl hlt hN m t).toLp _)

public theorem modeTest_ae (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤)
    (hN : 0 < N) (m : Fin 2 → ℤ) (t : ℝ) (b : Bool) :
    (modeTest η d hl hlt hN m t b : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure l]
      fun p => if b then (modeProfile η d l N m t p).re else (modeProfile η d l N m t p).im := by
  let f := (modeProfile_memLp η d hl hlt hN m t).toLp _
  have hf := (modeProfile_memLp η d hl hlt hN m t).coeFn_toLp
  cases b
  · filter_upwards [Complex.imCLM.coeFn_compLp f, hf] with p hp hpf
    change (Complex.imCLM.compLp f) p = _
    exact hp.trans (congrArg Complex.im hpf)
  · filter_upwards [Complex.reCLM.coeFn_compLp f, hf] with p hp hpf
    change (Complex.reCLM.compLp f) p = _
    exact hp.trans (congrArg Complex.re hpf)

@[expose] public noncomputable def gain (l : ℝ≥0∞) (N : ℝ) : ℝ :=
  Real.sqrt (l.toReal ^ 2 * (2 * (N * (2 * Real.pi / l.toReal) ^ 2 / 2))⁻¹)

public theorem norm_modeTest_le (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤)
    (hN : 0 < N) (m : Fin 2 → ℤ) (t : ℝ) (b : Bool) :
    ‖modeTest η d hl hlt hN m t b‖ ≤ gain l N * |cutoffCoefficient η d l m| := by
  let a := N * (2 * Real.pi / l.toReal) ^ 2 / 2
  have ha' := ENNReal.toReal_pos hl.ne' hlt.ne
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨H, hH⟩ := pastExp_memLp hl hlt ha t
  have hnorm : ‖H.toLp _‖ = gain l N := by
    change ‖H.toLp _‖ = Real.sqrt (l.toReal ^ 2 * (2 * a)⁻¹)
    rw [← hH, Real.sqrt_sq (norm_nonneg _)]
  let c := |cutoffCoefficient η d l m|
  have hB' : ∀ᵐ p ∂spaceTimeMeasure l,
      ‖modeTest η d hl hlt hN m t b p‖ ≤ ‖(c • H.toLp _) p‖ := by
    filter_upwards [modeTest_ae η d hl hlt hN m t b, H.coeFn_toLp, Lp.coeFn_smul c (H.toLp _)]
      with p hp hH' hs
    rw [hp, hs, Pi.smul_apply, show H.toLp _ p = pastExp a t p.1 from hH',
      smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pastExp_nonneg _ _ _))]
    refine le_trans ?_ (modeProfile_bound η d hl hlt hN m t p)
    cases b
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  calc
    _ ≤ ‖c • H.toLp _‖ := Lp.norm_le_norm_of_ae_le hB'
    _ = _ := by rw [norm_smul, hnorm, Real.norm_of_nonneg (abs_nonneg _), mul_comm]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The coefficient obtained by applying the noise to the real and imaginary tests. -/
@[expose] public noncomputable def modeNoise (η : Mollifier) (d : ℝ) (hl : 0 < l)
    (hlt : l < ⊤) (hN : 0 < N) (ξ : NoiseSpace l → Ω → ℝ)
    (m : Fin 2 → ℤ) (t : ℝ) (ω : Ω) : ℂ :=
  ⟨ξ (modeTest η d hl hlt hN m t true) ω, ξ (modeTest η d hl hlt hN m t false) ω⟩

public theorem measurable_modeNoise (hξ : IsWhiteNoise l ξ P) (η : Mollifier) (d : ℝ)
    (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (m : Fin 2 → ℤ) (t : ℝ) :
    Measurable (modeNoise η d hl hlt hN ξ m t) := by
  change Measurable (fun ω => Complex.equivRealProd.symm
    (ξ (modeTest η d hl hlt hN m t true) ω, ξ (modeTest η d hl hlt hN m t false) ω))
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    ((Noise.measurable_eval hξ _).prodMk (Noise.measurable_eval hξ _))

public theorem modeNoise_norm_bound [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (m : Fin 2 → ℤ) (t : ℝ) :
    eLpNorm (modeNoise η d hl hlt hN ξ m t) q P ≤
      ENNReal.ofReal (2 * gain l N * |cutoffCoefficient η d l m|) *
        eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
  let f := ξ (modeTest η d hl hlt hN m t true)
  let g := ξ (modeTest η d hl hlt hN m t false)
  let w := ENNReal.ofReal (gain l N * |cutoffCoefficient η d l m|)
  let J := eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1)
  have he (b : Bool) : eLpNorm (ξ (modeTest η d hl hlt hN m t b)) q P ≤ w * J := by
    rw [Adapted.eLpNorm_eval hξ]
    gcongr
    exact ENNReal.ofReal_le_ofReal (norm_modeTest_le η d hl hlt hN m t b)
  have hfm : Measurable f := Noise.measurable_eval hξ _
  have hgm : Measurable g := Noise.measurable_eval hξ _
  calc
    _ ≤ eLpNorm (fun ω => |f ω| + |g ω|) q P := by
      apply eLpNorm_mono (measurable_modeNoise hξ η d hl hlt hN m t).aestronglyMeasurable
      intro ω
      rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact Complex.norm_le_abs_re_add_abs_im _
    _ ≤ eLpNorm f q P + eLpNorm g q P := by
      have hn (u : Ω → ℝ) (hu : Measurable u) :
          eLpNorm (fun ω => |u ω|) q P = eLpNorm u q P :=
        eLpNorm_congr_norm_ae (continuous_abs.measurable.comp hu).aestronglyMeasurable
          hu.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => abs_abs (u ω))
      exact (eLpNorm_add_le hq).trans_eq (congrArg₂ (· + ·) (hn f hfm) (hn g hgm))
    _ ≤ w * J + w * J := add_le_add (he true) (he false)
    _ = _ := by
      have hnon : 0 ≤ gain l N * |cutoffCoefficient η d l m| :=
        mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      rw [← add_mul]
      rw [show w + w = ENNReal.ofReal (gain l N * |cutoffCoefficient η d l m| +
          gain l N * |cutoffCoefficient η d l m|) from (ENNReal.ofReal_add hnon hnon).symm]
      congr 2
      ring

/-- All polynomial weights preserve summability of the mode moments. -/
public theorem weighted_modeNoise_norm [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) (j : ℕ) (t : ℝ) :
    (∑' m, ENNReal.ofReal ((1 + ‖angularFrequency l m‖) ^ j) *
        eLpNorm (modeNoise η d hl hlt hN ξ m t) q P) ≤
      ENNReal.ofReal (2 * gain l N * ∑' m, (1 + ‖angularFrequency l m‖) ^ j *
          |cutoffCoefficient η d l m|) * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) ∧
    (∑' m, ENNReal.ofReal ((1 + ‖angularFrequency l m‖) ^ j) *
        eLpNorm (modeNoise η d hl hlt hN ξ m t) q P) < ⊤ := by
  let J := eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1)
  have hJ : J < ⊤ := (memLp_id_gaussianReal' _ hq').eLpNorm_lt_top
  let w (m : Fin 2 → ℤ) := (1 + ‖angularFrequency l m‖) ^ j * |cutoffCoefficient η d l m|
  let K := 2 * gain l N
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hw (m : Fin 2 → ℤ) : 0 ≤ w m := by dsimp only [w]; positivity
  have hsum : Summable w := summable_cutoff η hd hl hlt j
  have hb : (∑' m, ENNReal.ofReal ((1 + ‖angularFrequency l m‖) ^ j) *
      eLpNorm (modeNoise η d hl hlt hN ξ m t) q P) ≤
        ENNReal.ofReal (K * ∑' m, w m) * J := by
    calc
      _ ≤ ∑' m, ENNReal.ofReal (K * w m) * J := by
        apply ENNReal.tsum_le_tsum
        intro m
        have he : ENNReal.ofReal K * ENNReal.ofReal (w m) =
            ENNReal.ofReal ((1 + ‖angularFrequency l m‖) ^ j) *
              ENNReal.ofReal (2 * gain l N * |cutoffCoefficient η d l m|) := by
          rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [K, w]
          ring
        rw [ENNReal.ofReal_mul hK, he, mul_assoc]
        gcongr
        exact modeNoise_norm_bound hξ η d hl hlt hN hq m t
      _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
          (fun m => mul_nonneg hK (hw m)) (hsum.mul_left _), tsum_mul_left]
  exact ⟨hb, hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ)⟩

public theorem memLp_modeNoise [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) (d : ℝ) (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) (m : Fin 2 → ℤ) (t : ℝ) :
    MemLp (modeNoise η d hl hlt hN ξ m t) q P :=
  (modeNoise_norm_bound hξ η d hl hlt hN hq m t).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_id_gaussianReal' _ hq').eLpNorm_lt_top)

/-- Evaluation of the stochastic convolution by its random Fourier series. -/
public theorem noise_profile_hasSum (hξ : IsWhiteNoise l ξ P) (η : Mollifier)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) (t : ℝ) (x : Plane) :
    let h := profile_memLp η hd hd₁ hl hlt hN t x
    ∀ᵐ ω ∂P, HasSum (fun m => (modeNoise η d (lt_of_lt_of_le zero_lt_one hl) hlt hN ξ m t ω *
        character (angularFrequency l m) x).re) (ξ (h.toLp _) ω) := by
  dsimp only
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  let A (m : Fin 2 → ℤ) := character (angularFrequency l m) x
  let B (m : Fin 2 → ℤ) (b : Bool) := modeTest η d hl₀ hlt hN m t b
  let D (m : Fin 2 → ℤ) : NoiseSpace l := (A m).re • B m true - (A m).im • B m false
  let H := (profile_memLp η hd hd₁ hl hlt hN t x).toLp _
  have normD (m : Fin 2 → ℤ) : ‖D m‖ ≤ 2 * gain l N * |cutoffCoefficient η d l m| := by
    have hr := Complex.abs_re_le_norm (A m)
    have hi := Complex.abs_im_le_norm (A m)
    rw [norm_character] at hr hi
    have hb (b : Bool) := norm_modeTest_le η d hl₀ hlt hN m t b
    change ‖(A m).re • B m true - (A m).im • B m false‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hnon : 0 ≤ gain l N * |cutoffCoefficient η d l m| :=
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have h1 := mul_le_mul hr (hb true) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul hi (hb false) (norm_nonneg _) zero_le_one
    linarith only [h1, h2, hnon]
  have hsum : Summable (fun m => ‖D m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) normD
      (Summable.mul_left _ ?_)
    simpa only [one_mul, pow_zero] using summable_cutoff η hd hl₀ hlt 0
  have hen : (∑' m, ‖D m‖ₑ) ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hsum
  have hD (m : Fin 2 → ℤ) : ⇑(D m) =ᵐ[spaceTimeMeasure l] fun p =>
      (modeProfile η d l N m t p * A m).re := by
    filter_upwards [Lp.coeFn_sub ((A m).re • B m true) ((A m).im • B m false),
      Lp.coeFn_smul (A m).re (B m true), Lp.coeFn_smul (A m).im (B m false),
      modeTest_ae η d hl₀ hlt hN m t true, modeTest_ae η d hl₀ hlt hN m t false]
      with p hp hr hi htrue hfalse
    simp only [D, hp, Pi.sub_apply, hr, hi, Pi.smul_apply, smul_eq_mul, B,
      htrue, hfalse, ↓reduceIte, Bool.false_eq_true, Complex.mul_re]
    ring
  have hH : (∑' m, D m) = H := by
    apply Lp.ext
    filter_upwards [Lp.hasSum_coeFn_tsum hen, ae_all_iff.2 hD,
      (profile_memLp η hd hd₁ hl hlt hN t x).coeFn_toLp] with p hp hpoint hH'
    have h := Complex.reCLM.hasSum (profile_hasSum η hd hd₁ hl hlt hN t x p)
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
    exact (hp.congr_fun (fun i => (hpoint i).symm)).unique h |>.trans hH'.symm
  let W := (Noise.whiteNoiseToL2 hξ).toContinuousLinearMap
  have hes : (∑' m, ‖W (D m)‖ₑ) ≠ ⊤ := by
    simpa only [W, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.enorm_map] using hen
  have hWH : (∑' m, W (D m)) = W H := by
    rw [← hH, W.map_tsum hsum.of_norm]
  have hWD (m : Fin 2 → ℤ) : ⇑(W (D m)) =ᵐ[P] fun ω =>
      (modeNoise η d hl₀ hlt hN ξ m t ω * A m).re := by
    rw [show W (D m) = (A m).re • W (B m true) - (A m).im • W (B m false) by
      simp only [D, map_sub, map_smul]]
    filter_upwards [Lp.coeFn_sub ((A m).re • W (B m true)) ((A m).im • W (B m false)),
      Lp.coeFn_smul (A m).re (W (B m true)), Lp.coeFn_smul (A m).im (W (B m false)),
      Noise.whiteNoiseToL2_ae_eval hξ (B m true), Noise.whiteNoiseToL2_ae_eval hξ (B m false)]
      with ω hω hr hi htrue hfalse
    change W (B m true) ω = ξ (B m true) ω at htrue
    change W (B m false) ω = ξ (B m false) ω at hfalse
    rw [hω]
    simp only [Pi.sub_apply, hr, hi, Pi.smul_apply, smul_eq_mul, htrue, hfalse]
    change _ = (Complex.mk (ξ (B m true) ω) (ξ (B m false) ω) * A m).re
    rw [Complex.mul_re]
    dsimp only
    ring
  filter_upwards [Lp.hasSum_coeFn_tsum hes, ae_all_iff.2 hWD,
    Noise.whiteNoiseToL2_ae_eval hξ H] with ω hω hpoint hvalue
  rw [hWH] at hω
  have hh := hω.congr_fun (fun i => (hpoint i).symm)
  rw [show W H ω = ξ H ω from hvalue] at hh
  exact hh

end KPZ.Foundations.LinearField
