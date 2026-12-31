module

public import KPZ.Proofs.Foundations.LinearField.HeightSeries
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2

/-! Opposite tests are complex conjugates, making the reconstructed series real. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

public theorem cutoffCoefficient_neg (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (m : Fin 2 → ℤ) :
    cutoffCoefficient η d l (-m) = cutoffCoefficient η d l m := by
  simp only [cutoffCoefficient, frequency_neg, smul_neg, cosineTransform, inner_neg_left, Real.cos_neg]

public theorem modeProfile_neg (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (N : ℝ)
    (m : Fin 2 → ℤ) (t : ℝ) (p : ℝ × Plane) :
    modeProfile η d l N (-m) t p = star (modeProfile η d l N m t p) := by
  classical
  by_cases hm : m = 0
  · simp [modeProfile, hm]
  · change _ = (starRingEnd ℂ) _
    simp only [modeProfile, hm, neg_eq_zero, ↓reduceIte, frequency_neg, norm_neg,
      cutoffCoefficient_neg, neg_neg, map_mul, character_neg_left,
      starRingEnd_apply, star_star]
    have hr (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
    rw [hr, hr]

public theorem modeNoise_neg_ae (hξ : IsWhiteNoise l ξ P) (η : Mollifier) (d : ℝ)
    (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (t : ℝ) (m : Fin 2 → ℤ) :
    modeNoise η d hl hlt hN ξ (-m) t =ᵐ[P] fun ω => star (modeNoise η d hl hlt hN ξ m t ω) := by
  let B (m : Fin 2 → ℤ) (b : Bool) := modeTest η d hl hlt hN m t b
  have hre : B (-m) true = B m true := by
    apply Lp.ext
    filter_upwards [modeTest_ae η d hl hlt hN (-m) t true, modeTest_ae η d hl hlt hN m t true]
      with p hp hq
    simp only [B, hp, hq, ↓reduceIte, modeProfile_neg]
    rfl
  have him : B (-m) false = -B m false := by
    apply Lp.ext
    filter_upwards [modeTest_ae η d hl hlt hN (-m) t false, modeTest_ae η d hl hlt hN m t false,
      Lp.coeFn_neg (B m false)] with p hp hq hn
    simp only [B, hp, hn, Pi.neg_apply, hq, Bool.false_eq_true, ↓reduceIte, modeProfile_neg]
    rfl
  have hminus : ∀ᵐ ω ∂P, ξ (B (-m) false) ω = -ξ (B m false) ω := by
    let W := Noise.whiteNoiseToL2 hξ
    filter_upwards [Noise.whiteNoiseToL2_ae_eval hξ (B (-m) false),
      Noise.whiteNoiseToL2_ae_eval hξ (B m false), Lp.coeFn_neg (W (B m false))] with ω hp hq hn
    change W (B (-m) false) ω = _ at hp
    change W (B m false) ω = _ at hq
    rw [him, map_neg, hn, Pi.neg_apply, hq] at hp
    rw [him]
    exact hp.symm
  filter_upwards [hminus] with ω hω
  apply Complex.ext
  · change ξ (B (-m) true) ω = (star (modeNoise η d hl hlt hN ξ m t ω)).re
    rw [hre]
    rfl
  · change ξ (B (-m) false) ω = (star (modeNoise η d hl hlt hN ξ m t ω)).im
    exact hω

/-- The absolutely convergent complex series of conjugate coefficients has real value. -/
public theorem complex_height_series_ae [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) (t : ℝ) :
    let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
    ∀ᵐ ω ∂P, (∀ j : ℕ, Summable (fun m =>
      (1 + ‖angularFrequency l m‖) ^ j * ‖modeNoise η d hl₀ hlt hN ξ m t ω‖)) ∧
      ∀ x, HasSum (fun m => modeNoise η d hl₀ hlt hN ξ m t ω * character (angularFrequency l m) x)
        (stationaryHeatHeight η d N ξ t ω x : ℂ) := by
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  filter_upwards [height_series_ae hξ η hd hd₁ hl hlt hN t,
    ae_weighted_modeNoise_summable hξ η hd hl₀ hlt hN t,
    ae_all_iff.2 (fun m => modeNoise_neg_ae hξ η d hl₀ hlt hN t m)] with ω hω hs hn
  refine ⟨hs, fun x => ?_⟩
  let F (m : Fin 2 → ℤ) :=
    modeNoise η d hl₀ hlt hN ξ m t ω * character (angularFrequency l m) x
  have hsum : Summable F := Summable.of_norm (by
    simpa only [F, norm_mul, norm_character, mul_one, pow_zero, one_mul] using hs 0)
  have he (m : Fin 2 → ℤ) : F (-m) = star (F m) := by
    simp only [F, hn, frequency_neg, character_neg_left]
    exact (map_mul (starRingEnd ℂ) _ _).symm
  have hstar : star (∑' m, F m) = ∑' m, F m := by
    change Complex.conjCLE (∑' m, F m) = _
    rw [Complex.conjCLE.map_tsum]
    simp_rw [show ∀ m, Complex.conjCLE (F m) = F (-m) from fun m => (he m).symm]
    exact (Equiv.neg (Fin 2 → ℤ)).tsum_eq F
  have hre := Complex.reCLM.map_tsum hsum
  change HasSum F _
  have hv : (∑' m, F m) = (stationaryHeatHeight η d N ξ t ω x : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hω x]
      exact hre
    · have him := congrArg Complex.im hstar
      rw [Complex.ofReal_im]
      change -(∑' m, F m).im = (∑' m, F m).im at him
      linarith
  rw [← hv]
  exact hsum.hasSum

end KPZ.Foundations.LinearField
