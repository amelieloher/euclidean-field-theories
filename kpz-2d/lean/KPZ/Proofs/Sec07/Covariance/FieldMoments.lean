module

public import KPZ.Statements.Foundations.LinearField
import KPZ.Proofs.Sec07.Covariance.TestPairing
import KPZ.Proofs.Sec07.Covariance.RandomSeries
import KPZ.Proofs.Sec07.Covariance.Series

/-! The covariance calculation for the unit-strength directional test. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Covariance

private theorem frequency_ne_zero {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {m : Fin 2 → ℤ} (hm : m ≠ 0) : angularFrequency l m ≠ 0 := by
  intro hk
  apply hm
  funext i
  have hh := congrArg (fun x : Plane => x i) hk
  change (2 * Real.pi / l.toReal) * (m i : ℝ) = 0 at hh
  exact_mod_cast (mul_eq_zero.mp hh).resolve_left (div_pos (by positivity)
    (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne)).ne'

private theorem frequency_zero (l : ℝ≥0∞) : angularFrequency l 0 = 0 := by
  ext i
  simp [angularFrequency, PiLp.smul_apply]

private theorem cosine_neg (f : Plane → ℝ) (k : Plane) :
    cosineTransform f (-k) = cosineTransform f k := by simp [cosineTransform, inner_neg_left]

private theorem testMode_diagonal (η : Mollifier) (ψ : MatrixBump)
    {d N t r : ℝ} (hd : 0 < d) (hN : 0 < N) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (m : Fin 2 → ℤ) :
    let k := angularFrequency l
    let T := angularTransform (directionalTestNumerator η ψ d 0)
    star (T (k m)) * star (T (k (-m))) *
        (if m ≠ 0 then
          ((cosineTransform η (d • k m) ^ 2 / (N * l.toReal ^ 2 * ‖k m‖ ^ 2) *
            Real.exp (-N * ‖k m‖ ^ 2 * |t-r| / 2) : ℝ) : ℂ)
        else 0) =
      (((1 / N) * (l.toReal ^ 2)⁻¹ * directionalSpectrum η ψ d (N * |t-r|) (k m) : ℝ) : ℂ) := by
  intro k T
  by_cases hm : m = 0
  · subst m
    simp [k, frequency_zero, directionalSpectrum]
  have hK := frequency_ne_zero hl hlt hm
  have hL := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  simp only [ite_eq_left hm, T, test_transform η ψ hd, k, frequency_neg, PiLp.neg_apply,
    Complex.ofReal_neg, norm_neg, smul_neg, cosine_neg, star_mul, star_pow, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_neg]
  rw [directionalSpectrum]
  have he : -N * ‖angularFrequency l m‖ ^ 2 * |t - r| / 2 =
      -‖angularFrequency l m‖ ^ 2 * (N * |t - r|) / 2 := by ring
  rw [he]
  have hnn : (‖angularFrequency l m‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hK)
  have hn : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hℓ : (l.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp [hn, hℓ, hnn]
  ring_nf
  simp only [Complex.I_sq, mul_neg_one, neg_mul, neg_neg]

@[expose] public def unitDirectionalTest (η : Mollifier) (ψ : MatrixBump) (d N : ℝ)
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  ∫ x in cell l, periodize l (directionalTestNumerator η ψ d 0) x *
    stationaryHeatHeight η d N ξ t ω x

public theorem unitDirectionalTest_moments (h1 : Foundations.StationaryHeatFourierModes.Stmt)
    (η : Mollifier) (ψ : MatrixBump) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (hlt : l < ⊤) {d N : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hN : 0 < N) :
    let F := unitDirectionalTest η ψ d N ξ
    (∀ t, MemLp (F t) 2 P ∧ ∫ ω, F t ω ∂P = 0) ∧
    ∀ t r, (∫ ω, F t ω * F r ω ∂P) =
      (1 / N) * directionalCovariance η ψ d l (N * |t-r|) := by
  intro F
  let L := stationaryHeatHeight η d N ξ
  let X (m : Fin 2 → ℤ) (t : ℝ) (ω : Ω) :=
    cellCoeff l (fun x => (L t ω x : ℂ)) m
  let a (m : Fin 2 → ℤ) := star (angularTransform (directionalTestNumerator η ψ d 0) (angularFrequency l m))
  let Y (t : ℝ) (m : Fin 2 → ℤ) (ω : Ω) := a m * X m t ω
  let G (t : ℝ) (ω : Ω) : ℂ := F t ω
  have hxForm (m : Fin 2 → ℤ) (t : ℝ) (ω : Ω) :
      X m t ω = (((l.toReal ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x in cell l,
        (L t ω x : ℂ) * Complex.exp (-(⟪angularFrequency l m, x⟫_ℝ : ℂ) * Complex.I) := by
    simp only [X, cellCoeff, phase, inner_neg_left, Complex.ofReal_neg]
  have hmode := h1 η Ω P l ξ hξ hl hlt d hd N hN
  obtain ⟨_, hxMean, _, hxCov, hxLp, _⟩ := hmode
  have hxM (m : Fin 2 → ℤ) (s : ℝ) : ∫ ω, X m s ω ∂P = 0 := by
    simpa only [hxForm] using (hxMean m s).1
  obtain ⟨hxP, hxS, hxT⟩ := hxLp 2 (by norm_num) 0
  have hxP' (s : ℝ) (m : Fin 2 → ℤ) : MemLp (X m s) 2 P := by
    rw [funext (hxForm m s)]
    simpa only [ENNReal.ofReal_ofNat] using hxP s m
  have hxS' : ∀ s, (∑' m, eLpNorm (X m s) 2 P) < ⊤ := by
    intro s
    have hr (m : Fin 2 → ℤ) : eLpNorm (X m s) 2 P = eLpNorm (X m 0) 2 P := by
      rw [funext (hxForm m s), funext (hxForm m 0)]
      simpa only [ENNReal.ofReal_ofNat] using hxT m s
    simp_rw [hr, funext (hxForm _ 0)]
    simpa only [pow_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat] using hxS
  have hyP (s : ℝ) (m : Fin 2 → ℤ) : MemLp (Y s m) 2 P :=
    (hxP' s m).const_smul (a m)
  obtain ⟨B, _, hB⟩ := test_mode_bounded η ψ hd.1
  have hyS (s : ℝ) : (∑' m, eLpNorm (Y s m) 2 P) < ⊤ :=
    weighted_sum_eLpNorm_lt_top (fun m => hB (angularFrequency l m)) (hxS' s)
  have hyG (s : ℝ) : ∀ᵐ ω ∂P, HasSum (fun m => Y s m ω) (G s ω) :=
    Eventually.of_forall fun ω => test_pairing_hasSum η ψ hd.1 hd.2 hl hlt (L s ω).continuous
  have hG (s : ℝ) : MemLp (G s) 2 P := memLp_of_hasSum_two (hyP s) (hyS s) (hyG s)
  constructor
  · intro s
    refine ⟨Complex.reCLM.comp_memLp' (hG s), ?_⟩
    have h := integral_mul_hasSum_two (hyP s) (hyS s) (hyG s)
      (Z := fun _ => (1 : ℂ)) (memLp_const 1)
    simp only [mul_one] at h
    have hh (m : Fin 2 → ℤ) : ∫ ω, Y s m ω ∂P = 0 := by
      change (∫ ω, a m * X m s ω ∂P) = 0
      rw [integral_const_mul, hxM, mul_zero]
    rw [tsum_congr hh, tsum_zero] at h
    change (∫ ω, (F s ω : ℂ) ∂P) = 0 at h
    exact Complex.ofReal_eq_zero.mp (by simpa only [integral_complex_ofReal] using h)
  · intro t r
    have h := integral_mul_hasSum_two (hyP t) (hyS t) (hyG t) (hG r)
    have hh (m : Fin 2 → ℤ) : (∫ ω, Y t m ω * G r ω ∂P) =
        ∑' n, ∫ ω, Y t m ω * Y r n ω ∂P := by
      simpa only [mul_comm] using integral_mul_hasSum_two (hyP r) (hyS r) (hyG r) (hyP t m)
    rw [tsum_congr hh] at h
    have hdiag (m n : Fin 2 → ℤ) : (∫ ω, Y t m ω * Y r n ω ∂P) =
        a m * a n * (∫ ω, X m t ω * X n r ω ∂P) := by
      simp only [Y, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by ring
    simp_rw [hdiag] at h
    have hC (m n : Fin 2 → ℤ) : (∫ ω, X m t ω * X n r ω ∂P) =
        if m ≠ 0 ∧ n = -m then
          ((cosineTransform η (d • angularFrequency l m) ^ 2 /
            (N * l.toReal ^ 2 * ‖angularFrequency l m‖ ^ 2) *
            Real.exp (-N * ‖angularFrequency l m‖ ^ 2 * |t - r| / 2) : ℝ) : ℂ)
        else 0 := by
      simpa only [hxForm] using (hxCov m n t r).2
    have hsum (m : Fin 2 → ℤ) :
        (∑' n, a m * a n * (∫ ω, X m t ω * X n r ω ∂P)) =
          (((1 / N) * (l.toReal ^ 2)⁻¹ * directionalSpectrum η ψ d (N * |t-r|)
            (angularFrequency l m) : ℝ) : ℂ) := by
      rw [tsum_eq_single (-m)]
      · rw [hC]
        simpa only [and_true, a] using testMode_diagonal η ψ hd.1 hN hl hlt (t := t) (r := r) m
      · intro n hn
        rw [hC, ite_eq_right (fun h => hn h.2), mul_zero]
    rw [tsum_congr hsum] at h
    have hcast : ((∫ ω, F t ω * F r ω ∂P : ℝ) : ℂ) =
        ∫ ω, G t ω * G r ω ∂P := by
      simp only [G, ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [← hcast, ← Complex.ofReal_tsum, tsum_mul_left] at h
    rw [directionalCovariance, ite_eq_right hlt.ne, ← mul_assoc]
    exact Complex.ofReal_injective h

end KPZ.Covariance
