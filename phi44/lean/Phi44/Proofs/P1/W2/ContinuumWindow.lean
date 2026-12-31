module

public import Phi44.Proofs.P1.W2.PeriodicWindow
import Phi44.Proofs.P1.W2.CellPhase
import Phi44.Proofs.P1.W2.Dispersion
import Phi44.Proofs.P1.W2.Multiplier
import Phi44.Proofs.P1.W2.Radial
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Real.Pi.Bounds

/-! The deterministic Fourier kernel estimate for the common-noise comparison
of the lattice and continuum free fields, paper lines 3397–3403. -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "Torus" => UnitAddTorus (Fin 4)

@[expose] def scaledMomentum (R : ℝ) (q : E) : E := R⁻¹ • q

private theorem base_norm {R : ℝ} (hR : 0 < R) (q : E) :
    euclidNorm (ofLp (scaledMomentum R q)) = ‖q‖ / R := by
  have h (x : E) : euclidNorm (ofLp x) = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, euclidNorm]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [h, scaledMomentum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm]

private theorem base_smul {R : ℝ} (hR : 0 < R) (q : E) : R • scaledMomentum R q = q := by
  rw [scaledMomentum, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

private theorem zone_of_norm {q : E} (hq : ‖q‖ ≤ Real.pi) : ofLp q ∈ brillouinZone := by
  have h (i : Fin 4) := abs_le.mp ((PiLp.norm_apply_le (p := 2) q i).trans hq)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private theorem norm_le_zone {q : E} (hq : ofLp q ∈ brillouinZone) : ‖q‖ ≤ 2 * Real.pi := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    _ ≤ ∑ _ : Fin 4, Real.pi ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (abs_le.mpr ⟨hq.1 i, hq.2 i⟩) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- The modulation difference with unit stiffness. The continuum term is
present throughout frequency space; the lattice term is supported on the
scaled Brillouin zone. -/
@[expose] def commonNoiseModulation (R : ℝ) (q : E) (t : Torus) : ℂ :=
  open Classical in
  if ofLp (scaledMomentum R q) ∈ brillouinZone then
    (Real.sqrt (R ^ 2 * latticeSymbol (ofLp (scaledMomentum R q))))⁻¹ •
      periodicPhase (ofLp (-(scaledMomentum R q))) t - (‖q‖⁻¹ : ℝ) • (1 : ℂ)
  else -(‖q‖⁻¹ : ℝ) • (1 : ℂ)

/-- The unit-stiffness Fourier wave of the difference coupled through common
white noise, expressed in the coordinates (x=2pi z). -/
@[expose] def commonNoiseWave (R : ℝ) (q z : E) : ℂ :=
  angularModulatedWave R (scaledMomentum R q) (commonNoiseModulation R q) z

private theorem periodicPhase_angle (p : Fin 4 → ℝ) (t : Torus) :
    ∃ a : ℝ, |a| ≤ 2 * euclidNorm p ∧ periodicPhase p t = Complex.exp (Complex.I * (a : ℂ)) := by
  let x (i : Fin 4) := (AddCircle.equivIco 1 0 (t i) : ℝ)
  have he : (fun i => (x i : UnitAddCircle)) = t := funext fun _ => AddCircle.coe_equivIco
  refine ⟨cellPhase 1 p x, ?_, ?_⟩
  · simpa only [div_one] using cellPhase_abs_le zero_lt_one p x
  · rw [← he, periodicPhase_coe]
    simp only [cellPhase, one_mul, div_one]

private theorem measurable_commonNoiseModulation (R : ℝ) (q : E) :
    Measurable (commonNoiseModulation R q) := by
  classical
  unfold commonNoiseModulation
  by_cases h : ofLp (scaledMomentum R q) ∈ brillouinZone
  · simp_rw [ite_eq_left h]
    exact ((measurable_periodicPhase (ofLp (-(scaledMomentum R q)))).const_smul
      ((Real.sqrt (R ^ 2 * latticeSymbol (ofLp (scaledMomentum R q))))⁻¹)).sub measurable_const
  · simp_rw [ite_eq_right h]
    exact measurable_const

/-- The periodic modulation obeys the uniform pointwise majorant of
paper line 3401, including the region outside the scaled zone. -/
theorem commonNoiseModulation_bound :
    ∃ K > (0 : ℝ), ∀ R : ℝ, 1 ≤ R → ∀ (q : E) (t : Torus),
      ‖commonNoiseModulation R q t‖ ≤ K * min R⁻¹ ‖q‖⁻¹ := by
  obtain ⟨C, hC, h⟩ := modulatedInverseSqrtDifference
    (show 0 < 2 / Real.pi by positivity) (show 0 ≤ 2 * Real.pi by positivity)
  refine ⟨C + 1, by positivity, fun R hR q t => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  by_cases hz : q = 0
  · subst q
    simp [commonNoiseModulation, scaledMomentum, latticeSymbol, brillouinZone, min_eq_right (inv_nonneg.mpr hR₀.le)]
  let r := ‖q‖
  let p := ofLp (scaledMomentum R q)
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hp : euclidNorm p = r / R := base_norm hR₀ q
  by_cases hzone : p ∈ brillouinZone
  · have hband : r ≤ (2 * Real.pi) * R := by
      have hh := norm_le_zone hzone
      rw [scaledMomentum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)] at hh
      exact (inv_mul_le_iff₀ hR₀).1 hh |>.trans_eq (mul_comm _ _)
    have hd : (2 / Real.pi * r) ^ 2 ≤ R ^ 2 * latticeSymbol p := by
      have hh := mul_le_mul_of_nonneg_left (normSq_le_latticeSymbol hzone) (sq_nonneg R)
      rw [hp] at hh
      convert hh using 1
      field_simp
      ring
    have he : |R ^ 2 * latticeSymbol p - r ^ 2| ≤ r ^ 4 / R ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left (latticeSymbol_quartic p) (sq_nonneg R)
      rw [← abs_of_nonneg (sq_nonneg R), ← abs_mul, hp] at hh
      rw [abs_of_nonneg (sq_nonneg R)] at hh
      convert hh using 1 <;> field_simp
    obtain ⟨θ, hθ, hpθ⟩ := periodicPhase_angle (ofLp (-(scaledMomentum R q))) t
    have hph : |θ| ≤ 2 * r / R := by
      have hh : euclidNorm (ofLp (-(scaledMomentum R q))) = euclidNorm p := by
        simp only [p, euclidNorm, PiLp.neg_apply, neg_sq]
      rw [hh, hp, ← mul_div_assoc] at hθ
      exact hθ
    have hmod := h hR₀ hr hband hd he hph
    rw [mul_comm (θ : ℂ) Complex.I] at hmod
    have hb : ‖commonNoiseModulation R q t‖ ≤ C * min R⁻¹ r⁻¹ := by
      rw [commonNoiseModulation, ite_eq_left hzone, hpθ]
      exact hmod
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  · have hlarge : R ≤ r := by
      by_contra! hsmall
      have hn : ‖scaledMomentum R q‖ ≤ Real.pi := by
        rw [scaledMomentum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)]
        exact (inv_mul_le_iff₀ hR₀).mpr (hsmall.le.trans
          (le_mul_of_one_le_right hR₀.le (by linarith [Real.pi_gt_three])))
      exact hzone (zone_of_norm hn)
    rw [commonNoiseModulation, ite_eq_right hzone, norm_smul, norm_one, mul_one, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), min_eq_right (inv_anti₀ hR₀ hlarge)]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hr.le) (by linarith)

private theorem fourier_wave_const (θ : E → ℂ) (q ξ : E) (c : ℂ) :
    (𝓕 fun z => θ z * (wave q z * c)) ξ = c * (𝓕 θ) (ξ - q) := by
  rw [fourier_as_wave, fourier_as_wave, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  have hw : wave q z * wave (-ξ) z = wave (-(ξ - q)) z := by
    simp only [wave, ← Complex.exp_add, neg_sub, inner_sub_right, inner_neg_right]
    congr 1
    push_cast
    ring
  dsimp only
  calc
    _ = c * (θ z * (wave q z * wave (-ξ) z)) := by ring
    _ = _ := by rw [hw]

private theorem singleWaveWindow (f : 𝓢(E, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B, 0 ≤ B ∧ ∀ (A : E ≃ₗᵢ[ℝ] E) (a : E) (L : ℝ), 1 ≤ L →
      ∀ (q : E) (c : ℂ),
        let θ := fun z : E => f (L⁻¹ • A (z - a))
        (∫⁻ ξ, windowWeight (-s) ξ * ENNReal.ofReal (‖(𝓕 fun z => θ z * (wave q z * c)) ξ‖ ^ 2)) ≤
          ENNReal.ofReal (B * L ^ 4) * (ENNReal.ofReal (‖c‖ ^ 2) * windowWeight (-s) q) := by
  obtain ⟨B, hB, h⟩ := localizedFourierWindow f hs
  refine ⟨B, hB, fun A a L hL q c => ?_⟩
  have hh := h (ι := Unit) (fun _ => c) (fun _ => q) Summable.of_finite
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) A a L hL
  simpa only [fourier_wave_const, tsum_fintype, Finset.univ_unique, Finset.sum_singleton] using hh

private theorem continuum_bracket {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (1 + r ^ 2) ^ (-s) ≤ 2 ^ s * (1 + r) ^ (-2 * s) := by
  have h : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith only [sq_nonneg (r - 1)]
  have he := Real.rpow_le_rpow_of_nonpos (show 0 < (1 + r) ^ 2 by positivity) h (neg_nonpos.mpr hs)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ 1 + r), Nat.cast_ofNat,
    ← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_comm, mul_neg, ← neg_mul] at he
  exact he

/-- The window bound at a fixed noise frequency. -/
theorem continuumDifferenceWindow_pointwise (f : 𝓢(E, ℂ)) (hf : HasCompactSupport (⇑f : E → ℂ))
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ H ≥ (0 : ℝ), ∃ K > (0 : ℝ), ∀ (A : E ≃ₗᵢ[ℝ] E) (a : E) (L R : ℝ), 1 ≤ L → 1 ≤ R →
      ∀ q : E, let θ := fun z : E => f (L⁻¹ • A (z - a))
      (∫⁻ ξ, windowWeight (-s) ξ *
        ENNReal.ofReal (‖(𝓕 fun z => θ z * commonNoiseWave R q z) ξ‖ ^ 2)) ≤
        ENNReal.ofReal (H * L ^ 4) *
          (ENNReal.ofReal ((K * min R⁻¹ ‖q‖⁻¹) ^ 2) * windowWeight (-s) q) := by
  obtain ⟨B, hB, hwin⟩ := localizedModulatedWindow f hf hs
  obtain ⟨C, hC, hsingle⟩ := singleWaveWindow f hs
  obtain ⟨K, hK, hmod⟩ := commonNoiseModulation_bound
  let H := B + C + 1
  refine ⟨H, by positivity, K, hK, fun A a L R hL hR q => ?_⟩
  let θ (z : E) := f (L⁻¹ • A (z - a))
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  classical
  by_cases hz : ofLp (scaledMomentum R q) ∈ brillouinZone
  · have h := hwin A a L R hL hR (scaledMomentum R q) hz (commonNoiseModulation R q)
      (measurable_commonNoiseModulation R q) (hmod R hR q)
    rw [base_smul hR₀] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) (pow_nonneg (zero_le_one.trans hL) _))) _)
  · let c : ℂ := -(‖q‖⁻¹ : ℝ) • (1 : ℂ)
    have he (z : E) : commonNoiseWave R q z = wave q z * c := by
      rw [commonNoiseWave, angularModulatedWave, base_smul hR₀, commonNoiseModulation, ite_eq_right hz]
    have h := hsingle A a L hL q c
    simp_rw [he]
    refine h.trans (mul_le_mul ?_ (mul_le_mul_left ?_ _) zero_le zero_le)
    · apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) (by positivity)
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [commonNoiseModulation, ite_eq_right hz, c] using hmod R hR q 0) 2)

/-- The windowed Fourier kernel in the common-noise comparison has squared
integral of order `|Q| R^(2-2s)`. This is the deterministic integrand of the
stochastic isometry in paper line 3403. -/
theorem continuumDifferenceWindow (f : 𝓢(E, ℂ)) (hf : HasCompactSupport (⇑f : E → ℂ))
    {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    ∃ M > (0 : ℝ), ∀ (A : E ≃ₗᵢ[ℝ] E) (a : E) (L R : ℝ), 1 ≤ L → 1 ≤ R →
      let θ := fun z : E => f (L⁻¹ • A (z - a))
      (∫⁻ q : E, ∫⁻ ξ, windowWeight (-s) ξ *
        ENNReal.ofReal (‖(𝓕 fun z => θ z * commonNoiseWave R q z) ξ‖ ^ 2)) ≤
        ENNReal.ofReal (M * L ^ 4 * R ^ (2 - 2 * s)) := by
  have hs₀ : 0 ≤ s := zero_le_one.trans hs.le
  obtain ⟨H, hH, K, hK, hpoint⟩ := continuumDifferenceWindow_pointwise f hf hs₀
  obtain ⟨D, hD, hrad⟩ := continuumRadialBound hs hs'
  let M := (H + 1) * (K ^ 2 * 2 ^ s) * D
  refine ⟨M, by dsimp [M]; positivity, fun A a L R hL hR => ?_⟩
  dsimp only
  let F (q : E) := (1 + ‖q‖) ^ (-2 * s) * min (R⁻¹ ^ 2) (‖q‖⁻¹ ^ 2)
  have hF (q : E) : 0 ≤ F q := by dsimp [F]; positivity
  have he (q : E) : ENNReal.ofReal ((K * min R⁻¹ ‖q‖⁻¹) ^ 2) * windowWeight (-s) q ≤
      ENNReal.ofReal (K ^ 2 * 2 ^ s * F q) := by
    unfold windowWeight F
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    have hmin : (min R⁻¹ ‖q‖⁻¹) ^ 2 = min (R⁻¹ ^ 2) (‖q‖⁻¹ ^ 2) := by
      rcases le_total R⁻¹ ‖q‖⁻¹ with h | h
      · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (by positivity) h 2)]
      · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (by positivity) h 2)]
    rw [hmin]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (K ^ 2 * min (R⁻¹ ^ 2) (‖q‖⁻¹ ^ 2)) * (2 ^ s * (1 + ‖q‖) ^ (-2 * s)) :=
        mul_le_mul_of_nonneg_left (continuum_bracket hs₀ (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hh (q : E) : ENNReal.ofReal (H * L ^ 4) * (ENNReal.ofReal (K ^ 2 * 2 ^ s * F q)) =
      ENNReal.ofReal (H * L ^ 4 * (K ^ 2 * 2 ^ s)) * ENNReal.ofReal (F q) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (lintegral_mono fun q => (hpoint A a L R hL hR q).trans
    ((mul_le_mul_right (he q) _).trans_eq (hh q))).trans ?_
  obtain ⟨hi, hI⟩ := hrad R hR
  rw [lintegral_const_mul _ (by unfold F; fun_prop), ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall hF), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (H * L ^ 4 * (K ^ 2 * 2 ^ s)) * (D * R ^ (2 - 2 * s)) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = H * (L ^ 4 * (K ^ 2 * 2 ^ s) * (D * R ^ (2 - 2 * s))) := by ring
    _ ≤ (H + 1) * (L ^ 4 * (K ^ 2 * 2 ^ s) * (D * R ^ (2 - 2 * s))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by unfold M; ring

/-- The angular continuum wave, with unit stiffness. -/
@[expose] def continuumWave (q z : E) : ℂ := wave q z * ((‖q‖⁻¹ : ℝ) : ℂ)

private theorem measurable_waveFamily : Measurable (fun z : E × E => wave z.1 z.2) := by
  unfold wave
  have hc : Continuous (fun z : E × E => 2 * Real.pi * ⟪z.2, z.1⟫) :=
    (continuous_snd.inner continuous_fst).const_mul _
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hc.measurable).const_mul _)

theorem measurable_continuumWave : Measurable (Function.uncurry continuumWave) :=
  measurable_waveFamily.mul (Complex.continuous_ofReal.measurable.comp (measurable_fst.norm.inv))

theorem measurable_commonNoiseWave (R : ℝ) :
    Measurable (Function.uncurry (commonNoiseWave R)) := by
  classical
  have hq : Measurable (fun q : E => ofLp (scaledMomentum R q)) := by
    unfold scaledMomentum
    exact (PiLp.volume_preserving_ofLp (Fin 4)).measurable.comp (measurable_id.const_smul R⁻¹)
  have hω : Measurable latticeSymbol := by unfold latticeSymbol; fun_prop
  have hs : MeasurableSet {z : E × E | ofLp (scaledMomentum R z.1) ∈ brillouinZone} :=
    (isClosed_Icc.measurableSet : MeasurableSet brillouinZone).preimage (hq.comp measurable_fst)
  let d (q : E) := (Real.sqrt (R ^ 2 * latticeSymbol (ofLp (scaledMomentum R q))))⁻¹
  have hd : Measurable d := (Real.continuous_sqrt.measurable.comp ((hω.comp hq).const_mul _)).inv
  let V (z : E × E) := periodicPhase (ofLp (-(scaledMomentum R z.1)))
    (fun i => (2 * Real.pi * R * z.2 i : UnitAddCircle))
  have hV : Measurable V := by
    simp only [V, periodicPhase_coe]
    have hm : Measurable (fun z : E × E => ∑ i, (-(scaledMomentum R z.1)) i *
        Int.fract (2 * Real.pi * R * z.2 i)) := by
      apply Finset.measurable_sum
      intro i _
      have hqi : Measurable (fun z : E × E => (-(scaledMomentum R z.1)) i) :=
        (((measurable_pi_apply i).comp hq).comp measurable_fst).neg
      have hzi : Measurable (fun z : E × E => z.2 i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable.comp measurable_snd
      exact hqi.mul ((hzi.const_mul (2 * Real.pi * R)).fract)
    exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hm).const_mul _)
  have hm (z : E × E) : commonNoiseWave R z.1 z.2 =
      wave (R • scaledMomentum R z.1) z.2 *
      (Set.piecewise {z : E × E | ofLp (scaledMomentum R z.1) ∈ brillouinZone}
        (fun z => d z.1 • V z - (‖z.1‖⁻¹ : ℝ) • (1 : ℂ))
        (fun z => -(‖z.1‖⁻¹ : ℝ) • (1 : ℂ)) z) := rfl
  change Measurable (fun z : E × E => commonNoiseWave R z.1 z.2)
  simp_rw [hm]
  refine (measurable_waveFamily.comp ((measurable_fst.const_smul R⁻¹ |>.const_smul R).prodMk measurable_snd)).mul ?_
  have hν : Measurable (fun z : E × E => (‖z.1‖⁻¹ : ℝ) • (1 : ℂ)) :=
    measurable_fst.norm.inv.smul measurable_const
  refine (((hd.comp measurable_fst).smul hV).sub hν).piecewise hs ?_
  simp only [neg_smul]
  exact continuous_neg.measurable.comp hν

theorem continuumWave_norm (q z : E) : ‖continuumWave q z‖ = ‖q‖⁻¹ := by
  have hw : ‖wave q z‖ = 1 := by rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [continuumWave, norm_mul, hw, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

private theorem bare_weight_integrable {s : ℝ} (hs : 1 < s) :
    Integrable (fun q : E => ‖q‖⁻¹ ^ 2 * (1 + ‖q‖ ^ 2) ^ (-s)) := by
  have hd : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
  have hm : Measurable (fun q : E => ‖q‖⁻¹ ^ 2 * (1 + ‖q‖ ^ 2) ^ (-s)) := by fun_prop
  have hnear : IntegrableOn (fun q : E => ‖q‖⁻¹ ^ 2 * (1 + ‖q‖ ^ 2) ^ (-s)) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [hd]; norm_num) (by rw [hd]; norm_num) ?_ hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, ← inv_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (neg_nonpos.mpr (zero_le_one.trans hs.le)))
  have hfar : IntegrableOn (fun q : E => ‖q‖⁻¹ ^ 2 * (1 + ‖q‖ ^ 2) ^ (-s)) (Metric.ball 0 1)ᶜ := by
    have hg := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E))
      (r := 2 * s + 2) (by rw [hd]; push_cast; linarith)
    refine (hg.const_mul 2).integrableOn.mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_ball.compl)).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    rw [Real.norm_of_nonneg (by positivity)]
    have he : (1 + ‖x‖ ^ 2) ^ (-(2 * s + 2) / 2) =
        (1 + ‖x‖ ^ 2) ^ (-s) * (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
      congr 1
      ring
    rw [he, inv_pow]
    have hinv : (‖x‖ ^ 2)⁻¹ ≤ 2 * (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [← one_div, ← one_div, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (by ring)
  have h := hnear.union hfar
  rwa [Set.union_compl_self, integrableOn_univ] at h

/-- Finite continuum kernel energy, with a bound on each frequency row. -/
theorem continuumWindowEnergy (f : 𝓢(E, ℂ)) {s : ℝ} (hs : 1 < s)
    (A : E ≃ₗᵢ[ℝ] E) (a : E) {L : ℝ} (hL : 1 ≤ L) :
    let θ := fun z : E => f (L⁻¹ • A (z - a))
    (∀ q : E, (∫⁻ ξ, windowWeight (-s) ξ *
      ‖(𝓕 fun z => θ z * continuumWave q z) ξ‖ₑ ^ 2) < ⊤) ∧
    (∫⁻ q : E, ∫⁻ ξ, windowWeight (-s) ξ *
      ‖(𝓕 fun z => θ z * continuumWave q z) ξ‖ₑ ^ 2) < ⊤ := by
  obtain ⟨B, hB, hwin⟩ := singleWaveWindow f (zero_le_one.trans hs.le)
  let θ (z : E) := f (L⁻¹ • A (z - a))
  have hb (q : E) :
      (∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 fun z => θ z * continuumWave q z) ξ‖ₑ ^ 2) ≤
        ENNReal.ofReal ((B * L ^ 4) * (‖q‖⁻¹ ^ 2 * (1 + ‖q‖ ^ 2) ^ (-s))) := by
    have h := hwin A a L hL q ((‖q‖⁻¹ : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q))] at h
    have hn (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hn] at h
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ B * L ^ 4), ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [windowWeight] at h
    exact h
  refine ⟨fun q => (hb q).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (lintegral_mono hb).trans_lt ((bare_weight_integrable hs).const_mul (B * L ^ 4)).lintegral_lt_top

end Phi44.Proofs.W2
