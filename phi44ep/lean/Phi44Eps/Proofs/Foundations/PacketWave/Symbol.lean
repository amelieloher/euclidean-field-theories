module

public import Phi44Eps.Statements.Foundations.FndA.Torus
public import Phi44Eps.Defs.P1b.WavePacket
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.PacketWave.Decay
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Fourier series of the wave packet

`paper/phi44eps.tex`, lines 377 and 5935. A summable family of Fourier coefficients of a continuous periodic function `F` has the sum `F`
(`latticeFourier_eq_of_periodic`). For `L ≥ 1` the function `L^{3/2} ψ(Lp)` on `[-π,π]³` has a continuous periodic extension (`periodicSymbol`): replace every
coordinate `pᵢ` by `arcsin (sin pᵢ)`, which is `pᵢ` for `|pᵢ| ≤ π/2`, and multiply by a continuous function of `cos pᵢ` that is `1` where `|pᵢ| ≤ 1.1` and `0`
where `cos pᵢ ≤ 0`. So the Fourier transform of `v_L` is `L^{3/2} ψ(Lp)` on the zone.
-/

public section

open MeasureTheory Set UnitAddTorus

namespace Phi44Eps.Proofs.PacketWave

open Phi44Eps.Proofs.Fourier

/-! ### Fourier inversion -/

/-- The kernel of an even real function on the zone is the family of its Fourier coefficients. -/
theorem cosine_eq_zoneCoefficient {h : Space → ℝ} (hh : IntegrableOn h brillouinZone) (heven : ∀ p, h (-p) = h p) (x : Site) :
    (((2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, h p * Real.cos (momentumDot p x) : ℝ) : ℂ) = zoneCoefficient (fun p => (h p : ℂ)) x := by
  have hint (z : Site) : IntegrableOn (fun p => (h p : ℂ) * Complex.exp ((momentumDot p z : ℂ) * Complex.I)) brillouinZone :=
    (Integrable.ofReal hh).mul_bdd (c := 1) (continuous_exp_momentumDot z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  have hneg : ∫ p in brillouinZone, (h p : ℂ) * Complex.exp ((momentumDot p (-x) : ℂ) * Complex.I) =
      ∫ p in brillouinZone, (h p : ℂ) * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
    rw [← setIntegral_brillouinZone_neg]
    simp only [heven, momentumDot_neg_left, momentumDot_neg_right, neg_neg]
  have hcos : ((∫ p in brillouinZone, h p * Real.cos (momentumDot p x) : ℝ) : ℂ) =
      ∫ p in brillouinZone, (h p : ℂ) * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
    have h2 : ∫ p in brillouinZone, (2 : ℂ) * ((h p * Real.cos (momentumDot p x) : ℝ) : ℂ) =
        2 * ∫ p in brillouinZone, (h p : ℂ) * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
      rw [two_mul]
      nth_rewrite 2 [← hneg]
      rw [← integral_add (hint x) (hint (-x))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [momentumDot_neg_right, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg]
      ring
    rw [integral_const_mul, integral_complex_ofReal] at h2
    exact mul_left_cancel₀ two_ne_zero h2
  rw [zoneCoefficient, ← hcos]
  push_cast
  rfl

/-- A continuous periodic function with summable Fourier coefficients is the sum of its Fourier series. -/
theorem latticeFourier_eq_of_periodic {F : Space → ℂ} (hF : Continuous F) (hper : ∀ (p : Space) (z : Site), F (p + (2 * Real.pi) • siteToSpace z) = F p)
    {a : Site → ℝ} (ha : Summable a) (hcoef : ∀ x, (a x : ℂ) = zoneCoefficient F x) (p : Space) : latticeFourier a p = F p := by
  obtain ⟨g, hg⟩ := exists_continuous_lift hF hper
  have hcoeff (x : Site) : mFourierCoeff g x = (a (-x) : ℂ) := by
    rw [mFourierCoeff_eq_setIntegral g.continuous.aestronglyMeasurable, hcoef, zoneCoefficient]
    simp only [hg]
  have hsum : Summable (mFourierCoeff g) := by
    rw [funext hcoeff]
    exact Complex.summable_ofReal.mpr ((Equiv.neg Site).summable_iff.mpr ha)
  have h := hasSum_mFourier_series_apply_of_summable hsum (momentumQuotient p)
  rw [← (Equiv.neg Site).hasSum_iff, hg] at h
  refine (h.congr_fun fun x => ?_).tsum_eq
  simp only [Function.comp_apply, Equiv.neg_apply, hcoeff, neg_neg, mFourier_momentumQuotient, momentumDot_neg_right, Complex.ofReal_neg, smul_eq_mul]

/-! ### The periodic extension -/

/-- The point with the coordinates `arcsin (sin pᵢ)`. -/
private noncomputable def fold (p : Space) : Space := WithLp.toLp 2 fun i => Real.arcsin (Real.sin (p i))

/-- The cutoff: `1` where `cos pᵢ ≥ cos 1.1` for all `i`, and `0` where `cos pᵢ ≤ 0` for some `i`. -/
private noncomputable def cutoff (p : Space) : ℝ := ∏ i, min 1 (max 0 (Real.cos (p i) / Real.cos 1.1))

private theorem cos_pos : 0 < Real.cos 1.1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- A continuous function with the period `2π` that is `L^{3/2} ψ(Lp)` on the zone. -/
private noncomputable def periodicSymbol (ψ : PacketProfile) (L : ℝ) (p : Space) : ℝ :=
  L ^ (3 / 2 : ℝ) * ψ.toFun (L • fold p) * cutoff p

private theorem continuous_coord (i : Fin 3) : Continuous fun p : Space => p i := PiLp.continuous_apply 2 _ i

private theorem continuous_fold : Continuous fold :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Real.continuous_arcsin.comp (Real.continuous_sin.comp (continuous_coord i)))

private theorem continuous_cutoff : Continuous cutoff :=
  continuous_finsetProd _ fun i _ => continuous_const.min (continuous_const.max ((Real.continuous_cos.comp (continuous_coord i)).div_const _))

private theorem continuous_periodicSymbol (ψ : PacketProfile) (L : ℝ) : Continuous (periodicSymbol ψ L) :=
  (continuous_const.mul (ψ.contDiff.continuous.comp (continuous_fold.const_smul L))).mul continuous_cutoff

private theorem periodicSymbol_add_period (ψ : PacketProfile) (L : ℝ) (p : Space) (z : Site) :
    periodicSymbol ψ L (p + (2 * Real.pi) • siteToSpace z) = periodicSymbol ψ L p := by
  have he (k : Fin 3) : (p + (2 * Real.pi) • siteToSpace z) k = p k + (z k : ℝ) * (2 * Real.pi) := by simp [siteToSpace, mul_comm]
  simp only [periodicSymbol, fold, cutoff, he, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem periodicSymbol_eq (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) {p : Space} (hp : p ∈ brillouinZone) :
    periodicSymbol ψ L p = L ^ (3 / 2 : ℝ) * ψ.toFun (L • p) := by
  have hpi := Real.pi_gt_three
  by_cases h : ∀ i, |p i| ≤ 1.1
  · have hfold : fold p = p := by
      ext i
      have hi := abs_le.mp (h i)
      exact Real.arcsin_sin (by linarith) (by linarith)
    have hcut : cutoff p = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hle : Real.cos 1.1 ≤ Real.cos (p i) := by
        rw [← Real.cos_abs (p i)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (h i)
      have h1 : 1 ≤ Real.cos (p i) / Real.cos 1.1 := (one_le_div cos_pos).mpr hle
      exact min_eq_left (h1.trans (le_max_right _ _))
    rw [periodicSymbol, hfold, hcut, mul_one]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [profile_smul_eq_zero ψ hL hi, mul_zero]
    by_cases h2 : |p i| ≤ Real.pi / 2
    · have hfi : (fold p) i = p i := Real.arcsin_sin (by linarith [(abs_le.mp h2).1]) (abs_le.mp h2).2
      rw [periodicSymbol, profile_smul_eq_zero ψ hL (i := i) (by rwa [hfi]), mul_zero, zero_mul]
    · push Not at h2
      have hc : Real.cos (p i) ≤ 0 := by
        rw [← Real.cos_abs]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le h2.le (by linarith [abs_le.mpr (hp i)])
      have hcut : cutoff p = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hc cos_pos.le), min_eq_right zero_le_one]
      rw [periodicSymbol, hcut, mul_zero]

/-! ### The transform of the wave packet -/

theorem continuous_symbol (ψ : PacketProfile) (L : ℝ) : Continuous fun p : Space => L ^ (3 / 2 : ℝ) * ψ.toFun (L • p) :=
  continuous_const.mul (ψ.contDiff.continuous.comp (continuous_id.const_smul L))

/-- **The Fourier transform of `v_L`** (line 377): it is `L^{3/2} ψ(Lp)` on the zone. -/
theorem latticeFourier_packetWave (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) (hs : Summable (packetWave ψ L)) {p : Space} (hp : p ∈ brillouinZone) :
    latticeFourier (packetWave ψ L) p = ((L ^ (3 / 2 : ℝ) * ψ.toFun (L • p) : ℝ) : ℂ) := by
  rw [← periodicSymbol_eq ψ hL hp]
  refine latticeFourier_eq_of_periodic (F := fun q => (periodicSymbol ψ L q : ℂ)) (Complex.continuous_ofReal.comp (continuous_periodicSymbol ψ L))
    (fun q z => by rw [periodicSymbol_add_period]) hs (fun x => ?_) p
  rw [packetWave, cosine_eq_zoneCoefficient ((continuous_symbol ψ L).continuousOn.integrableOn_compact isCompact_brillouinZone)
    (fun q => by rw [smul_neg, ψ.even]) x, zoneCoefficient, zoneCoefficient]
  congr 1
  refine setIntegral_congr_fun measurableSet_brillouinZone fun q hq => ?_
  simp only [periodicSymbol_eq ψ hL hq]

end Phi44Eps.Proofs.PacketWave
