module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.Parts
import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskStar
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartEDilate
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartDVar
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Units
import KPZ.Proofs.SHF.Transfer
import KPZ.Proofs.SHF.KernelLimit.All
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem C(e) of the SHF paper

Source: `paper-shf/sections/06-fluctuations.tex:150-178` (proof of Theorem C(e)); statement
`01-introduction.tex`, Theorem C(e).

For `Z = dilate R_* Z₀` and `T = 1/R_*² = e^{θ-θ_*}`, the variable `D` is almost surely
`Y = log Z₀_{0,T}(B_{d√T} × ℝ²) - log T` (`log_dilate_left`), `γ₀e^θ = γ_*T` and
`A_θ(1) = A_*(T)`. The bounds on `Y` are `disk_star`. With `z = 4C_g(x+2)`, where
`A_*(T) ≤ 2C_g A_*(T - 1/2)` (`size_compare`), the high values of `disk_star` give
`P[D ≥ γ + xA] ≥ c e^{-Cx²}` for `x ≤ cA`, once `A_*(T) ≥ 2 log T + 4K₁ + K(d) + x₀/c`
(`A_*(T) ≥ C_g⁻¹T^δ` and `log T = o(T^δ)`); the variance is bounded above by the `L²` bound and
below by the high values at `x₀ = C(1,d) + 1` with `E[D] ≤ γ + C(1,d)A`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.SHF.PartEProof

open TheoremCProof

/-- **The threshold**: `2 log T + W ≤ C⁻¹T^δ` for large `T`. -/
theorem exists_threshold_log {δ C W : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ T₃ : ℝ, ∀ T : ℝ, T₃ ≤ T → 2 * Real.log T + W ≤ C⁻¹ * T ^ δ := by
  have hκ : 0 < C⁻¹ / 4 := by positivity
  have h1 : ∀ᶠ T in atTop, Real.log T ≤ C⁻¹ / 4 * T ^ δ := by
    filter_upwards [(isLittleO_log_rpow_atTop hδ).bound hκ, eventually_ge_atTop 0]
      with T hT hT0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hT0 _), Real.norm_eq_abs] at hT
    exact (le_abs_self _).trans hT
  have h2 : ∀ᶠ T in atTop, W ≤ C⁻¹ / 2 * T ^ δ :=
    ((tendsto_rpow_atTop hδ).const_mul_atTop (by positivity)).eventually_ge_atTop W
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 (h1.and h2)
  exact ⟨T₃, fun T hT => by linarith [(hT₃ T hT).1, (hT₃ T hT).2]⟩

/-- **The high values in the final form** (`06-fluctuations.tex:159-162`). -/
theorem high_of_disk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {a A A' C₂ Cg Kd L c K₁ : ℝ} (hK₁ : K₁ = C₂ * (1 + 4 * Cg) ^ 2) (hC₂ : 0 < C₂)
    (hCg : 0 < Cg) (hc1 : c ≤ Real.exp (-(8 * K₁)) / 2) (hc2 : c ≤ 1 / (2 * K₁))
    (hA' : A ≤ Cg * 2 * A') (hK4 : 4 * K₁ ≤ A) (hlog : L + Kd ≤ A)
    (hhigh : ∀ z : ℝ, 0 ≤ z → ENNReal.ofReal (Real.exp (-C₂ * (1 + z) ^ 2) / 2) ≤
      P {ω | a + z * A' - L - C₂ * (1 + z) ^ 2 - Kd ≤ Y ω})
    {x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c * A) :
    ENNReal.ofReal (c * Real.exp (-(2 * K₁) * x ^ 2)) ≤ P {ω | a + x * A ≤ Y ω} := by
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  set z := 4 * Cg * (x + 2) with hz
  have hz0 : 0 ≤ z := by positivity
  have h1z : (1 + z) ^ 2 ≤ (1 + 4 * Cg) ^ 2 * (x + 2) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hCz : C₂ * (1 + z) ^ 2 ≤ K₁ * (x + 2) ^ 2 := by
    rw [hK₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1z hC₂.le
  refine le_trans ?_ ((hhigh z hz0).trans (measure_mono fun ω hω => ?_))
  · refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (-(8 * K₁)) * Real.exp (-(2 * K₁) * x ^ 2) ≤
        Real.exp (-C₂ * (1 + z) ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [sq_nonneg (x - 2)]
    have := Real.exp_pos (-(2 * K₁) * x ^ 2)
    have hc0 : c * Real.exp (-(2 * K₁) * x ^ 2) ≤
        Real.exp (-(8 * K₁)) / 2 * Real.exp (-(2 * K₁) * x ^ 2) :=
      mul_le_mul_of_nonneg_right hc1 this.le
    linarith
  · have hω : a + z * A' - L - C₂ * (1 + z) ^ 2 - Kd ≤ Y ω := hω
    show a + x * A ≤ Y ω
    have hA0 : 0 ≤ A := by linarith
    have hzA : 2 * (x + 2) * A ≤ z * A' := by
      have : 2 * (x + 2) * A ≤ 2 * (x + 2) * (Cg * 2 * A') :=
        mul_le_mul_of_nonneg_left hA' (by positivity)
      rw [hz]
      linarith
    have hxK : K₁ * x ≤ A / 2 := by
      have h1 : c * A ≤ 1 / (2 * K₁) * A := mul_le_mul_of_nonneg_right hc2 hA0
      have h2 : x ≤ A / (2 * K₁) := by
        calc x ≤ c * A := hxc
          _ ≤ 1 / (2 * K₁) * A := h1
          _ = A / (2 * K₁) := by ring
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have hK2 : K₁ * (x + 2) ^ 2 ≤ (x + 2) * A := by
      have : K₁ * (x + 2) ≤ A := by linarith
      nlinarith
    linarith

/-- **The variance** from the moments and one high value (`06-fluctuations.tex:157`). -/
theorem var_of_bounds {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hDm : Measurable D) {a A C1 C2 p₀ Cd : ℝ} (hA1 : 1 ≤ A) (hC1 : 0 < C1)
    (hC2 : 0 < C2) (hp₀ : 0 < p₀) (hCd1 : 1 + C2 ≤ Cd) (hCd2 : 1 / Real.sqrt p₀ ≤ Cd)
    (h1 : eLpNorm (fun ω => D ω - a) (ENNReal.ofReal 1) P ≤ ENNReal.ofReal (C1 * A))
    (h2 : eLpNorm (fun ω => D ω - a) (ENNReal.ofReal 2) P ≤ ENNReal.ofReal (C2 * A))
    (hE : ENNReal.ofReal p₀ ≤ P {ω | a + (C1 + 1) * A ≤ D ω}) :
    Cd⁻¹ * A ≤ 1 + Real.sqrt (variance D P) ∧ 1 + Real.sqrt (variance D P) ≤ Cd * A := by
  have hCd : 0 < Cd := by linarith
  have hmem2 : MemLp (fun ω => D ω - a) 2 P := by
    have h2' : eLpNorm (fun ω => D ω - a) 2 P ≤ ENNReal.ofReal (C2 * A) := by
      rwa [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact memLp_iff.2 (h2'.trans_lt ENNReal.ofReal_lt_top)
  have hmem : MemLp D 2 P := by
    refine (hmem2.add (memLp_const a)).ae_eq (ae_of_all _ fun ω => ?_)
    simp
  have hvar_up : variance D P ≤ (C2 * A) ^ 2 :=
    variance_le_of_eLpNorm_two hDm.aestronglyMeasurable (by positivity) h2
  have hsd_up : Real.sqrt (variance D P) ≤ C2 * A := by
    have := Real.sqrt_le_sqrt hvar_up
    rwa [Real.sqrt_sq (by positivity)] at this
  have hint : ∫ ω, D ω ∂P ≤ a + C1 * A :=
    integral_le_of_eLpNorm_one (hmem.integrable one_le_two) (by positivity)
      (by simpa using h1)
  have hvar_low : p₀ * A ^ 2 ≤ variance D P :=
    mul_sq_le_variance hmem (by linarith) hE (ae_of_all _ fun ω hω => by
      have hω : a + (C1 + 1) * A ≤ D ω := hω
      linarith)
  have hsq : 0 < Real.sqrt p₀ := Real.sqrt_pos.2 hp₀
  have hsd_low : Real.sqrt p₀ * A ≤ Real.sqrt (variance D P) := by
    have := Real.sqrt_le_sqrt hvar_low
    rwa [Real.sqrt_mul hp₀.le, Real.sqrt_sq (by linarith)] at this
  have h3 := Real.sqrt_nonneg (variance D P)
  constructor
  · rw [inv_mul_le_iff₀ hCd]
    have hA : A ≤ 1 / Real.sqrt p₀ * Real.sqrt (variance D P) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hsq]
      linarith
    have : 1 / Real.sqrt p₀ * Real.sqrt (variance D P) ≤ Cd * Real.sqrt (variance D P) :=
      mul_le_mul_of_nonneg_right hCd2 h3
    linarith
  · have : (1 + C2) * A ≤ Cd * A := mul_le_mul_of_nonneg_right hCd1 (by linarith)
    nlinarith

/-- **Theorem C(e).** -/
theorem partE (η : Mollifier) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PartE η C c := by
  obtain ⟨C₂, hC₂, hstar⟩ := disk_star η
  obtain ⟨-, hrest⟩ := transfer_partBounds_of kernelLimit_partFunctions kernelLimit_partMoments
  obtain ⟨δ, T₀, Cg, cg, hδ, hδ4, -, hCg, -, Cpα, -, hbd⟩ := hrest η
  set K₁ := C₂ * (1 + 4 * Cg) ^ 2 with hK₁def
  have hK₁ : 0 < K₁ := by positivity
  set c := min (Real.exp (-(8 * K₁)) / 2) (1 / (2 * K₁)) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨2 * K₁, c, by positivity, hc, fun d hd => ?_⟩
  obtain ⟨T₂, Kd, hT₂, hKd, Cpd, hCpd, hdisk⟩ := hstar d hd
  set x₀ := Cpd 1 + 1 with hx₀def
  have hx₀ : 0 < x₀ := by have := hCpd 1; positivity
  set p₀ := c * Real.exp (-(2 * K₁) * x₀ ^ 2) with hp₀def
  have hp₀ : 0 < p₀ := by positivity
  set Cd := Kd + 1 + Cpd 2 + 1 / Real.sqrt p₀ with hCddef
  have hCd : 0 < Cd := by have := hCpd 2; positivity
  obtain ⟨T₃, hT₃⟩ := exists_threshold_log (W := 4 * K₁ + Kd + x₀ / c) hδ hCg
  set T₄ := max (max T₂ T₃) 1 with hT₄def
  have hT₄ : 0 < T₄ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨thetaStar η + Real.log T₄, Cd, hCd, Cpd, hCpd, ?_⟩
  intro θ Ω _ P _ Z hZ
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  obtain ⟨hlim, -, -, -, hg, -, -⟩ := hbd Ω P Z₀ hZ₀
  have hR := unitLength_pos η θ
  obtain ⟨T, hTdef⟩ : ∃ T, T = 1 / unitLength η θ ^ 2 := ⟨_, rfl⟩
  have hTexp : T = Real.exp (θ - thetaStar η) := by
    rw [hTdef, unitLength_sq, one_div, ← Real.exp_neg, neg_sub]
  dsimp only
  refine ⟨map_dilate_left_eq hZ₀ hR d, fun hθ => ?_⟩
  have hT4 : T₄ ≤ T := by
    rw [hTexp, ← Real.exp_log hT₄]
    exact Real.exp_le_exp.2 (by linarith)
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT4
  have hTT₃ : T₃ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT4
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT4
  have hT3 : 3 ≤ T := hT₂.trans hTT₂
  have hT0 : 0 < T := by linarith
  obtain ⟨hpos, hlp, hhigh, hleft⟩ := hdisk Ω P Z₀ hZ₀ T hTT₂
  -- identifications
  have hγ : gammaZero η θ P (dilate (unitLength η θ) Z₀) * Real.exp θ =
      flowFreeEnergy P Z₀ 1 * T := by
    have h := gammaZero_dilate η θ P Z₀ hlim 1
    rw [mul_one, ← hTdef] at h
    exact h
  have hA : flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1 =
      flowSize P Z₀ 1 T := by
    rw [flowSize_dilate_one P Z₀ hR, hTdef]
  rw [hγ, hA]
  set γ := flowFreeEnergy P Z₀ 1
  set A := flowSize P Z₀ 1 T with hAdef
  have hA1 : 1 ≤ A := Transfer.one_le_flowSize P Z₀ 1 T
  set D := fun ω => Real.log (dilate (unitLength η θ) Z₀ 0 1 ω
    (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal with hDdef
  set Y := fun ω => Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T
    with hYdef
  have hlT : Real.log T = -Real.log (unitLength η θ ^ 2) := by
    rw [hTdef, one_div, Real.log_inv]
  have hDY : D =ᵐ[P] Y := by
    filter_upwards [hpos] with ω hω
    simp only [hDdef, hYdef]
    rw [log_dilate_left Z₀ hR d ω, ← hTdef, Real.log_mul (by positivity) hω.ne', hlT]
    ring
  have hMm := measurable_flow_disk hZ₀.1 0 T (measurableSet_leftDisk (d * Real.sqrt T))
  have hDm : Measurable D := by
    have e : D = fun ω => Real.log (unitLength η θ ^ 2 *
        (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal) := by
      funext ω
      simp only [hDdef]
      rw [log_dilate_left Z₀ hR d ω, ← hTdef]
    rw [e]
    exact Real.measurable_log.comp (measurable_const.mul hMm)
  -- the moments
  have hLp : ∀ p : ℝ, 1 ≤ p →
      eLpNorm (fun ω => D ω - γ * T) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpd p * A) :=
    fun p hp => by
      rw [eLpNorm_congr_ae (g := fun ω => Y ω - γ * T) (hDY.mono fun ω h => by
        show D ω - γ * T = Y ω - γ * T
        rw [h])]
      exact hlp p hp
  -- the growth
  have hAgrow : Cg⁻¹ * T ^ δ ≤ A := by
    obtain ⟨h1, -⟩ := hg 1 T le_rfl hT1
    have hA1' := Transfer.one_le_flowSize P Z₀ 1 1
    rw [div_one, le_div_iff₀ (by linarith)] at h1
    have h0 : 0 ≤ Cg⁻¹ * T ^ δ := by positivity
    nlinarith
  have hbig : 2 * Real.log T + (4 * K₁ + Kd + x₀ / c) ≤ A := (hT₃ T hTT₃).trans hAgrow
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hxc0 : 0 ≤ x₀ / c := by positivity
  have hA' : A ≤ Cg * 2 * flowSize P Z₀ 1 (T - 1 / 2) :=
    (size_compare hg hCg hδ hδ4 (S := T - 1 / 2) (T := T) (K := 2) (by linarith) (by linarith)
      (by linarith)).2
  -- the high values
  have hhighY : ∀ x : ℝ, 0 ≤ x → x ≤ c * A →
      ENNReal.ofReal (c * Real.exp (-(2 * K₁) * x ^ 2)) ≤ P {ω | γ * T + x * A ≤ Y ω} :=
    fun x hx hxc => high_of_disk hK₁def hC₂ hCg (min_le_left _ _) (min_le_right _ _) hA'
      (by linarith) (by linarith) hhigh hx hxc
  have hhigh' : ∀ x : ℝ, 0 ≤ x → x ≤ c * A →
      ENNReal.ofReal (c * Real.exp (-(2 * K₁) * x ^ 2)) ≤ P {ω | γ * T + x * A ≤ D ω} :=
    fun x hx hxc => (hhighY x hx hxc).trans (measure_mono_ae (hDY.mono fun ω h hω => by
      have hω : γ * T + x * A ≤ Y ω := hω
      show γ * T + x * A ≤ D ω
      rw [h]
      exact hω))
  -- the variance
  have hx₀A : x₀ ≤ c * A := by
    have : x₀ / c ≤ A := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hsq : 0 < 1 / Real.sqrt p₀ := by positivity
  obtain ⟨hv1, hv2⟩ := var_of_bounds (Cd := Cd) hDm hA1 (hCpd 1) (hCpd 2) hp₀
    (by rw [hCddef]; linarith) (by rw [hCddef]; have := hCpd 2; linarith) (hLp 1 le_rfl)
    (hLp 2 (by norm_num)) (hhigh' x₀ hx₀.le hx₀A)
  refine ⟨hLp, hv1, hv2, fun x hx => ?_, hhigh'⟩
  refine (measure_mono_ae (hDY.mono fun ω h hω => ?_)).trans ((hleft x hx).trans ?_)
  · have hω : D ω ≤ γ * T - x * A := hω
    show Y ω ≤ γ * T - x * A
    rw [← h]
    exact hω
  · refine ENNReal.ofReal_le_ofReal ?_
    have hKC : Kd ≤ Cd := by
      have := hCpd 2
      rw [hCddef]; linarith
    have he : Real.exp (-x ^ 2 / Kd) ≤ Real.exp (-x ^ 2 / Cd) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg x) hKd hKC
    exact mul_le_mul hKC he (Real.exp_pos _).le hCd.le

end KPZ.SHF.PartEProof
