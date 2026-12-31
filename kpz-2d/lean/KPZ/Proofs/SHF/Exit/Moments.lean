module

public import KPZ.Defs.SHF.Parameters
public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Strong.BoxPlane
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Proposition 7.2 of the SHF paper: the fourth moment of the gain

"`‖U₁‖₄ ≤ CA` [ALstrong, Lemma 4.1]" (`paper-shf/sections/07-polymer.tex:108`), at the two points
`0` and `z` with `|z| ≤ 𝔯/2`. We read it from Corollary 7.3 of paper 2 (`Strong.boxPlane`, all
ends at once, with `α = 1`, `p = 4`): `|G_{0,T}(x,x) - γT| ≤ 2 sup_{x',y'} |G(𝔯x', 𝔯y') - γT| /
(1 + |x'| + |y'|)` for `|x| ≤ 𝔯/2`, and centring costs a factor `2` (`fourth_moment`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.ExitProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- From an `L⁴` bound to the fourth moment (a copy, for a general measure, of the private
`integral_fourth` of `Common/Covariance.lean`). -/
public theorem integral_pow_four_le [IsFiniteMeasure P] {X : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (hX : MemLp X 4 P)
    (hXa : eLpNorm X 4 P ≤ ENNReal.ofReal a) :
    Integrable (fun q => X q ^ 4) P ∧ (∫ q, X q ^ 4 ∂P) ≤ a ^ 4 := by
  have hI : Integrable (fun q => X q ^ 4) P := by
    have h := hX.integrable_norm_rpow'
    change Integrable (fun q => ‖X q‖ ^ (4 : ENNReal).toReal) P at h
    convert h using 1
    ext q
    change X q ^ (4 : ℕ) = ‖X q‖ ^ (4 : ℝ)
    rw [Real.norm_eq_abs]
    norm_num
    exact (Even.pow_abs (by decide : Even (4 : ℕ)) (X q)).symm
  refine ⟨hI, ?_⟩
  have he (q : Ω) : ‖X q‖ₑ ^ ((4 : ENNReal).toReal) = ENNReal.ofReal (X q ^ 4) := by
    rw [← ofReal_norm, ENNReal.toReal_ofNat]
    refine (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (X q)) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    congr 1
    rw [Real.norm_eq_abs]
    norm_num
    exact Even.pow_abs (by decide : Even (4 : ℕ)) (X q)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hX.aestronglyMeasurable,
    show 1 / (4 : ENNReal).toReal = (4 : ℝ)⁻¹ by norm_num] at hXa
  have h := (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 4)).1 hXa
  simp_rw [he] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => by positivity)] at h
  have hpow := ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 4)
  have heq : a ^ (4 : ℝ) = a ^ (4 : ℕ) := by norm_num
  rw [heq] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans_eq hpow)

/-- **The fourth moment of the centred gain**, at ends `(x, x)` with `|x| ≤ 𝔯/2`, in units of
`R_*`, `0 < v ≤ 1`, `T ≥ 2`. -/
public theorem fourth_moment (η : Mollifier) : ∃ C₄ : ℝ, 0 < C₄ ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
    ∀ T : ℝ, 2 ≤ T → ∀ x : Plane, ‖x‖ ≤ growthRadius η (refCutoff v) v P ξ T / 2 →
      MemLp (fun ω => twoEndedHeight η (refCutoff v) v ξ 0 T x x ω -
        ∫ ω', twoEndedHeight η (refCutoff v) v ξ 0 T x x ω' ∂P) 4 P ∧
      ∫ ω, (twoEndedHeight η (refCutoff v) v ξ 0 T x x ω -
        ∫ ω', twoEndedHeight η (refCutoff v) v ξ 0 T x x ω' ∂P) ^ 4 ∂P ≤
          (C₄ * twoEndedGrowthSize η (refCutoff v) v P ξ T) ^ 4 := by
  obtain ⟨Cb, hCb, hbox⟩ := Strong.BoxPlane.proof η 1 one_pos 1 4 one_pos (by norm_num)
  refine ⟨4 * Cb, by positivity, fun v hv hv1 Ω _ P _ ξ hξ T hT x hx => ?_⟩
  have hsc : Strong.starCutoff v = refCutoff v := rfl
  obtain ⟨-, hXb⟩ := hbox Ω P ξ hξ v hv hv1 T hT
  rw [Strong.size_eq_twoEndedGrowthSize hξ] at hXb
  simp only [hsc] at hXb
  set d := refCutoff v
  have hd : 0 < d := Strong.starCutoff_pos v
  set A := twoEndedGrowthSize η d v P ξ T
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  set r := growthRadius η d v P ξ T
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  set γ := velocity η d v P ξ
  set G := twoEndedHeight η d v ξ 0 T x x
  have hGm : Measurable G :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ 0 T (by linarith)).2.1 x x
  have hG4 : MemLp G 4 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv.le le_top Ω P ξ hξ 0 T (by linarith) x x 4
      (by norm_num)
  -- `|G - γT| / 2` is at most the supremum of Corollary 7.3
  set W : Ω → ℝ := fun ω => G ω - γ * T
  have hW : eLpNorm W 4 P ≤ ENNReal.ofReal (2 * Cb * A) := by
    have hhalf : eLpNorm ((1 / 2 : ℝ) • W) 4 P ≤ ENNReal.ofReal (Cb * A) := by
      refine le_trans ?_ hXb
      rw [ENNReal.ofReal_ofNat]
      refine eLpNorm_mono_enorm ((hGm.sub measurable_const).const_smul _).aestronglyMeasurable
        fun ω => ?_
      rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
      set x' := r⁻¹ • x
      have hx' : ‖x'‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
        linarith
      have hrx : r • x' = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      refine le_trans ?_ (le_iSup_of_le x' (le_iSup_of_le x' le_rfl))
      rw [hrx, Real.rpow_one]
      refine ENNReal.ofReal_le_ofReal ?_
      change |(1 / 2 : ℝ) * (G ω - γ * T)| ≤ |G ω - γ * T| / (1 + ‖x'‖ + ‖x'‖)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg (G ω - γ * T)]
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      at hhalf
    have h2 := mul_le_mul_right hhalf (ENNReal.ofReal 2)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by norm_num),
      show 2 * (Cb * A) = 2 * Cb * A by ring] at h2
  -- centring
  set m := ∫ ω, G ω ∂P
  have hU4 : MemLp (fun ω => G ω - m) 4 P := hG4.sub (memLp_const m)
  have hEW : ENNReal.ofReal |m - γ * T| ≤ eLpNorm W 4 P := by
    have hWi : Integrable W P := (hG4.sub (memLp_const _)).integrable (by norm_num)
    have he : m - γ * T = ∫ ω, W ω ∂P := by
      rw [integral_sub (hG4.integrable (by norm_num)) (integrable_const _), integral_const]
      simp [m]
    rw [he, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hWi.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hU : eLpNorm (fun ω => G ω - m) 4 P ≤ ENNReal.ofReal (4 * Cb * A) := by
    have e : (fun ω => G ω - m) = W + fun _ => γ * T - m := by
      funext ω
      simp only [W, Pi.add_apply]
      ring
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_sub_comm]
    calc eLpNorm W 4 P + ENNReal.ofReal |m - γ * T| ≤ eLpNorm W 4 P + eLpNorm W 4 P := by gcongr
      _ ≤ ENNReal.ofReal (2 * Cb * A) + ENNReal.ofReal (2 * Cb * A) := add_le_add hW hW
      _ = ENNReal.ofReal (4 * Cb * A) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  refine ⟨hU4, ?_⟩
  have := (integral_pow_four_le (by positivity) hU4 hU).2
  simpa only [mul_assoc] using this

end KPZ.SHF.ExitProof
