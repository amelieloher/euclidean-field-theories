module

public import KPZ.Defs.SHF.Parameters
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Proofs.SHF.Exit.Torus
import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Closed.ScaledKernelEstimatesHolds
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Strong.Units

/-!
# Proposition 7.2 of the SHF paper, Step 1: the gain is continuous in its ends on the scale `𝔯`

`paper-shf/sections/07-polymer.tex:88–96`, (e.exit.modulus): there is `C` such that for every
`λ ∈ (0, 1/12]` there is `T₁(λ)` with `‖G(z) - G(0)‖₂ ≤ C λ^{δ/4} A` for all `v ≤ 1`,
`T ≥ T₁(λ)` and `|z| = 3λ𝔯` (`G(x) = G_{0,T}(x,x)`, `A = A_v(T)`, `𝔯 = 𝔯_v(T)`), in units of
`R_*`. Lean form (`gain_modulus`): for `|z| ≤ 3λ𝔯`, every regular white noise, and with `δ` the
exponent of the uniform growth bounds (`HasUniformGrowthBounds`).

Proof as printed, by contradiction. A failing sequence `(v_k, T_k, z_k)` (with its noises) and the
tori of `exists_torus_gap` (sides `l_k ≥ k 𝔯_k + 8`) form a sequence of `KernelScale`s with
`IsJointScaling`. The rescaled kernel `𝓛^{T_k}_{0,1}` of the torus (`KernelScale.landscape`) at
the ends `(x, x)`, `x = z_k/𝔯_k`, and `(0, 0)` differs by `(G^{(l_k)}(z_k) - G^{(l_k)}(0))/A`
(the heat kernel factor `p_T(x - x)` does not depend on `x`), which is at most the spatial modulus
of Lemma 11.2 (original paper, `scaled_kernel_estimates_holds`; ALstrong Lemma 8.2(iii)) at distance
`τ = 6λ ≤ 1/2`, for ends in the unit disk (`M = 1`, `s = s' = 0`, `t = t' = 1`, `ε = 1`). Its
`L²` norm has upper limit at most `C (6λ)^{δ/4}`, while the failing sequence keeps it above
`¾ C₁ λ^{δ/4} = (3/2) C (6λ)^{δ/4}`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.SHF.ExitProof

/-- The difference of two values of the rescaled torus kernel at the ends `(x, x)` and `(0, 0)` is
the difference of the gains, divided by `A`. -/
private theorem landscape_sub {Cw : ℝ} (S : KernelScale Cw) (η : Mollifier) (z : Plane)
    (hr : S.radius η ≠ 0) (ω : S.Ω) :
    S.landscape η 0 1 ((S.radius η)⁻¹ • z) ((S.radius η)⁻¹ • z) ω - S.landscape η 0 1 0 0 ω =
      heightGap η S.d S.v S.ξ S.T z (S.size η S.T)⁻¹ ω := by
  simp only [KernelScale.landscape, freeHeight, heightGap, mul_zero, mul_one, smul_smul,
    mul_inv_cancel₀ hr, one_smul, smul_zero, sub_self]
  ring

/-- **Step 1 of the proof of Proposition 7.2** (e.exit.modulus). -/
public theorem gain_modulus (η : Mollifier) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 < C₁ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 12 → ∃ T₁ : ℝ, 2 ≤ T₁ ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ T : ℝ, T₁ ≤ T → ∀ z : Plane, ‖z‖ ≤ 3 * lam * growthRadius η (refCutoff v) v P ξ T →
        eLpNorm (heightGap η (refCutoff v) v ξ T z 1) 2 P ≤
          ENNReal.ofReal (C₁ * lam ^ (δ / 4) * twoEndedGrowthSize η (refCutoff v) v P ξ T) := by
  obtain ⟨δ, cs, G, hG⟩ := uniformGrowthBounds_of_statements sizeGrows growthUpperBound η 1 le_rfl
  have hδ : 0 < δ := hG.1
  obtain ⟨C, hC, hest⟩ := scaled_kernel_estimates_holds η 1 δ cs G le_rfl hG 2 1 (by norm_num)
    one_pos le_rfl
  set C₁ := 2 * C * 6 ^ (δ / 4) with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨δ, C₁, hδ, hC₁, fun lam hlam hlam' => ?_⟩
  set a := C₁ * lam ^ (δ / 4) with hadef
  have ha : 0 < a := by positivity
  by_contra hcon
  -- a failing sequence
  have key : ∀ k : ℕ, ∃ (v : ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (z : Plane),
      0 < v ∧ v ≤ 1 ∧ IsRegularWhiteNoise ⊤ ξ P ∧ (k : ℝ) + 2 ≤ T ∧
      ‖z‖ ≤ 3 * lam * growthRadius η (refCutoff v) v P ξ T ∧
      ENNReal.ofReal (a * twoEndedGrowthSize η (refCutoff v) v P ξ T) <
        eLpNorm (heightGap η (refCutoff v) v ξ T z 1) 2 P := by
    intro k
    by_contra hk
    refine hcon ⟨k + 2, by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], ?_⟩
    intro v hv hv1 Ω _ P _ ξ hξ T hT z hz
    by_contra h
    exact hk ⟨v, Ω, _, P, inferInstance, ξ, T, z, hv, hv1, hξ, hT, hz, not_le.1 h⟩
  choose v Ω mΩ P hP ξ T z hv hv1 hξ hT hz hfail using key
  -- the normalised gap
  have hA (k : ℕ) : 1 ≤ twoEndedGrowthSize η (refCutoff (v k)) (v k) (P k) (ξ k) (T k) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hT2 (k : ℕ) : 2 ≤ T k := by linarith [hT k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hnorm (k : ℕ) : ENNReal.ofReal a < eLpNorm (heightGap η (refCutoff (v k))
      (v k) (ξ k) (T k) (z k) (twoEndedGrowthSize η (refCutoff (v k)) (v k) (P k) (ξ k) (T k))⁻¹)
      2 (P k) := by
    set A := twoEndedGrowthSize η (refCutoff (v k)) (v k) (P k) (ξ k) (T k)
    have hA0 : 0 < A := lt_of_lt_of_le one_pos (hA k)
    have hsmul : heightGap η (refCutoff (v k)) (v k) (ξ k) (T k) (z k) A⁻¹ =
        A⁻¹ • heightGap η (refCutoff (v k)) (v k) (ξ k) (T k) (z k) 1 := by
      funext ω
      simp only [heightGap, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hA0)]
    have h := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (inv_pos.2 hA0)).ne'
      ENNReal.ofReal_ne_top (hfail k)
    rwa [← ENNReal.ofReal_mul (inv_pos.2 hA0).le, show A⁻¹ * (a * A) = a by field_simp] at h
  -- the tori
  have key2 := fun k : ℕ => exists_torus_gap (η := η) (Strong.starCutoff_pos (v k)) (hv k).le
      (hξ k).toIsWhiteNoise (hT2 k) (z k) _ ha (hnorm k)
      (k * growthRadius η (refCutoff (v k)) (v k) (P k) (ξ k) (T k) + 8)
  choose l hlL hltop hdl Ω' mΩ' P' ξl hP' hξl hgap using key2
  have hl8 (k : ℕ) : 8 ≤ l k := by
    refine le_trans ?_ (hlL k)
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (k : ℝ) * growthRadius η (refCutoff (v k)) (v k) (P k) (ξ k) (T k) :=
      mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
    linarith
  let S : ℕ → KernelScale 1 := fun k =>
    { Ωp := Ω k, mp := mΩ k, Pp := P k, probPp := hP k, ξp := ξ k, whiteP := hξ k,
      side := l k, side_ge := hl8 k, side_lt := hltop k, Ω := Ω' k, m := mΩ' k, P := P' k,
      probP := hP' k, ξ := ξl k, white := hξl k, d := refCutoff (v k), v := v k,
      window := Strong.starCutoff_twoSidedWindow (hv k) (hv1 k), T := T k }
  have hrad (k : ℕ) : 0 < (S k).radius η := by
    change 0 < Real.sqrt (T k * twoEndedGrowthSize η (refCutoff (v k)) (v k) (P k) (ξ k) (T k))
    exact Real.sqrt_pos.2 (mul_pos (by linarith [hT2 k]) (lt_of_lt_of_le one_pos (hA k)))
  have hS : IsJointScaling η S := by
    constructor
    · refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
      change (k : ℝ) ≤ T k
      linarith [hT k]
    · refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
      change (k : ℝ) ≤ (l k).toReal / (S k).radius η
      rw [le_div_iff₀ (hrad k)]
      have h1 : (k : ℝ) * (S k).radius η + 8 ≤ (l k).toReal := by
        have := ENNReal.toReal_mono (hltop k).ne (hlL k)
        rwa [ENNReal.toReal_ofReal (by
          have : 0 ≤ (k : ℝ) * (S k).radius η := mul_nonneg (Nat.cast_nonneg k) (hrad k).le
          change 0 ≤ (k : ℝ) * (S k).radius η + 8
          linarith)] at this
      linarith
  have hτ : 6 * lam ≤ 1 / 2 := by linarith
  have hlim := ((hest S hS).2.2 1 0 1 0 1 (6 * lam) le_rfl (by norm_num) (by norm_num)
    (by simp; linarith) (by linarith)).2
  -- each term of the sequence is large
  have hbig (k : ℕ) : ENNReal.ofReal (3 / 4 * a) <
      eLpNorm (fun ω => kernelModulus 1 (6 * lam) (fun x y => (S k).landscape η 0 1 x y ω)
        (fun x y => (S k).landscape η 0 1 x y ω)) (ENNReal.ofReal 2) (S k).P := by
    refine (hgap k).trans_le ?_
    rw [ENNReal.ofReal_ofNat]
    have hm : Measurable (heightGap η (refCutoff (v k)) (v k) (ξl k) (T k) (z k)
        (twoEndedGrowthSize η (refCutoff (v k)) (v k) (P k) (ξ k) (T k))⁻¹) :=
      measurable_heightGap (η := η) (Strong.starCutoff_pos (v k)) (hv k).le (hdl k)
        (hξl k).toIsWhiteNoise (hT2 k) (z k) _
    refine eLpNorm_mono_enorm hm.aestronglyMeasurable fun ω => ?_
    set r := (S k).radius η
    have hr := hrad k
    have hzr : ‖r⁻¹ • z k‖ ≤ 3 * lam := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
      have := hz k
      change ‖z k‖ ≤ 3 * lam * r at this
      linarith
    have hcond : ‖r⁻¹ • z k‖ < 1 ∧ ‖r⁻¹ • z k‖ < 1 ∧ ‖(0 : Plane)‖ < 1 ∧ ‖(0 : Plane)‖ < 1 ∧
        ‖r⁻¹ • z k - 0‖ + ‖r⁻¹ • z k - 0‖ ≤ 6 * lam := by
      simp only [norm_zero, sub_zero]
      refine ⟨by linarith, by linarith, one_pos, one_pos, by linarith⟩
    rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
    have heq := landscape_sub (S k) η (z k) hr.ne' ω
    change ENNReal.ofReal |heightGap η (S k).d (S k).v (S k).ξ (S k).T (z k)
      ((S k).size η (S k).T)⁻¹ ω| ≤ _
    rw [← heq]
    exact le_iSup_of_le (r⁻¹ • z k) (le_iSup_of_le (r⁻¹ • z k) (le_iSup_of_le 0
      (le_iSup_of_le 0 (le_iSup_of_le hcond le_rfl))))
  have hge : ENNReal.ofReal (3 / 4 * a) ≤ limsup (fun k => eLpNorm (fun ω => kernelModulus 1
      (6 * lam) (fun x y => (S k).landscape η 0 1 x y ω) (fun x y => (S k).landscape η 0 1 x y ω))
      (ENNReal.ofReal 2) (S k).P) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun k => (hbig k).le)
  have hfin := (hge.trans hlim)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have h6 : a = 2 * (C * (6 * lam) ^ (δ / 4)) := by
    rw [hadef, hC₁def, Real.mul_rpow (by norm_num) hlam.le]
    ring
  have hb : 0 < C * (6 * lam) ^ (δ / 4) := by positivity
  rw [h6, one_pow, mul_one] at hfin
  linarith

end KPZ.SHF.ExitProof
