module

public import SigmaModel.Statements.Cluster.Profile
import SigmaModel.Proofs.Cluster.Profile.Differentiation
import SigmaModel.Proofs.Cluster.Profile.Values
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Annular profile and uniform derivative estimates

`ScreenProfile`, x.s1415.profile, L5856–L5860. For positive derivative orders,
the integrand jet is supported where `‖z‖ / 2 ≤ t ≤ ‖z‖`.
-/

public section

open MeasureTheory Set

namespace SigmaModel

private theorem profile_integrand_jet_zero {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    {i : ℕ} (hi : 0 < i) {z : Amb 2} {t : ℝ} (ht : 0 < t)
    (h : t ∉ Icc (‖z‖ / 2) ‖z‖) :
    iteratedFDeriv ℝ i (fun y => χ (t⁻¹ • y) / t) z = 0 := by
  rw [ScreenProfile.integrand_jet hχ]
  have hs : ‖t⁻¹ • z‖ = ‖z‖ / t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul]
  rcases not_and_or.mp (show ¬ (‖z‖ / 2 ≤ t ∧ t ≤ ‖z‖) from h) with hlow | hhigh
  · rw [ScreenProfile.cutoff_jet_zero_of_large hχ i (by
      rw [hs, lt_div_iff₀ ht]
      linarith [lt_of_not_ge hlow]), smul_zero]
  · rw [ScreenProfile.cutoff_jet_zero_of_small hχ hi.ne' (by
      rw [hs, div_lt_iff₀ ht, one_mul]
      exact lt_of_not_ge hhigh), smul_zero]

private theorem profile_integral_jet_bound {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    {i : ℕ} (hi : 0 < i) {z : Amb 2} (hz : 0 < ‖z‖) {u v : ℝ} (hu : 0 < u)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M) :
    ‖∫ t in Ioc u v, iteratedFDeriv ℝ i (fun y => χ (t⁻¹ • y) / t) z‖ ≤
      M * 2 ^ i / ‖z‖ ^ i := by
  let μ := volume.restrict (Ioc u v)
  let R := ‖z‖ / 2
  let S := Icc R ‖z‖
  let K := R⁻¹ ^ (i + 1) * M
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :
      ∀ᵐ t ∂μ, ‖iteratedFDeriv ℝ i (fun y => χ (t⁻¹ • y) / t) z‖ ≤
        S.indicator (fun _ => K) t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc u v) measurableSet_Ioc]
      with t ht
    have ht0 := hu.trans ht.1
    by_cases htS : t ∈ S
    · rw [indicator_of_mem htS, ScreenProfile.integrand_jet hχ, norm_smul, norm_pow,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
      have hinv := (inv_le_inv₀ ht0 hR).mpr htS.1
      exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr ht0).le hinv _) (hM _)
        (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem htS, profile_integrand_jet_zero hχ hi ht0 htS, norm_zero]
  have hmeasure : μ.real S ≤ R := by
    rw [measureReal_restrict_apply measurableSet_Icc]
    calc
      _ ≤ volume.real S := measureReal_mono inter_subset_left (by simp [S, Real.volume_Icc])
      _ = R := by rw [Real.volume_real_Icc]; dsimp [R]; rw [max_eq_left (by linarith)]; ring
  calc
    _ ≤ ∫ t, S.indicator (fun _ => K) t ∂μ :=
      norm_integral_le_of_norm_le ((integrable_const K).indicator measurableSet_Icc) hmajor
    _ = μ.real S * K := integral_indicator_const K measurableSet_Icc
    _ ≤ R * K := mul_le_mul_of_nonneg_right hmeasure hK
    _ = M * 2 ^ i / ‖z‖ ^ i := by
      calc
        R * K = (R * R⁻¹) * ((R⁻¹) ^ i * M) := by dsimp [K]; rw [pow_succ']; ring
        _ = M * 2 ^ i / ‖z‖ ^ i := by
          rw [mul_inv_cancel₀ hR.ne', one_mul]
          simp only [R, div_eq_mul_inv]
          ring

private theorem screenProfile_smooth {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) : ContDiff ℝ (⊤ : ℕ∞) (screenProfile χ u v) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro r _
  exact contDiff_const.mul (ScreenProfile.integral_jet hχ hu huv r).1

private theorem screenProfile_jet_bound {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    {i : ℕ} (hi : 0 < i) {z : Amb 2} (hz : 0 < ‖z‖) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hlog : 0 < screenProfileLog u v)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (screenProfile χ u v) z‖ ≤
      (M * 2 ^ i) / (screenProfileLog u v * ‖z‖ ^ i) := by
  have J := ScreenProfile.integral_jet hχ hu huv i
  change ‖iteratedFDeriv ℝ i
    (fun y => (screenProfileLog u v)⁻¹ • ∫ t in u..v, χ (t⁻¹ • y) / t) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' J.1.contDiffAt, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hlog), J.2 z i le_rfl]
  calc
    _ ≤ (screenProfileLog u v)⁻¹ * (M * 2 ^ i / ‖z‖ ^ i) :=
      mul_le_mul_of_nonneg_left (profile_integral_jet_bound hχ hi hz hu hM0 hM)
        (inv_pos.mpr hlog).le
    _ = _ := by field_simp

theorem ScreenProfile.proof : ScreenProfile.Stmt := by
  intro χ hχ
  obtain ⟨B, hB, hvalues⟩ := ScreenProfile.bounded χ hχ
  obtain ⟨M₁, hM₁, hb₁⟩ := ScreenProfile.cutoff_jet_bounded hχ 1
  obtain ⟨M₂, _, hb₂⟩ := ScreenProfile.cutoff_jet_bounded hχ 2
  let M := max M₁ M₂
  have hM : 0 ≤ M := hM₁.trans (le_max_left _ _)
  refine ⟨B + 4 * M, by positivity, fun u v hu hv => ?_⟩
  obtain ⟨hint, hlog, heven, hone, hzero⟩ := ScreenProfile.values χ hχ hu hv
  have hl : 0 < screenProfileLog u v := zero_lt_one.trans_le hlog
  have huv := ScreenProfile.inner_le_outer hu hv
  refine ⟨hint, hl, screenProfile_smooth hχ hu huv, heven, fun z => ?_, hone, hzero,
    fun i hi hi₂ z hz => ?_⟩
  · exact (hvalues u v hu hv z).trans (by linarith)
  · have hb : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := by
      intro x
      interval_cases i
      · exact (hb₁ x).trans (le_max_left _ _)
      · exact (hb₂ x).trans (le_max_right _ _)
    have hp : (2 : ℝ) ^ i ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℕ) := pow_le_pow_right₀ (by norm_num) hi₂
        _ = 4 := by norm_num
    apply (screenProfile_jet_bound hχ (by omega) hz hu huv hl hM hb).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hp hM]

end SigmaModel
