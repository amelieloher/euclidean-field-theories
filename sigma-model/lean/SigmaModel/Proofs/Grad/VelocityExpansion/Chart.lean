module

public import SigmaModel.Proofs.Stiff.DiskExtension.Cut
public import SigmaModel.Proofs.Stiff.WallLimit.Geometry

/-!
# Coordinate chart errors for GradVelocityExpansion
P2:L3357–3361. Pointwise bounds reduce the chart truncation to high moments.
-/

public section

namespace SigmaModel.GradVelocityExpansion

open Compact Stiff Filter
open scoped Topology

noncomputable section

variable {d : ℕ} (χ : PassProfile (1/32) (1/16))

private theorem norm_cut_le_self (τ : ℝ) (z : Amb d) :
    ‖cutCoord χ τ z‖ ≤ ‖z‖ := by
  rw [cutCoord, norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2

theorem norm_cut_sub_le {τ : ℝ} (hτ : 0 < τ) (z : Amb d) :
    ‖cutCoord χ τ z - z‖ ≤ (32 / τ) ^ 3 * ‖z‖ ^ 4 := by
  by_cases hz : ‖z‖ ≤ τ / 32
  · rw [CentreDiskExtension.cut_eq_self χ hτ hz, sub_self, norm_zero]
    positivity
  have h : 1 ≤ 32 / τ * ‖z‖ := by
    have hh : τ ≤ 32 * ‖z‖ := by linarith [lt_of_not_ge hz]
    calc
      1 = τ⁻¹ * τ := (inv_mul_cancel₀ hτ.ne').symm
      _ ≤ τ⁻¹ * (32 * ‖z‖) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  calc
    ‖cutCoord χ τ z - z‖ = |χ.f (‖z‖ / τ) - 1| * ‖z‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul, cutCoord]
    _ ≤ ‖z‖ := by
      rw [abs_of_nonpos (sub_nonpos.mpr (χ.bounds _).2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(χ.bounds (‖z‖ / τ)).1])
    _ ≤ (32 / τ * ‖z‖)^3 * ‖z‖ := by
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h)
    _ = _ := by ring

private theorem height_bounds {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    |Real.sqrt (1-r^2)-1| ≤ r^2 ∧
      |Real.sqrt (1-r^2)-1+r^2/2| ≤ r^4 := by
  have h0 : 0 ≤ 1-r^2 := by nlinarith
  set s := Real.sqrt (1-r^2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    rw [hs]
    simpa using Real.sqrt_le_sqrt (show 1-r^2 ≤ 1 from sub_le_self _ (sq_nonneg _))
  have hsq : s^2 = 1-r^2 := Real.sq_sqrt h0
  have hb : 1-s ≤ r^2 := by nlinarith only [hsq, mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have he : s-1+r^2/2 = -((1-s)^2)/2 := by
    linear_combination (1/2) * hsq
  rw [abs_of_nonpos (sub_nonpos.mpr hs1), he, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hs1) hb 2
  constructor
  · linarith only [hb]
  · nlinarith only [h, sq_nonneg (r^2), show (r^2)^2 = r^4 by ring]

theorem chart_sub_linear {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {T : Amb (d+1)} (hT : ‖T‖ = 1) (E : Amb d →ₗᵢ[ℝ] Amb (d+1)) (z : Amb d) :
    ‖spinAt T E (cutCoord χ τ z) - T - E z‖ ≤
      ‖z‖^2 + (32 / τ)^3 * ‖z‖^4 := by
  set u := cutCoord χ τ z
  have hu : ‖u‖ ≤ 1 := (CentreDiskExtension.norm_cut_le χ hτ z).trans (by linarith)
  have h := (height_bounds (norm_nonneg u) hu).1
  have he : spinAt T E u - T - E z =
      (Real.sqrt (1-‖u‖^2)-1) • T + E (u-z) := by
    simp only [spinAt, sub_smul, one_smul, map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, E.norm_map, Real.norm_eq_abs]
  exact add_le_add (h.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le_self χ τ z) 2))
    (norm_cut_sub_le χ hτ z)

theorem chart_sub_quadratic {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {T : Amb (d+1)} (hT : ‖T‖ = 1) (E : Amb d →ₗᵢ[ℝ] Amb (d+1)) (z : Amb d) :
    ‖spinAt T E (cutCoord χ τ z) - ((1-‖z‖^2/2) • T + E z)‖ ≤
      (1 + 2 * (32 / τ)^3) * ‖z‖^4 := by
  set u := cutCoord χ τ z
  set r := ‖z‖
  have hu : ‖u‖ ≤ 1 := (CentreDiskExtension.norm_cut_le χ hτ z).trans (by linarith)
  have huz : ‖u‖ ≤ r := norm_cut_le_self χ τ z
  have h := (height_bounds (norm_nonneg u) hu).2
  have he : spinAt T E u - ((1-r^2/2) • T + E z) =
      (Real.sqrt (1-‖u‖^2)-1+‖u‖^2/2) • T +
        ((r^2-‖u‖^2)/2) • T + E (u-z) := by
    rw [spinAt, map_sub]
    have e : Real.sqrt (1 - ‖u‖ ^ 2) - 1 + ‖u‖ ^ 2 / 2 + (r^2 - ‖u‖^2)/2 =
        Real.sqrt (1 - ‖u‖ ^ 2) - (1-r^2/2) := by ring
    rw [← add_smul, e, sub_smul (Real.sqrt (1-‖u‖^2)) (1-r^2/2) T]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul, hT, mul_one, E.norm_map, Real.norm_eq_abs]
  have hd : |(r^2-‖u‖^2)/2| ≤ (32 / τ)^3 * r^4 := by
    by_cases hz : r ≤ τ / 32
    · rw [show u = z from CentreDiskExtension.cut_eq_self χ hτ hz]
      simp only [r, sub_self, zero_div, abs_zero]
      positivity
    have hs := pow_le_pow_left₀ (norm_nonneg _) huz 2
    rw [abs_of_nonneg (by linarith only [hs])]
    have hr : τ / 32 < r := lt_of_not_ge hz
    have hm : 1 ≤ 32 / τ * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      linarith
    have hp : 1 ≤ (32 / τ * r)^2 := one_le_pow₀ hm
    have hτ' : 1 ≤ 32/τ := (le_div_iff₀ hτ).mpr (by linarith)
    have hh : 1 ≤ (32/τ)^3 * r^2 := by
      calc
        1 ≤ (32/τ*r)^2 := hp
        _ ≤ (32/τ*r)^2 * (32/τ) := le_mul_of_one_le_right (sq_nonneg _) hτ'
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
    nlinarith only [this, sq_nonneg ‖u‖, sq_nonneg r]
  have h1 := h.trans (pow_le_pow_left₀ (norm_nonneg _) huz 4)
  have h2 := norm_cut_sub_le χ hτ z
  change _ ≤ (1 + 2 * (32/τ)^3) * r^4
  nlinarith only [h1, hd, h2]

private theorem hasFDerivAt_spinAt {T : Amb (d+1)} (E : Amb d →ₗᵢ[ℝ] Amb (d+1))
    {z : Amb d} (hz : ‖z‖ < 1) :
    HasFDerivAt (spinAt T E)
      (E.toContinuousLinearMap -
        ((Real.sqrt (1-‖z‖^2))⁻¹ • innerSL ℝ z).smulRight T) z := by
  have hp : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hn := (hasFDerivAt_id z).norm_sq
  have hs := ((hasFDerivAt_const (1 : ℝ) z).sub hn).sqrt hp.ne'
  have h := (hs.smul_const T).add E.toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (spinAt T E) _ z at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, id_eq, Pi.sub_apply,
    add_apply, zero_sub, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, two_nsmul, ← two_mul, smul_eq_mul]
  have hcoef : (1 / (2 * Real.sqrt (1 - ‖z‖^2))) * (- (2 * inner ℝ z a)) =
      -((Real.sqrt (1 - ‖z‖^2))⁻¹ * inner ℝ z a) := by
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  change (1 / (2 * Real.sqrt (1 - ‖z‖^2)) * (-(2 * inner ℝ z a))) • T +
    E a = E a - ((Real.sqrt (1 - ‖z‖^2))⁻¹ * inner ℝ z a) • T
  rw [hcoef, neg_smul]
  abel

theorem chart_derivative_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ (T : Amb (d+1)), ‖T‖ = 1 → ∀ E : Amb d →ₗᵢ[ℝ] Amb (d+1),
      ContDiff ℝ 1 (fun z => spinAt T E (cutCoord χ τ z)) ∧
      ∀ z a,
        ‖fderiv ℝ (fun z => spinAt T E (cutCoord χ τ z)) z a‖ ≤ K * ‖a‖ ∧
        ‖fderiv ℝ (fun z => spinAt T E (cutCoord χ τ z)) z a - E a‖ ≤
          (2 * ‖z‖ + (K + 1) * (32 / τ)^2 * ‖z‖^2) * ‖a‖ := by
  obtain ⟨M, hM, hcut⟩ := CentreDiskExtension.cut_derivative_bounds (d := d) χ
  refine ⟨3*M, by positivity, ?_⟩
  intro τ hτ hτ1 T hT E
  have hc := (CentreDiskExtension.contDiff_cut (d := d) χ hτ).of_le
    (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  have hu (z : Amb d) : ‖cutCoord χ τ z‖ ≤ 1/16 :=
    (CentreDiskExtension.norm_cut_le χ hτ z).trans (by linarith)
  have hpos (z : Amb d) : 1-‖cutCoord χ τ z‖^2 > 0 := by
    have hh := hu z
    nlinarith [norm_nonneg (cutCoord χ τ z)]
  refine ⟨?_, ?_⟩
  · exact (((contDiff_const.sub (hc.norm_sq ℝ)).sqrt fun z => (hpos z).ne').smul
      contDiff_const).add (E.toContinuousLinearMap.contDiff.comp hc)
  intro z a
  set u := cutCoord χ τ z
  set J := fderiv ℝ (cutCoord χ τ) z
  have hJ : ‖J‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hM.le ?_
    intro x hx
    exact (hcut τ hτ z x 0 hx.le (by simp)).1
  have hs : 1/2 ≤ Real.sqrt (1-‖u‖^2) := by
    have hh : (1/2 : ℝ)^2 ≤ 1-‖u‖^2 := by
      have := hu z
      nlinarith [norm_nonneg u]
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)] using Real.sqrt_le_sqrt hh
  have hs' : (Real.sqrt (1-‖u‖^2))⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < Real.sqrt (1-‖u‖^2))]
    linarith
  have hchain := (hasFDerivAt_spinAt (T := T) E (lt_of_le_of_lt (hu z) (by norm_num))).comp z
    (hc.differentiable (by norm_num) z).hasFDerivAt
  have he : fderiv ℝ (fun z => spinAt T E (cutCoord χ τ z)) z a =
      E (J a) - ((Real.sqrt (1-‖u‖^2))⁻¹ * inner ℝ u (J a)) • T := by
    change fderiv ℝ (spinAt T E ∘ cutCoord χ τ) z a = _
    rw [hchain.fderiv]
    rfl
  have hn (v : Amb d) :
      ‖((Real.sqrt (1-‖u‖^2))⁻¹ * inner ℝ u v) • T‖ ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [norm_smul, hT, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hs' (abs_real_inner_le_norm _ _) (abs_nonneg _) (by norm_num)).trans_eq
      (by ring)
  have hJa : ‖J a‖ ≤ M * ‖a‖ :=
    (J.le_opNorm a).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg a))
  have hfull : ‖fderiv ℝ (fun z => spinAt T E (cutCoord χ τ z)) z a‖ ≤ 3*M*‖a‖ := by
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add_right (hn _) _).trans ?_)
    rw [E.norm_map]
    have hu1 : ‖u‖ ≤ 1 := (hu z).trans (by norm_num)
    calc
      ‖J a‖ + 2 * ‖u‖ * ‖J a‖ ≤ ‖J a‖ + 2 * ‖J a‖ := by gcongr; linarith
      _ ≤ _ := by linarith only [hJa]
  refine ⟨hfull, ?_⟩
  by_cases hz : ‖z‖ < τ/32
  · have hj : J = ContinuousLinearMap.id ℝ (Amb d) := by
      have hev : cutCoord χ τ =ᶠ[nhds z] id := by
        have hv := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
        filter_upwards [hv] with v hv
        exact CentreDiskExtension.cut_eq_self χ hτ hv.le
      exact hev.fderiv_eq.trans (fderiv_id)
    rw [he, hj, ContinuousLinearMap.id_apply, sub_sub_cancel_left, norm_neg]
    refine (hn a).trans ?_
    gcongr
    have hu' := norm_cut_le_self χ τ z
    nlinarith only [hu', show 0 ≤ (3*M+1)*(32/τ)^2*‖z‖^2 by positivity]
  · have hz' : 1 ≤ (32/τ)*‖z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      linarith [le_of_not_gt hz]
    have hsq : 1 ≤ (32/τ)^2 * ‖z‖^2 := by simpa only [mul_pow] using one_le_pow₀ (n := 2) hz'
    refine (norm_sub_le _ _).trans ((add_le_add_left hfull _).trans ?_)
    rw [E.norm_map, ← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg a)
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ 3*M+1) hsq
    linarith only [h, norm_nonneg z, show
      (3*M+1)*((32/τ)^2*‖z‖^2) = (3*M+1)*(32/τ)^2*‖z‖^2 by ring]

end
end SigmaModel.GradVelocityExpansion
