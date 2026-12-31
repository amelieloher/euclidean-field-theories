module

public import SigmaModel.Proofs.Grad.VelocityExpansion.Chart
public import SigmaModel.Proofs.Grad.VelocityExpansion.MomentCalculus

/-!
# Integrated chart errors for GradVelocityExpansion
P2:L3357–3361. The strength threshold makes the noise smaller than the cube of the
cutoff. The high moment bounds then pay for the inverse powers of the cutoff.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.GradVelocityExpansion

open Compact Stiff GradVelocityPositiveForms

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

theorem spin_chart_moments (χ : PassProfile (1/32) (1/16)) {τ H l m : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hH : 1 ≤ H) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    {T : Amb (d+1)} (hT : ‖T‖ = 1) (E : Amb d →ₗᵢ[ℝ] Amb (d+1))
    {Z : Ω → Amb d} (hz : MomentBound μ 16 Z m) (hml : m ≤ H*l) (hmτ : m ≤ H*τ^3) :
    let q := fun z => spinAt T E (cutCoord χ τ (Z z))
    let K := (1 + 2*32^3) * H^4
    MomentBound μ 4 (fun z => q z - T - E (Z z)) (K*l^2) ∧
    MomentBound μ 2 (fun z => q z - ((1-‖Z z‖^2/2) • T + E (Z z))) (K*l^3) := by
  intro q K
  have hm0 := hz.nonneg
  have hH0 : 0 ≤ H := by linarith
  have hq : AEStronglyMeasurable q μ := by
    have hc := (CentreDiskExtension.contDiff_cut (d := d) χ hτ).continuous
    have hg : Continuous (spinAt T E) := by unfold spinAt; fun_prop
    exact (hg.comp hc).comp_aestronglyMeasurable hz.mem.aestronglyMeasurable
  have hE := E.continuous.comp_aestronglyMeasurable hz.mem.aestronglyMeasurable
  have hpow₂ : MomentBound μ 4 (fun z => ‖Z z‖^2) (m^2) :=
    moment_power (p := 4) (n := 2) (by decide) (hz.lower (by norm_num))
  have hpow₄ : MomentBound μ 4 (fun z => ‖Z z‖^4) (m^4) :=
    moment_power (p := 4) (n := 4) (by decide) (hz.lower (by norm_num))
  have hmt : m/τ^3 ≤ H := by rwa [div_le_iff₀ (by positivity)]
  have hp : (32/τ)^3*m^4 ≤ 32^3*H^4*l^3 := by
    have h1 := pow_le_pow_left₀ hz.nonneg hml 3
    calc
      _ = 32^3 * (m/τ^3) * m^3 := by ring
      _ ≤ 32^3 * H * (H*l)^3 := by gcongr
      _ = _ := by ring
  have h₂ : m^2 ≤ H^4*l^2 := by
    have h := pow_le_pow_left₀ hz.nonneg hml 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH (by norm_num))
      (sq_nonneg _))
  have h₄ : m^4 ≤ H^4*l^3 := by
    have h := pow_le_pow_left₀ hz.nonneg hml 4
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl hl1 (by decide))
      (by positivity))
  constructor
  · have hs := hpow₂.add (hpow₄.mul_const (c := (32/τ)^3) (by positivity)) (by norm_num)
    refine (hs.dominated ((hq.sub aestronglyMeasurable_const).sub hE) ?_).mono ?_
    · intro z
      rw [Real.norm_of_nonneg (by positivity)]
      exact chart_sub_linear χ hτ hτ1 hT E (Z z)
    · have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl hl1
        (show (2 : ℕ) ≤ 3 by decide)) (show 0 ≤ 32^3*H^4 by positivity)
      dsimp only [K]
      linarith only [h₂, hp, h, show
        (1+2*32^3)*H^4*l^2 = H^4*l^2 + 2*(32^3*H^4*l^2) by ring,
        show 0 ≤ 32^3*H^4*l^2 by positivity]
  · have hs := (hpow₄.lower (p := 2) (by norm_num)).mul_const
      (c := 1+2*(32/τ)^3) (by positivity)
    have hcont : Continuous (fun z : Amb d => (1-‖z‖^2/2) • T + E z) :=
      ((continuous_const.sub ((continuous_norm.pow 2).div_const 2)).smul
        continuous_const).add E.continuous
    have hh := hcont.comp_aestronglyMeasurable hz.mem.aestronglyMeasurable
    refine (hs.dominated (hq.sub hh) ?_).mono ?_
    · intro z
      rw [Real.norm_of_nonneg (by positivity)]
      exact chart_sub_quadratic χ hτ hτ1 hT E (Z z)
    · dsimp only [K]
      linarith only [h₄, hp, show (1+2*(32/τ)^3)*m^4 =
        m^4+2*((32/τ)^3*m^4) by ring, show
        (1+2*32^3)*H^4*l^3 = H^4*l^3+2*(32^3*H^4*l^3) by ring]

theorem derivative_chart_moments (χ : PassProfile (1/32) (1/16)) {K : ℝ} (hK : 0 ≤ K)
    {τ H l m R : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hH : 0 ≤ H)
    {T : Amb (d+1)} (E : Amb d →ₗᵢ[ℝ] Amb (d+1))
    {Z r : Ω → Amb d} (hz : MomentBound μ 16 Z m) (hr : MomentBound μ 4 r R)
    (hml : m ≤ H*l) (hmτ : m ≤ H*τ^3)
    (hs : ContDiff ℝ 1 (fun z => spinAt T E (cutCoord χ τ z)))
    (hb : ∀ z a,
      ‖fderiv ℝ (fun z => spinAt T E (cutCoord χ τ z)) z a‖ ≤ K * ‖a‖ ∧
      ‖fderiv ℝ (fun z => spinAt T E (cutCoord χ τ z)) z a - E a‖ ≤
        (2 * ‖z‖ + (K + 1) * (32 / τ)^2 * ‖z‖^2) * ‖a‖) :
    let F := fun z => fderiv ℝ (fun z => spinAt T E (cutCoord χ τ z)) (Z z) (r z)
    MomentBound μ 4 F (K*R) ∧
      MomentBound μ 2 (fun z => F z - E (r z)) ((2*H+(K+1)*32^2*H^2)*l*R) := by
  intro F
  have hJ := (hs.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable
    hz.mem.aestronglyMeasurable
  have hF : AEStronglyMeasurable F μ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Amb d) (F := Amb (d+1))).continuous
      |>.comp_aestronglyMeasurable (hJ.prodMk hr.mem.aestronglyMeasurable)
  refine ⟨hr.scaled hF hK fun z => (hb (Z z) (r z)).1, ?_⟩
  have hm0 := hz.nonneg
  have hm₁ := (hz.lower (p := 4) (by norm_num)).norm.mul_const (c := 2) (by norm_num)
  have hm₂ : MomentBound μ 4 (fun z => ‖Z z‖^2) (m^2) :=
    moment_power (p := 4) (n := 2) (by decide) (hz.lower (by norm_num))
  have ht := (hm₁.add (hm₂.mul_const (c := (K+1)*(32/τ)^2) (by positivity))
    (by norm_num)).product hr
  refine (ht.dominated (hF.sub (E.continuous.comp_aestronglyMeasurable
    hr.mem.aestronglyMeasurable)) ?_).mono ?_
  · intro z
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact (hb (Z z) (r z)).2
  · have hmτ' : m/τ^2 ≤ H := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact hmτ.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hτ.le hτ1 (show (2 : ℕ) ≤ 3 by decide)) hH)
    have hh : (K+1)*(32/τ)^2*m^2 ≤ (K+1)*32^2*H^2*l := by
      calc
        _ = (K+1)*32^2*(m/τ^2)*m := by ring
        _ ≤ (K+1)*32^2*H*(H*l) := by gcongr
        _ = _ := by ring
    apply mul_le_mul_of_nonneg_right _ hr.nonneg
    linarith only [hh, hml, show (2*H+(K+1)*32^2*H^2)*l =
      2*(H*l)+(K+1)*32^2*H^2*l by ring]

end
end SigmaModel.GradVelocityExpansion

