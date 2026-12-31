module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Designated.Contacts
import KPZ.Proofs.Sec05.ContactSquare.TorusVolume
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.Weight

/-!
# Integral of the designated-pair profile

The weight `ρ_D L` in Step 3 of the proof of Proposition 5.10 has mass bounded by
a constant times `Γ_D/Γ_λ` in any translate of the torus cell.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

/-- The nonnegative designated density at a single difference. -/
@[expose] public noncomputable def rho (η : Mollifier) (l : ℝ≥0∞) (D : ℝ) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (periodize l (rescale D η.autocorr) x)

public theorem measurable_rho (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l) {D : ℝ} (hD : 0 < D) :
    Measurable (rho η l D) :=
  (resolvent_continuous_periodize_autocorr η hD hl).measurable.ennreal_ofReal

public theorem rho_zero_of_far (η : Mollifier) (l : ℝ≥0∞) {D : ℝ} (hD : 0 < D)
    {x : Plane} (hx : D / 4 < torusNorm l x) :
    rho η l D x = 0 := by
  have he (β : lattice l) : rescale D η.autocorr (x - β) = 0 := by
    apply resolvent_rescale_autocorr_vanishes η hD
    exact hx.trans_le (by simpa only [torusNorm, dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := x) β.property)
  simp [rho, periodize, he]

/-- The endpoint factor as a nonnegative function of a torus difference. -/
@[expose] public noncomputable def weight (η : Mollifier) (l : ℝ≥0∞) (d v r : ℝ)
    (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (factor η d v r (torusNorm l x))

public theorem measurable_weight (η : Mollifier) (l : ℝ≥0∞) (d v r : ℝ) :
    Measurable (weight η l d v r) :=
  (measurable_factor η d v r).ennreal_ofReal.comp
    (Metric.continuous_infDist_pt (lattice l)).measurable

/-- The profile integral is uniform in the position of the other endpoint. -/
public theorem exists_profile_integral (η : Mollifier) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {l : ℝ≥0∞} {d v D r : ℝ},
      1 ≤ l → WeakCoupling η (2 * Real.pi) d v → d ≤ D → D ≤ r → r ≤ 1 →
      ∀ (z : Plane) (rev : Bool),
        (∫⁻ y in cell l, rho η l D (if rev then z - y else y - z) *
          weight η l d v r (if rev then z - y else y - z)) ≤
          B * ENNReal.ofReal (gammaFactor η d v D / gammaFactor η d v r) := by
  let C := (4 * Real.pi : ℝ)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) Real.pi_pos.le
  let A := ENNReal.ofReal (η.autocorr 0)
  let s := ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ 1 * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ (2 : ℝ)
  have hs : s < ⊤ := dyadic_series_finite _ (by norm_num)
  refine ⟨A * (ENNReal.ofReal C * (1 + s)), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hs⟩)), ?_⟩
  intro l d v D r hl hw hdD hDr hr z rev
  let μ : Measure Plane := volume.restrict (cell l)
  let τ (y : Plane) := torusNorm l (y - z)
  let Γ := gammaFactor η d v
  let U := {y | τ y ≤ D}
  let ψ := fun y : Plane => if rev then z - y else y - z
  have hL : 0 < l := zero_lt_one.trans_le hl
  have hD := hw.d_pos.trans_le hdD
  have hD₁ := hDr.trans hr
  have hmτ : Measurable τ := (Metric.continuous_infDist_pt (lattice l)).measurable.comp
    (measurable_id.sub_const z)
  have hU : MeasurableSet U := measurableSet_le hmτ measurable_const
  have hψ (y : Plane) : torusNorm l (ψ y) = τ y := by
    cases rev
    · rfl
    · change torusNorm l (z - y) = _
      rw [show z - y = -(y - z) by abel, resolvent_torusNorm_neg]
  have hΓD : 0 < Γ D := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hD₁)
  have hΓr : 0 < Γ r := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr)
  have hcoef : 0 ≤ Γ D / Γ r := div_nonneg hΓD.le hΓr.le
  let J := ENNReal.ofReal (D ^ 2)
  have hJ : J ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let K := ENNReal.ofReal C * J
  have hsmall (u : ℝ) (hu : 0 < u) : μ {y | τ y ≤ u} ≤ ENNReal.ofReal (C * u ^ 2) :=
    ContactSquare.volume_torus_close_le hL z hu
  have hμU : μ.restrict U univ ≤ K := by
    rw [Measure.restrict_apply_univ]
    change μ U ≤ ENNReal.ofReal C * ENNReal.ofReal (D ^ 2)
    rw [← ENNReal.ofReal_mul hC]
    exact hsmall _ hD
  have hj (j : ℕ) :
      ∫⁻ y, contact d D τ j y ∂μ.restrict U ≤ K * (ENNReal.ofReal (1 / 2 : ℝ) ^ 2) ^ j := by
    let V := {y | d ≤ dyadic D j ∧ τ y ≤ dyadic D j}
    have hV : MeasurableSet V := (measurableSet_le
      (measurable_const (a := d) : Measurable fun _ : Plane => d)
      (measurable_const (a := dyadic D j))).inter
      (measurableSet_le hmτ measurable_const)
    rw [contact, lintegral_indicator_one hV]
    calc
      _ ≤ μ {y | τ y ≤ dyadic D j} := (Measure.restrict_le_self (μ := μ) (s := U) V).trans (measure_mono fun _ hy => hy.2)
      _ ≤ ENNReal.ofReal (C * dyadic D j ^ 2) := hsmall _ (dyadic_pos hD j)
      _ = _ := by
        dsimp only [K, J, dyadic]
        rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (sq_nonneg D)]
        rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 2),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  have hs' : (∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ 1 * (ENNReal.ofReal (1 / 2 : ℝ) ^ 2) ^ j) = s := by
    apply tsum_congr
    intro j
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_mul,
      ← pow_mul, Nat.mul_comm]
  have hlog :
      (∫⁻ y, ENNReal.ofReal (factor η d v D (τ y)) ∂μ.restrict U) ≤ K * (1 + s) := by
    have h := lintegral_factor_pow_le (μ.restrict U) hw hdD hD₁ hmτ 1 hj
    rw [hs'] at h
    simp only [pow_one] at h
    exact h.trans (by rw [mul_add, mul_one]; exact add_le_add hμU le_rfl)
  have hρ (y : Plane) : rho η l D (ψ y) ≤ A / J := by
    apply (ENNReal.ofReal_le_ofReal (resolvent_periodize_autocorr_bounds η hD hL
      ((ENNReal.ofReal_le_one.mpr hD₁).trans hl) (ψ y)).2).trans_eq
    rw [rescale, smul_zero, mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity : 0 < D ^ 2)]
  have hpoint (y : Plane) :
      rho η l D (ψ y) * weight η l d v r (ψ y) ≤
        (A / J * ENNReal.ofReal (Γ D / Γ r)) *
          U.indicator (fun y => ENNReal.ofReal (factor η d v D (τ y))) y := by
    by_cases hy : y ∈ U
    · have hτ : τ y ≤ D := hy
      rw [indicator_of_mem hy]
      have he : weight η l d v r (ψ y) =
          ENNReal.ofReal (Γ D / Γ r) * ENNReal.ofReal (factor η d v D (τ y)) := by
        rw [weight, hψ, ← ENNReal.ofReal_mul hcoef, factor, factor,
          min_eq_left (hτ.trans hDr), min_eq_left hτ]
        congr 1
        change Γ (τ y) / Γ r = Γ D / Γ r * (Γ (τ y) / Γ D)
        field_simp [hΓD.ne']
      rw [he, ← mul_assoc]
      gcongr
      exact hρ y
    · have hy' : D < τ y := lt_of_not_ge hy
      rw [rho_zero_of_far η l hD (by rw [hψ]; linarith), zero_mul]
      exact zero_le
  calc
    _ ≤ ∫⁻ y, (A / J * ENNReal.ofReal (Γ D / Γ r)) *
        U.indicator (fun y => ENNReal.ofReal (factor η d v D (τ y))) y ∂μ :=
      lintegral_mono hpoint
    _ ≤ (A / J * ENNReal.ofReal (Γ D / Γ r)) * (K * (1 + s)) := by
      have hm : Measurable (fun y => ENNReal.ofReal (factor η d v D (τ y))) :=
        ((measurable_factor η d v D).comp hmτ).ennreal_ofReal
      rw [lintegral_const_mul _ (hm.indicator hU), lintegral_indicator hU]
      exact mul_le_mul_right hlog _
    _ = _ := by
      dsimp only [K]
      rw [div_eq_mul_inv]
      calc
        _ = (J⁻¹ * J) * (A * (ENNReal.ofReal C * (1 + s)) * ENNReal.ofReal (Γ D / Γ r)) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hJ ENNReal.ofReal_ne_top, one_mul]

end KPZ.Designated
