module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Fourier
import YMFlow.Lib.Misc.Misc11

/-!
# YMFlow.Lib.Gaussian.XU1

Library subject `Gaussian`: lemmas of the Gaussian model of l.maxwell with the same type in M1 `Maxwell` and M2
`MaxwellCone`, copied here from MaxwellCone unchanged except for their namespace (and `private` dropped), with the two helpers
`integrableOn_exp_div_pow`, `tendsto_cdiv` that `integral_exp_div_cube` uses and `hsq_ne_zero_of` that `ae_kbox_ne` uses. Sources:

- `YMFlow.M2.Proofs.MaxwellCone` (`Fibre.lean`: `hsq_ne_zero_of`; `MaxwellCone.lean`: `ae_kbox_ne`; `Step1.lean`: `links_plane`;
  `Gauss.lean`: the integrals in `t`), this text
- `YMFlow.M1.Proofs.Maxwell`: `ae_kbox_ne`, `links_plane`, `integral_t`, `integrableOn_t`, `integrable_F`, `hasDerivAt_F`,
  `integral_exp_div_cube`, `exp_bound`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.Lib.Gaussian

open YMFlow

/-- `|h(k)|² ≠ 0` when one coordinate is in `[-π,π] \ {0}`. -/
theorem hsq_ne_zero_of {k : Dir → ℝ} {α : Dir} (h1 : -Real.pi ≤ k α) (h2 : k α ≤ Real.pi)
    (h0 : k α ≠ 0) : hsq k ≠ 0 := by
  have hcos : Real.cos (k α) < 1 := lt_of_le_of_ne (Real.cos_le_one _) fun h =>
    h0 ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 h)
  have e1 : Complex.normSq (hvec k α) = 2 - 2 * Real.cos (k α) := by
    unfold hvec
    rw [show Complex.I * (k α : ℂ) = (k α : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show (Real.cos (k α) : ℂ) + (Real.sin (k α) : ℂ) * Complex.I - 1 =
      ⟨Real.cos (k α) - 1, Real.sin (k α)⟩ by
        apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]]
    rw [Complex.normSq_mk]
    nlinarith [Real.sin_sq_add_cos_sq (k α)]
  have h3 : Complex.normSq (hvec k α) ≤ hsq k :=
    Finset.single_le_sum (f := fun i => Complex.normSq (hvec k i))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ α)
  intro h
  linarith

theorem ae_kbox_ne : ∀ᵐ k ∂(volume.restrict kbox), k ∈ kbox ∧ hsq k ≠ 0 := by
  have h0 : ∀ᵐ k : Dir → ℝ, k 0 ≠ 0 := Measure.ae_eval_ne (fun _ => volume) 0 0
  rw [ae_restrict_iff' Lib.Misc.measurableSet_kbox]
  filter_upwards [h0] with k hk hkb
  exact ⟨hkb, hsq_ne_zero_of (α := 0) (hkb.1 0) (hkb.2 0) hk⟩

theorem links_plane (x : Pt ℤ) :
    Plaq.links ((x, plane12) : Plaq ℤ) = ![(x, 0), (x + unit 0, 1), (x + unit 1, 0), (x, 1)] := by
  funext s
  fin_cases s <;> rfl

theorem integral_t (q : ℝ) (hq : 0 < q) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-t * q) = Real.exp (-q) / q := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 hq) 1
  simp_rw [show ∀ t : ℝ, -t * q = -q * t from fun t => by ring]
  rw [h]
  field_simp

theorem integrableOn_t (q : ℝ) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => Real.exp (-t * q)) (Ioi 1) := by
  simp_rw [show ∀ t : ℝ, -t * q = -q * t from fun t => by ring]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.2 hq) 1

theorem integrable_F (F : Dir → ℝ → ℂ) (hF : ∀ α, Integrable (F α)) :
    Integrable fun k : Dir → ℝ => ∏ α, F α (k α) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := F) hF

theorem hasDerivAt_F3 (c t : ℝ) (ht : 0 < t) (hc : c ≠ 0) :
    HasDerivAt (fun t => Real.exp (-(c / t)) * (1 + c / t) / c ^ 2)
      (Real.exp (-(c / t)) / t ^ 3) t := by
  have h1 : HasDerivAt (fun t => c / t) (-(c / t ^ 2)) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul c
    have e : (fun t : ℝ => c / t) = fun t => c * t⁻¹ := by funext t; rw [div_eq_mul_inv]
    rw [e]
    refine h.congr_deriv ?_
    field_simp
  have h2 := (h1.neg.exp.mul (h1.const_add 1)).div_const (c ^ 2)
  simp only [Pi.neg_apply] at h2
  refine h2.congr_deriv ?_
  field_simp
  ring

theorem integrableOn_exp_div_pow (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (fun t : ℝ => Real.exp (-(c / t)) / t ^ n) (Ioi 1) := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := -(n : ℝ))
    (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith) one_pos
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ?_ (continuousOn_pow n) fun t ht =>
      pow_ne_zero n (lt_trans one_pos ht).ne'
    exact Real.continuous_exp.comp_continuousOn (ContinuousOn.neg
      (continuousOn_const.div continuousOn_id fun t ht => (lt_trans one_pos ht).ne'))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg ht0.le, Real.rpow_natCast,
      div_eq_mul_inv]
    have : Real.exp (-(c / t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := div_pos hc ht0; linarith)
    calc Real.exp (-(c / t)) * (t ^ n)⁻¹ ≤ 1 * (t ^ n)⁻¹ := by gcongr
      _ = _ := one_mul _

theorem tendsto_cdiv (c : ℝ) : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

theorem integral_exp_div_cube (c : ℝ) (hc : 0 < c) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-(c / t)) / t ^ 3 = (1 - Real.exp (-c) * (1 + c)) / c ^ 2 := by
  have h0 := tendsto_cdiv c
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(c / t)) * (1 + c / t) / c ^ 2) atTop
      (𝓝 (Real.exp (-0) * (1 + 0) / c ^ 2)) :=
    (((Real.continuous_exp.tendsto _).comp h0.neg).mul (tendsto_const_nhds.add h0)).div_const _
  have hcont : ContinuousWithinAt (fun t : ℝ => Real.exp (-(c / t)) * (1 + c / t) / c ^ 2)
      (Ici 1) 1 := by
    have : ContinuousAt (fun t : ℝ => Real.exp (-(c / t)) * (1 + c / t) / c ^ 2) 1 := by
      fun_prop (disch := norm_num)
    exact this.continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t ht => hasDerivAt_F3 c t (lt_trans one_pos ht) hc.ne')
    (integrableOn_exp_div_pow c hc 3 (by norm_num)) hlim]
  simp only [neg_zero, Real.exp_zero, add_zero, mul_one, div_one]
  ring

theorem exp_bound (c : ℝ) (hc : 0 < c) : Real.exp (-c) * (1 + c) ≤ 2 / c := by
  rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos c) hc]
  have := Real.quadratic_le_exp_of_nonneg hc.le
  nlinarith

end YMFlow.Lib.Gaussian
