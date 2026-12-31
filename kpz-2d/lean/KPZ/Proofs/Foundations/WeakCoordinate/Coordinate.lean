module

public import KPZ.Statements.Foundations.WeakCoordinate
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.DiskProblem
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The inverse weak coordinate in Section 6.2 and its fixed-cutoff limit. -/

open Filter Set
open scoped Topology

namespace KPZ.Foundations

private theorem cutoff_slope {f : ℝ → ℝ} {r C : ℝ} (hr : 0 < r) (hz : f 0 = 0)
    (hb : ∀ v ∈ Icc 0 r, v ≤ f v ∧ f v ≤ v + C * v ^ 2) :
    Tendsto (slope f 0) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun v : ℝ => 1 + C * v) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun v : ℝ => 1 + C * v) := by fun_prop
    have ht := hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    change Tendsto _ _ (𝓝 (1 + C * 0)) at ht
    simpa only [mul_zero, add_zero] using ht
  apply tendsto_const_nhds.squeeze' ht
  · filter_upwards [Ioc_mem_nhdsGT hr] with v hv
    rw [slope_def_field, sub_zero, hz, sub_zero, le_div_iff₀ hv.1, one_mul]
    exact (hb v ⟨hv.1.le, hv.2⟩).1
  · filter_upwards [Ioc_mem_nhdsGT hr] with v hv
    rw [slope_def_field, sub_zero, hz, sub_zero, div_le_iff₀ hv.1]
    convert (hb v ⟨hv.1.le, hv.2⟩).2 using 1
    ring

private theorem log_cutoff_nonneg {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    0 ≤ Real.log (1 / d) / (2 * Real.pi) :=
  div_nonneg (Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hd₁))) (by positivity)

public theorem weakCouplingCoordinate : WeakCouplingCoordinate.Stmt := by
  intro η
  obtain ⟨v₁, C, hv₁, hC, hana, hz, _, hbounds, hdisk⟩ := diskProblem η
  let f := cutoffCoupling η
  change f 0 = 0 at hz
  have hf : AnalyticAt ℝ f 0 := hana 0 ⟨le_rfl, hv₁.le⟩
  have hdf : deriv f 0 = 1 := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
      hf.differentiableAt.hasDerivAt.hasDerivWithinAt
    exact tendsto_nhds_unique hs (cutoff_slope hv₁ hz hbounds)
  have hn : deriv f 0 ≠ 0 := by rw [hdf]; exact one_ne_zero
  let g := hf.hasStrictDerivAt.localInverse f (deriv f 0) 0 hn
  have hl : ∀ᶠ v in 𝓝 0, g (f v) = v := hf.hasStrictDerivAt.eventually_left_inverse hn
  have hg0 : g 0 = 0 := by simpa only [hz] using hl.self_of_nhds
  have hr : ∀ᶠ a in 𝓝 0, f (g a) = a := by
    simpa only [hz] using hf.hasStrictDerivAt.eventually_right_inverse hn
  have hg : AnalyticAt ℝ g 0 := by simpa only [hz] using hf.analyticAt_localInverse hn
  have hdg : HasDerivAt g 1 0 := by
    simpa only [hz, hdf, inv_one] using (hf.hasStrictDerivAt.to_localInverse hn).hasDerivAt
  have hgp : ∀ᶠ a in 𝓝[>] 0, 0 < g a := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
      hdg.hasDerivWithinAt
    filter_upwards [hs.eventually (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with a ha ha₀
    rw [slope_def_field, sub_zero, hg0, sub_zero] at ha
    exact (div_pos_iff_of_pos_right ha₀).1 ha
  have hsmall : ∀ᶠ a in 𝓝[>] 0, f (g a) = a ∧ 0 < g a ∧ g a ≤ v₁ := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds, hgp,
      (hg.continuousAt.eventually (Iio_mem_nhds (show g 0 < v₁ by rwa [hg0]))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with a ha hp hl'
    exact ⟨ha, hp, (show g a < v₁ from hl').le⟩
  obtain ⟨r, hr₀, hrange⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  change 0 < r at hr₀
  obtain ⟨s, hs₀, hsource⟩ := Metric.eventually_nhds_iff_ball.mp hl
  let u₀ := min 1 (min v₁ (min (r / 2) (s / 2)))
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  have hu₁ : u₀ ≤ 1 := min_le_left _ _
  have huv : u₀ ≤ v₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hur : u₀ < r := by
    have : u₀ ≤ r / 2 := min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_left _ _)
    linarith
  have hus : u₀ < s := by
    have : u₀ ≤ s / 2 := min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_right _ _)
    linarith
  have hid {d v : ℝ} (hv : 0 < v) (hv' : v ≤ v₁) (hd : 0 < d) (hd' : d ≤ 1)
      (hp : Real.log (1 / d) / (2 * Real.pi) < 1 / f v) :
      1 / referenceCoupling η d v = 1 / f v - Real.log (1 / d) / (2 * Real.pi) := by
    simpa only [div_eq_mul_inv, mul_comm (2 * Real.pi)⁻¹] using
      (hdisk v hv hv' d hd hd' (by simpa only [div_eq_mul_inv, mul_comm (2 * Real.pi)⁻¹] using hp)).1
  refine ⟨u₀, hu₀, hu₁, g, hg, hg0, ?_, ?_, ?_⟩
  · intro d hd u hu
    let L := Real.log (1 / d) / (2 * Real.pi)
    have hL : 0 ≤ L := log_cutoff_nonneg hd.1 hd.2
    have hden : 1 ≤ 1 + u * L := by linarith [mul_nonneg hu.1.le hL]
    let a := u / (1 + u * L)
    have ha : 0 < a := div_pos hu.1 (zero_lt_one.trans_le hden)
    have hau : a ≤ u := div_le_self hu.1.le hden
    obtain ⟨hfga, hga, hga'⟩ := hrange (show a ∈ Ioo 0 r from
      ⟨ha, hau.trans_lt (hu.2.trans_lt hur)⟩)
    have heq : 1 / a - L = 1 / u := by
      dsimp [a]
      rw [one_div_div]
      field_simp [hu.1.ne']
      ring
    have hp : L < 1 / f (g a) := by
      rw [hfga]
      linarith only [heq, one_div_pos.mpr hu.1]
    have hval : referenceCoupling η d (g a) = u := by
      apply inv_injective
      rw [← one_div, ← one_div, hid hga hga' hd.1 hd.2 hp, hfga]
      exact heq
    change WeakCoupling η u₀ d (g a) ∧ _
    refine ⟨⟨hd.1, hd.2, hga, ?_, ?_, ?_⟩, hval⟩
    · change _ < 1 / f (g a)
      rwa [show (2 * Real.pi)⁻¹ * Real.log (1 / d) = L by dsimp [L]; ring]
    · rw [hval]; exact hu.1
    · rw [hval]; exact hu.2
  · intro d v hw u
    let L := Real.log (1 / d) / (2 * Real.pi)
    have hL : 0 ≤ L := log_cutoff_nonneg hw.d_pos hw.d_le_one
    have hv := Kernel.strength_le hw
    have hv₀ := hv.trans hw.coupling_le
    have hfv := hbounds v ⟨hw.v_pos.le, hv₀.trans huv⟩
    have hfp := hw.v_pos.trans_le hfv.1
    have hp : L < 1 / f v := by
      simpa only [L, div_eq_mul_inv, mul_comm (2 * Real.pi)⁻¹] using hw.below_pole
    have he := hid hw.v_pos (hv₀.trans huv) hw.d_pos hw.d_le_one hp
    change 1 / u = 1 / f v - L at he
    have hden : 0 < 1 + u * L := by linarith [mul_nonneg hw.coupling_pos.le hL]
    have he' : f v = u / (1 + u * L) := by
      apply inv_injective
      rw [inv_div, ← one_div]
      have he'' : 1 / f v = 1 / u + L := by linarith only [he]
      rw [he'']
      have hun : u ≠ 0 := hw.coupling_pos.ne'
      field_simp [hun]
    have hvball : v ∈ Metric.ball (0 : ℝ) s := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw.v_pos] using hv₀.trans_lt hus
    have hlog := hp.trans_le (one_div_le_one_div_of_le hw.v_pos hfv.1)
    rw [← he']
    exact ⟨(hsource v hvball).symm, hv, ⟨hw.d_pos, hw.v_pos, hv₀.trans hu₁,
      by rw [show (2 * Real.pi)⁻¹ * Real.log (1 / d) = L by dsimp [L]; ring]; linarith⟩, hlog⟩
  · intro d hd
    let L := Real.log (1 / d) / (2 * Real.pi)
    have hL : 0 ≤ L := log_cutoff_nonneg hd.1 hd.2
    let δ := min v₁ (min (u₀ / 4) (min (1 / (1 + C)) (1 / (4 * (1 + L)))))
    refine ⟨δ, 1 + 2 * C + 4 * L, by dsimp [δ]; positivity, by positivity, ?_⟩
    intro v hv
    have hvp : 0 < v := hv.1
    have hv₁' : v ≤ v₁ := hv.2.trans (min_le_left _ _)
    have hvu : v ≤ u₀ / 4 := hv.2.trans (min_le_right _ _ |>.trans (min_le_left _ _))
    have hvC : v ≤ 1 / (1 + C) :=
      hv.2.trans (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_left _ _))
    have hvL : v ≤ 1 / (4 * (1 + L)) :=
      hv.2.trans (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_right _ _))
    have hb := hbounds v ⟨hv.1.le, hv₁'⟩
    have hfpos := hv.1.trans_le hb.1
    have hCv := (le_div_iff₀ (by positivity : 0 < 1 + C)).1 hvC
    have hLv := (le_div_iff₀ (by positivity : 0 < 4 * (1 + L))).1 hvL
    have hf₂ : f v ≤ 2 * v := by
      have h := mul_le_mul_of_nonneg_right (show C * v ≤ 1 by linarith only [hCv, hvp]) hv.1.le
      nlinarith only [hb.2, h]
    have hLf : L * f v ≤ 1 / 2 := by
      linarith only [mul_le_mul_of_nonneg_left hf₂ hL, hLv, hv.1]
    have hden : 0 < 1 - L * f v := by linarith only [hLf]
    have hp : L < 1 / f v := (lt_div_iff₀ hfpos).2 (by linarith only [hLf])
    have he := hid hv.1 hv₁' hd.1 hd.2 hp
    change 1 / referenceCoupling η d v = 1 / f v - L at he
    have hval : referenceCoupling η d v = f v / (1 - L * f v) := by
      apply inv_injective
      rw [inv_div, ← one_div, he]
      have hfn : f v ≠ 0 := hfpos.ne'
      field_simp [hfn]
    have hu : 0 < referenceCoupling η d v := hval ▸ div_pos hfpos hden
    have hu₂ : referenceCoupling η d v ≤ 4 * v := by
      rw [hval, div_le_iff₀ hden]
      nlinarith only [mul_le_mul_of_nonneg_left hLf hv.1.le, hf₂]
    have hw : WeakCoupling η u₀ d v := ⟨hd.1, hd.2, hv.1,
      by simpa only [L, div_eq_mul_inv, mul_comm (2 * Real.pi)⁻¹] using hp, hu,
      hu₂.trans (by linarith only [hvu])⟩
    refine ⟨hw, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hv.1).2 (by simpa using Kernel.strength_le hw))),
      hval, div_div, sub_le_iff_le_add, div_le_iff₀ (mul_pos hden hv.1)]
    have hden₂ : 1 / 2 ≤ 1 - L * f v := by linarith only [hLf]
    have hnum : f v - (1 - L * f v) * v ≤ (C + 2 * L) * v ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf₂ hL) hv.1.le
      nlinarith only [hb.2, h]
    have hprod := mul_le_mul_of_nonneg_right hden₂
      (show 0 ≤ (1 + 2 * C + 4 * L) * v * v by positivity)
    nlinarith only [hnum, hprod, sq_nonneg v]

end KPZ.Foundations
