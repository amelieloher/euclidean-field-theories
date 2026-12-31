module

public import SigmaModel.Proofs.Stiff.Interpolation.Site
public import SigmaModel.Proofs.Stiff.Interpolation.Profiles
public import SigmaModel.Proofs.Stiff.WallLimit.Profiles

/-!
# ConditionalInverse: the flat part of the two site profiles
P2:L2476–2489 and P2:L2540, P2:L2559–2562.
-/

public section

namespace SigmaModel.ConditionalInverse

open Filter Compact Stiff
open scoped Topology RealInnerProductSpace

noncomputable section

/-- On the small branch the extended half chord is bounded by the squared coordinate change. -/
theorem radialChord_upper {d : ℕ} {χ : PassProfile (1/4) (1/2)}
    {z v : Amb d} (hz : ‖z‖ < 1/4) (hv : ‖v‖ ≤ 1/4) :
    radialChord χ z v ≤ ‖z-v‖^2 := by
  let a := Real.sqrt (1-‖v‖^2)
  let b := Real.sqrt (1-‖z‖^2)
  have haz : 0 ≤ a := Real.sqrt_nonneg _
  have hbz : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = 1-‖v‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg v])
  have hb2 : b^2 = 1-‖z‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have ha : 1/2 ≤ a := by nlinarith [norm_nonneg v, sq_nonneg (a-1/2)]
  have hb : 1/2 ≤ b := by nlinarith [norm_nonneg z, sq_nonneg (b-1/2)]
  have hd : |a-b| ≤ ‖z-v‖ := by
    have hfirst : |a-b| * (a+b) = |‖z‖ - ‖v‖| * (‖z‖ + ‖v‖) := by
      rw [← abs_of_nonneg (add_nonneg haz hbz), ← abs_mul,
        ← abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg v)), ← abs_mul]
      congr 1
      nlinarith
    calc
      _ ≤ |a-b| * (a+b) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = _ := hfirst
      _ ≤ ‖z-v‖ * 1 := mul_le_mul (abs_norm_sub_norm_le z v) (by linarith)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := mul_one _
  have hg : radialG χ ‖z‖ = 1-b := by
    rw [ConditionalInterpolation.radialG_eq_profile (norm_nonneg z)]
    exact (ConditionalInterpolation.radial_local_of_lt (χ := χ) hz).eq_of_nhds
  have he : radialChord χ z v = ((a-b)^2 + ‖z-v‖^2)/2 := by
    rw [radialChord, hg, norm_sub_sq_real]
    change 1-a+a*(1-b)-⟪v,z⟫ = _
    rw [real_inner_comm v z]
    nlinarith
  rw [he]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq
  linarith

open Set MeasureTheory intervalIntegral in
private theorem integral_zero_below {f : ℝ → ℝ} {c s : ℝ} (hc : 0 < c) (hs : s < c)
    (h : ∀ t < c, f t = 0) : ∫ t in (0 : ℝ)..s, f t = 0 := by
  refine (integral_congr (g := fun _ => 0) ?_).trans (by simp)
  intro t ht
  have hmax : max 0 s < c := max_lt hc hs
  exact h t (ht.2.trans_lt hmax)

open ConditionalWallLimit in
open Set MeasureTheory intervalIntegral in
/-- Both extended site terms are zero below their flat thresholds. -/
theorem site_profiles_zero {D : Tests} (ht : D.Valid)
    (pen : PassProfile (2*D.σ^2) (4*D.σ^2)) (wall : PassProfile 1 2) (m : ℕ)
    {s : ℝ} (hs : s < min (D.kpen*D.δ) (D.σ^2/2)) :
    penExtension D pen s = 0 ∧ wallApprox D wall m s = 0 := by
  have hwall := wallFacts ht
  obtain ⟨_, hk, _, _, _, _, _, _, _, _, hσ, _, _, hδ, _⟩ := ht
  have ht₀ : 0 < D.kpen*D.δ := mul_pos hk hδ
  have hσ₀ : 0 < D.σ^2/2 := by positivity
  obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp hs
  constructor
  · unfold penExtension
    apply integral_zero_below ht₀ hs₁
    intro r hr
    let f := fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))
    have hzero : ∀ t < D.kpen*D.δ, f t = 0 := by
      intro t ht
      unfold f Tests.B penalty
      rw [integral_zero_below ht₀]
      · ring
      · by_cases h : 0 ≤ 2*t
        · rw [Real.sq_sqrt h]
          linarith
        · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
          norm_num
          exact ht₀
      · intro w hw
        rw [CompactProfiles.growth_one D.penProfile ((div_le_one ht₀).mpr hw.le), sub_self]
    have hf : f =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hr] with t ht
      exact hzero t ht
    have hdd : deriv (deriv f) r = 0 := by
      rw [(hf.deriv).deriv_eq]
      simp
    change (s-r) * pen.f r * deriv (deriv f) r = 0
    rw [hdd, mul_zero]
  · rw [wallApprox_eq]
    unfold prim
    apply integral_zero_below hσ₀ hs₂
    intro r hr
    rw [wallWeight_zero_of_small hwall wall m hr, mul_zero]

/-- The flat region contains a ball around the regular minimizer, uniformly in the wall index. -/
theorem radialChord_inside_flat {D : Tests} (ht : D.Valid) {d : ℕ}
    (χ : PassProfile (1/4) (1/2)) {z zstar v : Amb d}
    (hσ : D.σ ≤ 1/100) (hδ : Real.sqrt (D.kpen*D.δ) ≤ D.σ/8)
    (hzstar : ‖zstar‖ ≤ 1/64)
    (hcentre : ‖zstar-v‖ ≤ Real.sqrt (D.kpen*D.δ)/8)
    (hz : ‖z-zstar‖ ≤ Real.sqrt (D.kpen*D.δ)/8) :
    radialChord χ z v < min (D.kpen*D.δ) (D.σ^2/2) := by
  obtain ⟨_, hk, _, _, _, _, _, _, _, _, hσ₀, _, _, hδ₀, _⟩ := ht
  let t := Real.sqrt (D.kpen*D.δ)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos hk hδ₀)
  have ht2 : t^2 = D.kpen*D.δ := Real.sq_sqrt (mul_nonneg hk.le hδ₀.le)
  have htz : t ≤ D.σ/8 := hδ
  have hnormz : ‖z‖ < 1/4 := by
    have hn := norm_add_le (z-zstar) zstar
    rw [sub_add_cancel] at hn
    linarith
  have hnormv : ‖v‖ ≤ 1/4 := by
    have hn := norm_add_le (v-zstar) zstar
    rw [sub_add_cancel, norm_sub_rev v zstar] at hn
    linarith
  have hdist : ‖z-v‖ ≤ t/4 := by
    have h := norm_sub_le_norm_sub_add_norm_sub z zstar v
    linarith
  have hdist2 : ‖z-v‖^2 ≤ (t/4)^2 := pow_le_pow_left₀ (norm_nonneg _) hdist _
  have hσt : (t/4)^2 ≤ (D.σ/32)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (radialChord_upper hnormz hnormv).trans_lt (lt_min ?_ ?_)
  · nlinarith [sq_pos_of_pos ht]
  · nlinarith [sq_pos_of_pos hσ₀]

end

end SigmaModel.ConditionalInverse
