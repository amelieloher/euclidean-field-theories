module

public import KPZ.Proofs.Sec11.Kernels.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The growth balances in the two orders of the old and new duration. -/

open Filter
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ} (S : KernelScale Cw)

private theorem compare_size (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {r t : ℝ} (hr : 2 ≤ r) (hrt : r ≤ t) :
    G⁻¹ * (t / r) ^ δ ≤ S.size η t / S.size η r ∧
      S.size η t / S.size η r ≤ G * (t / r) ^ cStar :=
  hg.2.2.2.2 S.Ωp S.Pp S.ξp S.whiteP S.d S.v S.window r t hr hrt

public theorem size_lower (hg : HasUniformGrowthBounds η Cw δ cStar G)
    (hT : 2 ≤ S.T) : G⁻¹ * (S.T / 2) ^ δ ≤ S.size η S.T := by
  refine (compare_size S hg (le_refl 2) hT).1.trans ?_
  exact div_le_self (size_pos S η _).le (size_ge_one S η _)

private theorem ratios (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {τ : ℝ} (hτ : 0 < τ) (hT : 2 ≤ S.T) (hU : 2 ≤ S.T * τ) :
    (S.size η (S.T * τ) / S.size η S.T ≤
      G * (if τ ≤ 1 then τ ^ δ else τ ^ cStar)) ∧
    (S.size η S.T / S.size η (S.T * τ) ≤
      G * (if τ ≤ 1 then τ ^ (-cStar) else 1)) := by
  have ht : 0 < S.T := by linarith
  have hG : 0 < G := zero_lt_one.trans_le hg.2.2.2.1
  have hdiv : S.T * τ / S.T = τ := by field_simp
  have hinv : S.T / (S.T * τ) = τ⁻¹ := by field_simp
  have hA := size_pos S η S.T
  have hB := size_pos S η (S.T * τ)
  by_cases h : τ ≤ 1
  · have hb := compare_size S hg hU (mul_le_of_le_one_right ht.le h)
    rw [hinv, ite_eq_left h, ite_eq_left h] at *
    refine ⟨?_, hb.2.trans_eq (by rw [Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]),⟩
    rw [Real.inv_rpow hτ.le] at hb
    have hh := (le_div_iff₀ hB).1 hb.1
    have hp : 0 < τ ^ δ := Real.rpow_pos_of_pos hτ _
    apply (div_le_iff₀ hA).2
    have he : G⁻¹ * (τ ^ δ)⁻¹ = (G * τ ^ δ)⁻¹ := by rw [mul_inv]
    rw [he, ← div_eq_inv_mul, div_le_iff₀ (mul_pos hG hp)] at hh
    simpa only [mul_comm] using hh
  · have h' : 1 ≤ τ := le_of_lt (lt_of_not_ge h)
    have hb := compare_size S hg hT (le_mul_of_one_le_right ht.le h')
    rw [hdiv] at hb
    refine ⟨by simpa only [ite_eq_right h] using hb.2, ?_⟩
    rw [ite_eq_right h, mul_one]
    have hh : G⁻¹ ≤ S.size η (S.T * τ) / S.size η S.T :=
      (le_mul_of_one_le_right (inv_nonneg.2 hG.le)
        (Real.one_le_rpow h' hg.1.le)).trans hb.1
    have hh' := (le_div_iff₀ hA).1 hh
    rw [← div_eq_inv_mul, div_le_iff₀ hG] at hh'
    exact (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hh')

private theorem exponent_balance (hg : HasUniformGrowthBounds η Cw δ cStar G) :
    -(1 + cStar) * (δ / (2 + 2 * cStar)) = -(δ / 2) := by
  have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
  field_simp

/-- The factor on the box norm coming from the two changes of units. -/
public theorem weight_scale_bound (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {ε τ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ : 0 < τ) (hτε : τ ≤ 1 / ε)
    (hT : 2 ≤ S.T) (hU : 2 ≤ S.T * τ) :
    let α := δ / (2 + 2 * cStar)
    let r := growthRadius η S.d S.v S.Pp S.ξp (S.T * τ)
    (max 1 (S.radius η / r)) ^ α * (S.size η (S.T * τ) / S.size η S.T) ≤
      G ^ (α / 2) * G / ε * τ ^ (3 * δ / 4) := by
  dsimp only
  set α := δ / (2 + 2 * cStar)
  let r := growthRadius η S.d S.v S.Pp S.ξp (S.T * τ)
  let A := S.size η S.T
  let B := S.size η (S.T * τ)
  have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
  have hα : 0 < α := div_pos hg.1 (by positivity)
  have hG := hg.2.2.2.1
  have ht : 0 < S.T := by linarith
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (mul_pos ht hτ) (size_pos S η _))
  have hsquare : (S.radius η / r) ^ 2 = (A / B) / τ := by
    rw [div_pow, radius_sq S η ht.le, show r ^ 2 = (S.T * τ) * B from
      Real.sq_sqrt (mul_nonneg (mul_nonneg ht.le hτ.le) (size_pos S η _).le)]
    field_simp [(size_pos S η (S.T * τ)).ne', ht.ne', hτ.ne']
    rfl
  have hR : 0 ≤ S.radius η / r := (div_pos (radius_pos S η ht) hr).le
  have hpow (z : ℝ) (hz : 1 ≤ z) (hh : (A / B) / τ ≤ z) :
      max 1 (S.radius η / r) ^ α ≤ z ^ (α / 2) := by
    have hn : 0 ≤ z := zero_le_one.trans hz
    have hb : S.radius η / r ≤ Real.sqrt z := by
      exact (Real.le_sqrt hR hn).2 (hsquare.trans_le hh)
    have hb1 : 1 ≤ Real.sqrt z := by simpa using Real.sqrt_le_sqrt hz
    calc
      max 1 (S.radius η / r) ^ α ≤ (Real.sqrt z) ^ α :=
        Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le hb1 hb) hα.le
      _ = z ^ (α / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]; ring_nf
  obtain ⟨hBA, hAB⟩ := ratios S hg hτ hT hU
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hεinv : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
  by_cases h : τ ≤ 1
  · rw [ite_eq_left h] at hBA hAB
    have he : τ ^ (-cStar) / τ = τ ^ (-(1 + cStar)) := by
      calc
        τ ^ (-cStar) / τ = τ ^ (-cStar) / τ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hτ]; congr 1; ring
    have hz : 1 ≤ G * τ ^ (-(1 + cStar)) :=
      one_le_mul_of_one_le_of_one_le hG
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ h (by linarith))
    have hb := hpow _ hz (by
      calc
        A / B / τ ≤ G * τ ^ (-cStar) / τ := div_le_div_of_nonneg_right hAB hτ.le
        _ = _ := by rw [mul_div_assoc, he])
    rw [Real.mul_rpow hG0 (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul hτ.le] at hb
    have he' : -(1 + cStar) * (α / 2) = -(δ / 4) := by
      have := exponent_balance hg
      dsimp [α]
      linarith
    rw [he'] at hb
    calc
      _ ≤ (G ^ (α / 2) * τ ^ (-(δ / 4))) * (G * τ ^ δ) :=
        mul_le_mul hb hBA (div_pos (size_pos S η _) (size_pos S η _)).le (by positivity)
      _ = (G ^ (α / 2) * G) * τ ^ (3 * δ / 4) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hτ]
        congr 2
        ring
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by rwa [← one_div])
  · rw [ite_eq_right h, mul_one] at hAB
    rw [ite_eq_right h] at hBA
    have hτ1 : 1 ≤ τ := le_of_lt (lt_of_not_ge h)
    have hb := hpow G hG ((div_le_self (div_pos (size_pos S η _) (size_pos S η _)).le
      hτ1).trans hAB)
    have he : τ ^ cStar ≤ (1 / ε) * τ ^ (3 * δ / 4) := by
      calc
        τ ^ cStar ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith [hg.2.2.1])
        _ ≤ (1 / ε) * τ ^ (3 * δ / 4) := by
          rw [Real.rpow_one]
          exact hτε.trans (le_mul_of_one_le_right (by positivity)
            (Real.one_le_rpow hτ1 (by linarith [hg.1])))
    calc
      _ ≤ G ^ (α / 2) * (G * τ ^ cStar) :=
        mul_le_mul hb hBA (div_pos (size_pos S η _) (size_pos S η _)).le (by positivity)
      _ ≤ G ^ (α / 2) * (G * ((1 / ε) * τ ^ (3 * δ / 4))) := by gcongr
      _ = _ := by ring

/-- For each fixed rescaling of time, the box theorem's side condition holds eventually. -/
public theorem eventually_rescaled_side (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) {τ K : ℝ}
    (hτ : 0 < τ) (hK : 0 ≤ K) :
    ∀ᶠ n in atTop, K * growthRadius η (S n).d (S n).v (S n).Pp (S n).ξp
        ((S n).T * τ) ≤ (S n).side.toReal := by
  let L := Real.sqrt (τ * (G * (if τ ≤ 1 then τ ^ δ else τ ^ cStar)))
  filter_upwards [hS.1.eventually_ge_atTop 2, (hS.1.atTop_mul_const hτ).eventually_ge_atTop 2,
    hS.2.eventually_ge_atTop (K * L)] with n hT hU hL
  let W := S n
  have ht : 0 < W.T := by linarith [show 2 ≤ W.T from hT]
  have hr := radius_pos W η ht
  have hA := size_pos W η W.T
  have h := (ratios W hg hτ hT hU).1
  have hb : growthRadius η W.d W.v W.Pp W.ξp (W.T * τ) ≤ L * W.radius η := by
    apply (Real.sqrt_le_iff).2
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hr.le, ?_⟩
    rw [mul_pow, radius_sq W η ht.le]
    have hG := zero_le_one.trans hg.2.2.2.1
    have hcoef : 0 ≤ G * (if τ ≤ 1 then τ ^ δ else τ ^ cStar) := by
      split <;> positivity
    rw [show L ^ 2 = τ * (G * (if τ ≤ 1 then τ ^ δ else τ ^ cStar)) from
      Real.sq_sqrt (mul_nonneg hτ.le hcoef)]
    have hb := mul_le_mul_of_nonneg_left ((div_le_iff₀ hA).1 h) (mul_nonneg ht.le hτ.le)
    exact hb.trans_eq (by ring)
  calc
    _ ≤ K * (L * W.radius η) := mul_le_mul_of_nonneg_left hb hK
    _ = (K * L) * W.radius η := by ring
    _ ≤ _ := (le_div_iff₀ hr).1 hL

end KPZ.KernelEstimates
