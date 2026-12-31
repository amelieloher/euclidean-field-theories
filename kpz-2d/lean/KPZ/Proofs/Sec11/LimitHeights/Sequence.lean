module

public import KPZ.Proofs.Sec11.LimitHeights.Moduli
public import KPZ.Proofs.Sec11.LimitHeights.Rescale
import KPZ.Proofs.Sec11.Kernels.Moments
import KPZ.Proofs.Sec11.Kernels.ModulusMoment

/-! Eventual stationary moment bounds, including the moving times of the
one-unit lag in Step 1 of the proof of Theorem 11.1. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw δ cStar G : ℝ}

/-- The moment estimates on a jointly scaled sequence, including moving spatial observation times. -/
theorem sequence_bounds (hstat : StationaryHeightBounds.Stmt)
    (hw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ → StationaryScale η Cw),
      IsJointScaling η (fun n => (S n).toKernelScale) →
      (∀ a : ℕ → ℝ, ∀ᶠ n in atTop,
        MemLp (spatialWeight (S n) (a n) 0 1) (ENNReal.ofReal p) (S n).P ∧
        eLpNorm (spatialWeight (S n) (a n) 0 1) (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal C) ∧
      (∀ᶠ n in atTop, ∀ (s t : ℝ) (x : Plane), s < t → t ≤ s + 1 →
        let X := fun ω => (S n).heightSlice t ω x - (S n).heightSlice s ω x
        MemLp X (ENNReal.ofReal p) (S n).P ∧ eLpNorm X (ENNReal.ofReal p) (S n).P ≤
          ENNReal.ofReal (C * ((t - s) + 2 / (S n).T) ^ δ)) ∧
      (∀ (M τ : ℝ) (a : ℕ → ℝ), 1 ≤ M → 0 < τ → τ ≤ 1 → ∀ᶠ n in atTop,
        MemLp (spaceOsc (S n) M (a n) τ) (ENNReal.ofReal p) (S n).P ∧
          eLpNorm (spaceOsc (S n) M (a n) τ) (ENNReal.ofReal p) (S n).P ≤
            ENNReal.ofReal (C * M * τ ^ (δ / 2))) ∧
      (∀ (M τ : ℝ) (a b : ℕ → ℝ), 1 ≤ M → 0 < τ → τ ≤ 1 →
        (∀ᶠ n in atTop, a n < b n ∧ b n - a n ≤ τ) → ∀ᶠ n in atTop,
        MemLp (timeOsc (S n) M (a n) (b n)) (ENNReal.ofReal p) (S n).P ∧
          eLpNorm (timeOsc (S n) M (a n) (b n)) (ENNReal.ofReal p) (S n).P ≤
            ENNReal.ofReal (C * M * τ ^ (δ / 2))) := by
  let q := max p (4 / δ)
  have hpq : p ≤ q := le_max_left _ _
  have hq : 4 / δ ≤ q := le_max_right _ _
  have hq₁ := hp.trans hpq
  have hδ₁ : δ ≤ 1 := by linarith only [hg.2.1, hg.2.2.1]
  obtain ⟨Kp, Cp, _, hCp, hpB⟩ := uniform_local_bounds hstat hw hg hp
  obtain ⟨Kq, Cq, _, hCq, hqB⟩ := uniform_local_bounds hstat hw hg hq₁
  let C := Cp + 40 * Cq
  have hC : 0 < C := by dsimp [C]; positivity
  have hpC : Cp ≤ C := le_add_of_nonneg_right (by positivity)
  have hqC : 20 * Cq ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, fun S hS => ?_⟩
  have hbp : ∀ᶠ n in atTop, 2 ≤ (S n).T ∧ Kp ≤ (S n).side.toReal / (S n).radius η :=
    (hS.1.eventually_ge_atTop 2).and (hS.2.eventually_ge_atTop Kp)
  have hbq : ∀ᶠ n in atTop, 2 ≤ (S n).T ∧ Kq ≤ (S n).side.toReal / (S n).radius η :=
    (hS.1.eventually_ge_atTop 2).and (hS.2.eventually_ge_atTop Kq)
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · filter_upwards [hbp] with n hn
    obtain ⟨hm, he⟩ := (hpB (S n) hn.1 hn.2).1 (a n)
    exact ⟨hm, he.trans (ENNReal.ofReal_le_ofReal hpC)⟩
  · filter_upwards [hbp] with n hn s t x hst hts
    have hh := (hpB (S n) hn.1 hn.2).2.1 s t x hst hts
    exact ⟨hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpC
      (Real.rpow_nonneg (by positivity [sub_pos.mpr hst, show 0 < (S n).T by linarith [hn.1]]) _)))⟩
  · intro M τ a hM hτ hτ₁
    filter_upwards [hbq, (hS.1.const_mul_atTop hτ).eventually_ge_atTop 2] with n hn hT
    have hh := spaceOsc_bound (S n) hM hτ hτ₁ hg.1 hδ₁ hpq hq hCq.le
      (fun z => (hqB (S n) hn.1 hn.2).2.2 (a n) τ z hτ hτ₁ hT)
    exact ⟨hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqC (zero_le_one.trans hM))
        (Real.rpow_nonneg hτ.le _)))⟩
  · intro M τ a b hM hτ hτ₁ hgap
    filter_upwards [hbq, (hS.1.const_mul_atTop hτ).eventually_ge_atTop 2, hgap] with n hn hT hab
    let B := S n
    have hT₀ : 0 < B.T := by linarith [hn.1]
    have hlocal (v : ℝ) (z : Plane) := (hqB B hn.1 hn.2).2.2 v τ z hτ hτ₁ hT
    have hab₁ : b n ≤ a n + 1 := by linarith [hab.2]
    have he : 2 / B.T ≤ τ := (div_le_iff₀ hT₀).2 hT
    have hinc (z : Plane) :
        let X := fun ω => B.heightSlice (b n) ω z - B.heightSlice (a n) ω z
        MemLp X (ENNReal.ofReal q) B.P ∧ eLpNorm X (ENNReal.ofReal q) B.P ≤
          ENNReal.ofReal (2 * Cq * τ ^ δ) := by
      have hh := (hqB B hn.1 hn.2).2.1 (a n) (b n) z hab.1 hab₁
      refine ⟨hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      calc
        _ ≤ Cq * (2 * τ) ^ δ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity [sub_pos.mpr hab.1]) (by linarith [hab.2]) hg.1.le) hCq.le
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hτ.le]
          have htwo : (2 : ℝ) ^ δ ≤ 2 := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hδ₁
          nlinarith only [mul_le_mul_of_nonneg_right htwo
            (mul_nonneg hCq.le (Real.rpow_nonneg hτ.le δ))]
    have hh := timeOsc_bound B hM hτ hτ₁ hg.1 hδ₁ hpq hq hCq.le (by positivity)
      (fun v _ z => hlocal v z) hinc
    have hc : 10 * (Cq + 2 * Cq + Cq) ≤ C := by dsimp [C]; linarith
    exact ⟨hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hM))
        (Real.rpow_nonneg hτ.le _)))⟩

theorem small_power {q c d m : ℝ} (hq : 0 < q) (hd : 0 < d) (hm : 0 < m) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ m ∧ c * τ ^ q ≤ d := by
  have hh : Tendsto (fun r : ℝ => c * r ^ q) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
    have h' : Tendsto (fun r : ℝ => c * r ^ q) (𝓝 0) (𝓝 (c * 0 ^ q)) :=
      tendsto_const_nhds.mul h
    rw [Real.zero_rpow hq.ne', mul_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < m :=
    (eventually_lt_nhds hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr', hr''⟩ := (hpos.and (hsmall.and (hh.eventually_lt_const hd))).exists
  exact ⟨r, hr, hr'.le, hr''.le⟩

theorem lag_tendsto (hstat : StationaryHeightBounds.Stmt)
    (hw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    {M s e : ℝ} (hM : 1 ≤ M) (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω | ENNReal.ofReal e < timeOsc (S n) M (lag (S n) s) s ω})
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := sequence_bounds hstat hw hg (p := 1) le_rfl
  have htime := (hb S hS).2.2.2
  rw [tendsto_order]
  refine ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, fun a ha => ?_⟩
  obtain ⟨k, hk, hka⟩ : ∃ k : ℝ, 0 < k ∧ ENNReal.ofReal k < a := by
    by_cases h : a = ⊤
    · exact ⟨1, one_pos, h ▸ ENNReal.ofReal_lt_top⟩
    · have hp : 0 < a.toReal := ENNReal.toReal_pos ha.ne' h
      exact ⟨a.toReal / 2, half_pos hp, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (half_lt_self hp) |>.trans_le (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨τ, hτ, hτ₁, hτc⟩ := small_power (q := δ / 2) (c := C * M) (d := k * e)
    (by positivity [hg.1]) (mul_pos hk he) one_pos
  have hlag : ∀ᶠ n in atTop, lag (S n) s < s ∧ s - lag (S n) s ≤ τ := by
    filter_upwards [hS.1.eventually_ge_atTop 1,
      KernelEstimates.eventually_inv_small hS hτ] with n hn hi
    have h : 0 < (S n).T⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hn)
    dsimp [lag]
    constructor <;> linarith
  filter_upwards [htime M τ (fun n => lag (S n) s) (fun _ => s) hM hτ hτ₁ hlag]
    with n hn
  refine lt_of_le_of_lt (KernelEstimates.tail_one (timeOsc_measurable (S n) M _ s) he
    (by simpa only [ENNReal.ofReal_one] using hn.2)) ?_
  have h : ENNReal.ofReal (C * M * τ ^ (δ / 2)) / ENNReal.ofReal e ≤ ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_div_of_pos he]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ he).2 hτc)
  exact h.trans_lt hka

end KPZ.LimitHeights
