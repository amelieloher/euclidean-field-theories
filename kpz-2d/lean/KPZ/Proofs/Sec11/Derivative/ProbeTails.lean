module

public import KPZ.Proofs.Sec11.Derivative.DiskSandwich
public import KPZ.Proofs.Sec11.Derivative.PrelimitRate
import KPZ.Proofs.Sec11.Derivative.AreaScale
import KPZ.Proofs.Sec11.Derivative.StationaryLower
import KPZ.Proofs.Sec11.Derivative.StationaryUpper

/-! # The finite tests for stationary noise removal -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- Removal controls the enlarged-disk numerator from above. -/
public theorem disk_probe_upper_tendsto {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    (d : DerivativeDisk) (κ : ℝ) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω |
      let a := (S n).T * d.times.1.1
      let b := (S n).T * d.times.1.2
      let X := diskFactor (S n).side ((S n).radius η) d.center (d.radius + κ) (a + 1)
      ENNReal.ofReal (Real.exp (e * (S n).size η (S n).T)) *
        diskInitialMass (S n) d (Icc a b \ Icc a (a + 2)) X ω <
        diskInitialMass (S n) d (Icc a b) X ω}) atTop (𝓝 0) := by
  let k (n : ℕ) := ENNReal.ofReal (Real.exp (e * (S n).size η (S n).T))
  have hk : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) := by
    simpa only [k, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg] using
      ennreal_exp_neg_tendsto (size_tendsto hS hG) he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(time_mul_tendsto hS (sub_pos.mpr d.times.2)).eventually_ge_atTop (2 : ℝ)]
    with n hn
  let S₀ := S n
  let a := S₀.T * d.times.1.1
  let b := S₀.T * d.times.1.2
  let R := S₀.radius η
  let U := periodicDisk S₀.side R d.center (d.radius + κ)
  have hab : a + 2 ≤ b := by rw [mul_sub] at hn; dsimp [a, b, S₀]; linarith
  let g : Plane × Plane → ℝ≥0∞ := (U.indicator 1) ∘ Prod.snd
  have hg : Measurable g := (measurable_one.indicator
    (periodicDisk_open _ _ _ _).measurableSet).comp measurable_snd
  have hg₁ (z : Plane × Plane) : g z ≤ 1 := Set.indicator_le_self _ _ _
  exact initialMass_removal_upper_tail hCw S₀ zero_lt_two hab le_rfl (R • d.endpoint)
    (show a ∈ Icc a (b + 1) from ⟨le_rfl, by linarith⟩)
    (show a + 1 ∈ Icc a (b + 1) from ⟨by linarith, by linarith⟩)
    g hg hg₁ (k := k n) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top

/-- The lower comparison holds simultaneously for finitely many Gaussian probes,
including centers chosen after observing the rates among this fixed finite set. -/
public theorem gaussian_probes_lower_tendsto {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    (d : DerivativeDisk) (F : Finset Plane) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω | ∃ q ∈ F,
      let a := (S n).T * d.times.1.1
      let b := (S n).T * d.times.1.2
      let X (p : Path) := gaussian ((S n).radius η • q) (p (a + 1))
      ENNReal.ofReal (Real.exp (e * (S n).size η (S n).T)) *
        diskInitialMass (S n) d (Icc a b) X ω <
        diskInitialMass (S n) d (Icc a b \ Icc a (a + 2)) X ω}) atTop (𝓝 0) := by
  let k (n : ℕ) := ENNReal.ofReal (Real.exp (e * (S n).size η (S n).T))
  obtain ⟨C, _, hC⟩ := initialMass_removal_lower_tail η Cw hCw
  have ht : Tendsto (fun n => ENNReal.ofReal C / k n) atTop (𝓝 0) := by
    have hk : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) := by
      simpa only [k, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg] using
        ennreal_exp_neg_tendsto (size_tendsto hS hG) he
    have hc : Tendsto (ENNReal.ofReal C * ·) (𝓝 (0 : ℝ≥0∞)) (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [mul_zero] using ((ENNReal.continuous_const_mul (a := ENNReal.ofReal C) ENNReal.ofReal_ne_top).continuousAt
        (x := (0 : ℝ≥0∞))).tendsto
    exact hc.comp hk
  have hsum : Tendsto (fun n => ∑ _q ∈ F, ENNReal.ofReal C / k n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum F fun _ _ => ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(time_mul_tendsto hS (sub_pos.mpr d.times.2)).eventually_ge_atTop (2 : ℝ)]
    with n hn
  let S₀ := S n
  let a := S₀.T * d.times.1.1
  let b := S₀.T * d.times.1.2
  let R := S₀.radius η
  have hab : a + 2 ≤ b := by rw [mul_sub] at hn; dsimp [a, b, S₀]; linarith
  let E (q : Plane) : Set S₀.Ω :=
    {ω | let X (p : Path) := gaussian (R • q) (p (a + 1))
         k n * diskInitialMass S₀ d (Icc a b) X ω <
           diskInitialMass S₀ d (Icc a b \ Icc a (a + 2)) X ω}
  have hQ (q : Plane) : S₀.P (E q) ≤ ENNReal.ofReal C / k n :=
    hC S₀ a b hab (R • d.endpoint) (gaussian (R • q)) (measurable_gaussian _)
      (.inr ⟨_, rfl⟩) (k n) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  change S₀.P {ω | ∃ q ∈ F, ω ∈ E q} ≤ _
  rw [show {ω | ∃ q ∈ F, ω ∈ E q} = ⋃ q ∈ F, E q by ext ω; simp]
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun q _ => hQ q)

end KPZ.DerivativeProof
