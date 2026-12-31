module

public import KPZ.Statements.Sec10.Boxes
public import KPZ.Statements.Sec11.PrelimitKernel
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # A global probability bound for rescaled two-ended heights

Use the box estimate with linear spatial weight. This growth can still be
absorbed by the free heat parabola.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- At fixed duration the global linear growth envelope is bounded in probability.
The estimate is uniform over any deterministic starting times on the sequence. -/
public theorem eventually_rescaled_box
    {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw) (hbox : PeriodicBoxBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {τ : ℝ} (hτ : 0 < τ) (s : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n in atTop,
      (S n).P {ω | ¬ ∀ x y : Plane,
        |twoEndedHeight η (S n).d (S n).v (S n).ξ (s n) (s n + (S n).T * τ)
          ((S n).radius η • x) ((S n).radius η • y) ω -
            velocity η (S n).d (S n).v (S n).Pp (S n).ξp * ((S n).T * τ)| ≤
          B * (S n).size η (S n).T * (1 + ‖x‖ + ‖y‖)} < ENNReal.ofReal ε := by
  obtain ⟨K, _, hbox⟩ := hbox η Cw hCw
  obtain ⟨C, hC, hbox⟩ := hbox 1 1 one_pos le_rfl
  obtain ⟨B, hB, hsize⟩ := eventually_size_mul_le hS hG hτ
  obtain ⟨D, _, hradius⟩ := eventually_radius_le_mul_duration_radius hS hG hτ
  let L : ℝ := 2 * C * B / ε
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L * max 1 D, mul_pos hL (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  filter_upwards [hsize, hradius, eventually_box_threshold hS hG hτ K,
    (time_mul_tendsto hS hτ).eventually_ge_atTop (2 : ℝ), hS.1.eventually_gt_atTop 0]
    with n hn hnr hside htime hT
  let A := (S n).size η (S n).T
  let t := (S n).T * τ
  let r := growthRadius η (S n).d (S n).v (S n).Pp (S n).ξp t
  let R := (S n).radius η
  let γ := velocity η (S n).d (S n).v (S n).Pp (S n).ξp
  let f (x y : Plane) (ω : (S n).Ω) :=
    twoEndedHeight η (S n).d (S n).v (S n).ξ (s n) (s n + t) x y ω - γ * t
  let X (ω : (S n).Ω) := ⨆ x : Plane, ⨆ y : Plane,
    ENNReal.ofReal (|f (r • x) (r • y) ω| / (1 + ‖x‖ + ‖y‖))
  have hA : 0 < A := zero_lt_one.trans_le
    (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos (mul_pos hT hτ)
    (zero_lt_one.trans_le (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp t)))
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hT hA)
  have hX : MemLp X 1 (S n).P ∧
      eLpNorm X 1 (S n).P ≤ ENNReal.ofReal (C * (S n).size η t) := by
    have hh := hbox (S n).side (S n).side_ge (S n).side_lt (S n).Ωp (S n).Pp (S n).ξp
      (S n).whiteP (S n).Ω (S n).P (S n).ξ (S n).white (S n).d (S n).v (S n).window
      (s n) t htime hside
    simpa only [X, f, r, γ, KernelScale.size, Real.rpow_one, ENNReal.ofReal_one] using hh
  have hm := hX.1.aestronglyMeasurable
  have hint : (∫⁻ ω, X ω ∂(S n).P) ≤ ENNReal.ofReal (C * (B * A)) := by
    have he : eLpNorm X 1 (S n).P = ∫⁻ ω, X ω ∂(S n).P := by
      rw [eLpNorm_one_eq_lintegral_enorm hm]
      rfl
    rw [← he]
    exact hX.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn hC.le))
  have hinc : {ω | ¬ ∀ x y : Plane, |f (R • x) (R • y) ω| ≤
      L * max 1 D * A * (1 + ‖x‖ + ‖y‖)} ⊆ {ω | ENNReal.ofReal (L * A) ≤ X ω} := by
    intro ω hω
    by_contra hb
    have hx : X ω ≤ ENNReal.ofReal (L * A) := (lt_of_not_ge hb).le
    apply hω
    intro x y
    let k := R / r
    have hk : 0 ≤ k := (div_pos hR hr).le
    have hkd : k ≤ D := (div_le_iff₀ hr).2 hnr
    have he (z : Plane) : r • (k • z) = R • z := by
      rw [smul_smul, show r * k = R by dsimp [k]; field_simp]
    have hn' : 1 + ‖k • x‖ + ‖k • y‖ ≤ max 1 D * (1 + ‖x‖ + ‖y‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, mul_add, mul_add, mul_one]
      gcongr
      · exact le_max_left _ _
      · exact hkd.trans (le_max_right _ _)
      · exact hkd.trans (le_max_right _ _)
    have hxy : ENNReal.ofReal (|f (R • x) (R • y) ω| /
        (1 + ‖k • x‖ + ‖k • y‖)) ≤ ENNReal.ofReal (L * A) := by
      rw [← he x, ← he y]
      let W (a b : Plane) := ENNReal.ofReal (|f (r • a) (r • b) ω| / (1 + ‖a‖ + ‖b‖))
      exact (le_iSup (W (k • x)) (k • y)).trans ((le_iSup (fun a => ⨆ b, W a b) (k • x)).trans hx)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hA.le)).1 hxy
    exact ((div_le_iff₀ (by positivity)).1 hreal).trans
      ((mul_le_mul_of_nonneg_left hn' (mul_nonneg hL.le hA.le)).trans_eq (by ring))
  have hεhalf : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    ENNReal.ofReal_lt_ofReal_iff'.2 ⟨half_lt_self hε, hε⟩
  apply (measure_mono hinc).trans_lt
  refine (meas_ge_le_lintegral_div (μ := (S n).P) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (mul_pos hL hA)).ne' ENNReal.ofReal_ne_top).trans_lt ?_
  refine lt_of_le_of_lt ?_ hεhalf
  calc
    _ ≤ ENNReal.ofReal (C * (B * A)) / ENNReal.ofReal (L * A) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (mul_pos hL hA)]
      congr 1
      dsimp [L]
      field_simp

end KPZ.DerivativeProof
