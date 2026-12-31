module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Kernel
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Paper 1, Remark 6.7, step 1: the cell covariance of the heat-smoothed cutoff

With `φ = η^l_d` the periodised cutoff and `G_r` its heat flow at time `r > 0`,
`∫_{𝕋_l} G_r(x - y) G_r(x' - y) dy = k_{2r}(x - x')` (the convolution of `η_d` with its
reflection is `ρ_d`, and the heat semigroup), and `∫_{𝕋_l} G_r(x - y) dy = 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

open Foundations.HeightHeat

variable {η : Mollifier} {d : ℝ} {l : ℝ≥0∞}

theorem measurable_heat (s : ℝ) : Measurable (heatKernel s) := by
  unfold heatKernel; fun_prop

/-- The heat average of a bounded nonnegative function, as a lower integral. -/
theorem ofReal_heatAverage {f : Plane → ℝ} (hm : Measurable f) (h0 : ∀ y, 0 ≤ f y) {B : ℝ}
    (hB : ∀ y, f y ≤ B) {s : ℝ} (hs : 0 < s) (z : Plane) :
    ENNReal.ofReal (heatAverage s f z) =
      ∫⁻ u, ENNReal.ofReal (heatKernel s u) * ENNReal.ofReal (f (z - u)) := by
  have hi := heatAverage_integrable hm (B := B)
    (fun y => by rw [abs_of_nonneg (h0 y)]; exact hB y) hs z
  rw [heatAverage, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg (kernel_pos hs _).le (h0 y)),
    ← lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (heatKernel s (z - y) * f y)) z]
  refine lintegral_congr fun u => ?_
  simp only [sub_sub_cancel]
  rw [ENNReal.ofReal_mul (kernel_pos hs _).le]

/-- Tonelli for a cell integral against a heat average. -/
theorem lintegral_cell_heatAverage {F : Plane → ℝ≥0∞} (hF : Measurable F) {f : Plane → ℝ}
    (hm : Measurable f) (h0 : ∀ y, 0 ≤ f y) {B : ℝ} (hB : ∀ y, f y ≤ B) {s : ℝ} (hs : 0 < s)
    (b : Plane) :
    ∫⁻ y in cell l, F y * ENNReal.ofReal (heatAverage s f (b - y)) =
      ∫⁻ u, ENNReal.ofReal (heatKernel s u) *
        ∫⁻ y in cell l, F y * ENNReal.ofReal (f (b - u - y)) := by
  simp_rw [ofReal_heatAverage hm h0 hB hs]
  have hk : Measurable fun u => ENNReal.ofReal (heatKernel s u) :=
    (measurable_heat s).ennreal_ofReal
  have hG : Measurable (Function.uncurry fun y u =>
      F y * (ENNReal.ofReal (heatKernel s u) * ENNReal.ofReal (f (b - y - u)))) :=
    (hF.comp measurable_fst).mul ((hk.comp measurable_snd).mul
      (hm.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).ennreal_ofReal)
  calc ∫⁻ y in cell l, F y * ∫⁻ u, ENNReal.ofReal (heatKernel s u) *
        ENNReal.ofReal (f (b - y - u))
      = ∫⁻ y in cell l, ∫⁻ u, F y * (ENNReal.ofReal (heatKernel s u) *
          ENNReal.ofReal (f (b - y - u))) :=
        lintegral_congr fun y => (lintegral_const_mul _
          (hk.mul (hm.comp ((measurable_const.sub_const _).sub measurable_id)).ennreal_ofReal)).symm
    _ = ∫⁻ u, ∫⁻ y in cell l, F y * (ENNReal.ofReal (heatKernel s u) *
          ENNReal.ofReal (f (b - y - u))) := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := lintegral_congr fun u => by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [show b - y - u = b - u - y by abel]
        ring

theorem phi_nonneg (x : Plane) : 0 ≤ periodize l (rescale d η) x :=
  tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (η.nonneg _)

theorem measurable_phi (hd : 0 < d) (hl0 : 0 < l) : Measurable (periodize l (rescale d η)) :=
  (Foundations.Profile.continuous_periodized_rescale η hl0 hd).measurable

theorem phi_periodic : IsPeriodic l (periodize l (rescale d η)) :=
  fun _ hb y => WeightAux.periodize_add_lattice l _ y hb

theorem phi_bounded (hd : 0 < d) (hl0 : 0 < l) (hlt : l < ⊤) :
    ∃ B : ℝ, ∀ x, periodize l (rescale d η) x ≤ B := by
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic hl0 hlt
    (h := ⟨_, Foundations.Profile.continuous_periodized_rescale η hl0 hd⟩) phi_periodic
  exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-- `∫_{𝕋_l} η^l_d(a - y) η^l_d(b - y) dy = ρ^l_d(a - b)`. -/
theorem lintegral_cell_phi (hd : 0 < d) (hl0 : 0 < l) (a b : Plane) :
    ∫⁻ y in cell l, ENNReal.ofReal (periodize l (rescale d η) (a - y)) *
        ENNReal.ofReal (periodize l (rescale d η) (b - y)) =
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (a - b)) := by
  have hi := Foundations.Profile.integrableOn_cell_prod hl0 (Foundations.Profile.contDiff_rescale η d)
    (fun _ => Foundations.Profile.rescale_vanishes η hd) a b
  have hp : pairPotential η d 1 = rescale d η.autocorr := by
    funext y; simp only [pairPotential, one_mul]
  have hρ := Foundations.Profile.integral_cell_rescale η hd hl0 1 a b
  rw [mul_one, hp] at hρ
  rw [← hρ, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg (phi_nonneg _) (phi_nonneg _))]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (phi_nonneg _)).symm

theorem summable_rescale (hd : 0 < d) (x : Plane) :
    Summable (fun β : lattice l => rescale d η (x - β)) := by
  by_cases hl : l.toReal = 0
  · have hlat : lattice l = {0} := by ext y; simp [lattice, hl]
    rw [hlat]
    exact Summable.of_finite
  · classical
    obtain ⟨B, hB⟩ := Foundations.Profile.periodize_eq_sum_on_ball hl (S := ‖x‖)
      (fun _ => Foundations.Profile.rescale_vanishes η hd)
    exact summable_of_ne_finset_zero fun β hβ => hB x le_rfl β hβ

theorem lintegral_rescale (hd : 0 < d) : ∫⁻ x, ENNReal.ofReal (rescale d η x) = 1 := by
  have hc : Continuous (rescale d η) := (Foundations.Profile.contDiff_rescale η d).continuous
  have hcomp : HasCompactSupport (rescale d η) := by
    refine HasCompactSupport.intro' (isCompact_closedBall 0 (d / 8)) Metric.isClosed_closedBall ?_
    intro x hx
    apply Foundations.Profile.rescale_vanishes η hd
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have h0 (x : Plane) : 0 ≤ rescale d η x := mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (η.nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcomp)
    (ae_of_all _ h0)]
  change ENNReal.ofReal (∫ x, (d ^ 2)⁻¹ * η (d⁻¹ • x)) = _
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume η _
    (hR := (inv_nonneg.mpr hd.le)), finrank_euclideanSpace_fin, η.integral_eq_one,
    smul_eq_mul, ← inv_pow, mul_one, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hd.ne')),
    ENNReal.ofReal_one]

/-- `∫_{𝕋_l} η^l_d(c - y) dy = 1`. -/
theorem lintegral_cell_phi_one (hd : 0 < d) (hl0 : 0 < l) (c : Plane) :
    ∫⁻ y in cell l, ENNReal.ofReal (periodize l (rescale d η) (c - y)) = 1 := by
  have h0 (x : Plane) : 0 ≤ rescale d η x := mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (η.nonneg _)
  have hm : Measurable fun y => ENNReal.ofReal (rescale d η (c - y)) :=
    ((Foundations.Profile.contDiff_rescale η d).continuous.measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  have he (y : Plane) : ENNReal.ofReal (periodize l (rescale d η) (c - y)) =
      ∑' β : lattice l, ENNReal.ofReal (rescale d η (c - (y + β))) := by
    rw [periodize, ENNReal.ofReal_tsum_of_nonneg (fun _ => h0 _) (summable_rescale hd _)]
    exact tsum_congr fun β => by rw [sub_sub]
  simp_rw [he]
  rw [KPZ.lintegral_cell_tsum_translate hl0 hm, lintegral_sub_left_eq_self
    (fun y => ENNReal.ofReal (rescale d η y)) c, lintegral_rescale hd]

theorem lintegral_heat {s : ℝ} (hs : 0 < s) : ∫⁻ u, ENNReal.ofReal (heatKernel s u) = 1 := by
  have h1 := kernel_mass hs 0
  have hi := kernel_integrable hs 0
  simp only [zero_sub, heat_neg] at h1 hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (kernel_pos hs _).le), h1,
    ENNReal.ofReal_one]

/-- **The cell covariance of the smoothed cutoff.**
`∫_{𝕋_l} G_r(x - y) G_r(x' - y) dy = k_{2r}(x - x')`, `G_r = e^{rΔ/2} η^l_d`. -/
theorem integral_cell_heatAverage_mul (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {r : ℝ} (hr : 0 < r) (x x' : Plane) :
    ∫ y in cell l, heatAverage r (periodize l (rescale d η)) (x - y) *
        heatAverage r (periodize l (rescale d η)) (x' - y) = kt η d l (2 * r) (x - x') := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨B, hB⟩ := phi_bounded (η := η) hd hl0 hlt
  have hφm : Measurable (periodize l (rescale d η)) := measurable_phi hd hl0
  let G := heatAverage r (periodize l (rescale d η))
  have hGm : Measurable G := measurable_heatAverage r hφm
  have hGb (z : Plane) : 0 ≤ G z ∧ G z ≤ B := heatAverage_bounds hr hφm phi_nonneg hB z
  have hρb := rhoPer_bounds (η := η) hd hd1 hl
  have hρa : ∀ y, |periodize l (rescale d η.autocorr) y| ≤ rescale d η.autocorr 0 := fun y => by
    rw [abs_of_nonneg (hρb y).1]; exact (hρb y).2
  have hkt : kt η d l r = heatAverage r (periodize l (rescale d η.autocorr)) :=
    funext fun z => (heatAverage_rhoPer hd hd1 hl hlt hr z).symm
  have hin (u' : Plane) : ∫⁻ y in cell l, ENNReal.ofReal (G (x - y)) *
      ENNReal.ofReal (periodize l (rescale d η) (x' - u' - y)) =
        ENNReal.ofReal (kt η d l r (x' - u' - x)) := by
    simp_rw [mul_comm (ENNReal.ofReal (G (x - _)))]
    rw [lintegral_cell_heatAverage
      (F := fun y => ENNReal.ofReal (periodize l (rescale d η) (x' - u' - y)))
      (hφm.comp (measurable_const.sub measurable_id)).ennreal_ofReal hφm phi_nonneg hB hr x]
    simp_rw [lintegral_cell_phi hd hl0]
    rw [← heatAverage_rhoPer hd hd1 hl hlt hr, ofReal_heatAverage (measurable_rhoPer hd hl)
      (fun y => (hρb y).1) (fun y => (hρb y).2) hr]
    conv_rhs => rw [← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    simp only [heat_neg]
    congr 3
    abel
  have hL : ∫⁻ y in cell l, ENNReal.ofReal (G (x - y)) * ENNReal.ofReal (G (x' - y)) =
      ENNReal.ofReal (kt η d l (2 * r) (x - x')) := by
    rw [lintegral_cell_heatAverage (F := fun y => ENNReal.ofReal (G (x - y)))
      (hGm.comp (measurable_const.sub measurable_id)).ennreal_ofReal hφm phi_nonneg hB hr x']
    simp_rw [hin, show ∀ u : Plane, x' - u - x = x' - x - u from fun u => by abel]
    rw [← ofReal_heatAverage (f := kt η d l r)
      (measurable_kt.comp (measurable_const.prodMk measurable_id))
      (kt_nonneg hd hd1 hl hlt hr) (kt_le hd hd1 hl hlt hr) hr, hkt,
      heatAverage_comp (measurable_rhoPer hd hl) hρa hr hr,
      heatAverage_rhoPer hd hd1 hl hlt (by positivity), ← two_mul,
      show x' - x = -(x - x') by abel, kt_neg]
  have hi : IntegrableOn (fun y => G (x - y) * G (x' - y)) (cell l) :=
    Foundations.HeatDuhamel.integrable_cell_of_bound hl0 hlt
      ((hGm.comp (measurable_const.sub measurable_id)).mul
        (hGm.comp (measurable_const.sub measurable_id))) (K := B * B) fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hGb _).1 (hGb _).1)]
      exact mul_le_mul (hGb _).2 (hGb _).2 (hGb _).1 ((hGb 0).1.trans (hGb 0).2)
  have h0 : ∀ y, 0 ≤ G (x - y) * G (x' - y) := fun y => mul_nonneg (hGb _).1 (hGb _).1
  refine (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (KPZ.Maps.measurableSet_cell l) fun y _ => h0 y)
    (kt_nonneg hd hd1 hl hlt (by positivity) _)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), ← hL]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (hGb _).1

/-- `∫_{𝕋_l} G_r(c - y) dy = 1`. -/
theorem integral_cell_heatAverage (hd : 0 < d) (hl : 1 ≤ l) (hlt : l < ⊤) {r : ℝ} (hr : 0 < r)
    (c : Plane) : ∫ y in cell l, heatAverage r (periodize l (rescale d η)) (c - y) = 1 := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨B, hB⟩ := phi_bounded (η := η) hd hl0 hlt
  have hφm : Measurable (periodize l (rescale d η)) := measurable_phi hd hl0
  let G := heatAverage r (periodize l (rescale d η))
  have hGm : Measurable G := measurable_heatAverage r hφm
  have hGb (z : Plane) : 0 ≤ G z ∧ G z ≤ B := heatAverage_bounds hr hφm phi_nonneg hB z
  have hL : ∫⁻ y in cell l, ENNReal.ofReal (G (c - y)) = 1 := by
    have h := lintegral_cell_heatAverage (l := l) (F := fun _ => 1) measurable_const hφm
      phi_nonneg hB hr c
    simp only [one_mul] at h
    rw [h]
    simp_rw [lintegral_cell_phi_one hd hl0, mul_one]
    exact lintegral_heat hr
  have hi : IntegrableOn (fun y => G (c - y)) (cell l) :=
    Foundations.HeatDuhamel.integrable_cell_of_bound hl0 hlt
      (hGm.comp (measurable_const.sub measurable_id)) (K := B) fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGb _).1]; exact (hGb _).2
  rw [← ENNReal.toReal_ofReal (setIntegral_nonneg (KPZ.Maps.measurableSet_cell l) fun y _ => (hGb _).1),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hGb _).1), hL,
    ENNReal.toReal_one]

/-- `l² · l⁻² = 1`. -/
theorem volume_cell_mul_zeroMode (hl : 1 ≤ l) (hlt : l < ⊤) :
    volume.real (cell l) * zeroMode l = 1 := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl0.ne' hlt.ne
  rw [measureReal_def, Foundations.Tools.volume_cell_eq hl0 hlt,
    ENNReal.toReal_ofReal (by positivity), zeroMode, mul_inv_cancel₀ (by positivity)]

/-- **The cell covariance of the centred profile.**
`∫_{𝕋_l} (G_r(x - y) - l⁻²)(G_r(x' - y) - l⁻²) dy = k_{2r}(x - x') - l⁻²`. -/
theorem integral_cell_centred_mul (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {r : ℝ} (hr : 0 < r) (x x' : Plane) :
    ∫ y in cell l, (heatAverage r (periodize l (rescale d η)) (x - y) - zeroMode l) *
        (heatAverage r (periodize l (rescale d η)) (x' - y) - zeroMode l) =
      kt η d l (2 * r) (x - x') - zeroMode l := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have := KPZ.isFiniteMeasure_cell hl0 hlt
  obtain ⟨B, hB⟩ := phi_bounded (η := η) hd hl0 hlt
  have hφm : Measurable (periodize l (rescale d η)) := measurable_phi hd hl0
  set G := heatAverage r (periodize l (rescale d η)) with hG
  have hGm : Measurable G := measurable_heatAverage r hφm
  have hGb (z : Plane) : 0 ≤ G z ∧ G z ≤ B := heatAverage_bounds hr hφm phi_nonneg hB z
  have hint (c : Plane) : IntegrableOn (fun y => G (c - y)) (cell l) :=
    Foundations.HeatDuhamel.integrable_cell_of_bound hl0 hlt
      (hGm.comp (measurable_const.sub measurable_id)) (K := B) fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGb _).1]; exact (hGb _).2
  have hprod : IntegrableOn (fun y => G (x - y) * G (x' - y)) (cell l) :=
    Foundations.HeatDuhamel.integrable_cell_of_bound hl0 hlt
      ((hGm.comp (measurable_const.sub measurable_id)).mul
        (hGm.comp (measurable_const.sub measurable_id))) (K := B * B) fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hGb _).1 (hGb _).1)]
      exact mul_le_mul (hGb _).2 (hGb _).2 (hGb _).1 ((hGb 0).1.trans (hGb 0).2)
  set a := zeroMode l
  have he : (fun y => (G (x - y) - a) * (G (x' - y) - a)) =
      fun y => G (x - y) * G (x' - y) - a * G (x - y) - a * G (x' - y) + a ^ 2 := by
    funext y; ring
  have h1 : IntegrableOn (fun y => G (x - y) * G (x' - y) - a * G (x - y)) (cell l) :=
    hprod.sub ((hint x).const_mul a)
  have h2 : IntegrableOn
      (fun y => G (x - y) * G (x' - y) - a * G (x - y) - a * G (x' - y)) (cell l) :=
    h1.sub ((hint x').const_mul a)
  rw [he, integral_add h2 (integrable_const _), integral_sub h1 ((hint x').const_mul a),
    integral_sub hprod ((hint x).const_mul a), integral_const_mul, integral_const_mul,
    integral_cell_heatAverage_mul hd hd1 hl hlt hr, integral_cell_heatAverage hd hl hlt hr,
    integral_cell_heatAverage hd hl hlt hr, setIntegral_const, smul_eq_mul]
  have hv := volume_cell_mul_zeroMode hl hlt
  have : volume.real (cell l) * a ^ 2 = a := by rw [pow_two, ← mul_assoc, hv, one_mul]
  rw [this]
  ring

end KPZ.Weak.TwoPoints.FixedCutoff
