module

public import KPZ.Statements.Weak.TwoPointsSteps
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Sanity

/-!
# Paper 1, Remark 6.7, step 1: the smoothed periodic kernels of `(e.ex.a)`

The kernels of `(e.ex.a)` at cutoff `d` and side `l` are `k_s(x) = ∫ ρ_d(w) p^l_s(x - w) dw`
(`twoPointsTorusKernel`). Here: `k_s` is the heat flow at time `s` of the periodised
autocorrelation `ρ^l_d`, it is even, periodic and bounded by `ρ_d(0)`, it converges to the
constant mode `l⁻²` exponentially fast (the heat gap on the torus), and
`∫_{𝕋_l} p^l_1(x) k_s(x - y) dx = k_{s+1}(y)` (the heat semigroup).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

open Foundations.HeightHeat

variable (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)

/-- The kernel `k_s(x) = ∫ ρ_d(w) p^l_s(x - w) dw` of `(e.ex.a)`. -/
def kt (s : ℝ) (x : Plane) : ℝ :=
  ∫ w, rescale d η.autocorr w * periodize l (heatKernel s) (x - w)

/-- The constant mode `l⁻²`. -/
def zeroMode : ℝ := (l.toReal ^ 2)⁻¹

theorem heat_neg (s : ℝ) (x : Plane) : heatKernel s (-x) = heatKernel s x := by
  simp only [heatKernel, norm_neg]

theorem periodize_heat_neg (s : ℝ) (x : Plane) :
    periodize l (heatKernel s) (-x) = periodize l (heatKernel s) x := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  unfold periodize
  conv_lhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro β
  change heatKernel s (-x - -(β : Plane)) = heatKernel s (x - β)
  rw [show -x - -(β : Plane) = -(x - β) by abel, heat_neg]

theorem rho_neg (x : Plane) : rescale d η.autocorr (-x) = rescale d η.autocorr x := by
  rw [rescale, rescale, smul_neg, η.autocorr_neg]

theorem measurable_rho : Measurable (rescale d η.autocorr) :=
  (resolvent_continuous_rescale_autocorr η d).measurable

/-- Lattice sums may be moved from one factor of a convolution to the other. -/
theorem lintegral_periodize_swap {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfs : ∀ x, Summable fun β : lattice l => f (x - β))
    (hgs : ∀ x, Summable fun β : lattice l => g (x - β)) (X : Plane) :
    ∫⁻ y, ENNReal.ofReal (f (X - y)) * ENNReal.ofReal (periodize l g y) =
      ∫⁻ w, ENNReal.ofReal (g w) * ENNReal.ofReal (periodize l f (X - w)) := by
  have := KPZ.countable_lattice l
  have e1 (y : Plane) : ENNReal.ofReal (periodize l g y) =
      ∑' β : lattice l, ENNReal.ofReal (g (y - β)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun β => hg0 _) (hgs y)
  have e2 (w : Plane) : ENNReal.ofReal (periodize l f (X - w)) =
      ∑' β : lattice l, ENNReal.ofReal (f (X - w - β)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun β => hf0 _) (hfs _)
  simp_rw [e1, e2, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun β => ?_, lintegral_tsum fun β => ?_]
  · refine tsum_congr fun β => ?_
    rw [← lintegral_add_right_eq_self _ (β : Plane)]
    refine lintegral_congr fun w => ?_
    simp only [add_sub_cancel_right]
    rw [mul_comm, show X - (w + β) = X - w - β by abel]
  · exact (hg.ennreal_ofReal.mul
      (hf.comp ((measurable_const.sub measurable_id).sub_const _)).ennreal_ofReal).aemeasurable
  · exact ((hf.comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul
      (hg.comp (measurable_id.sub_const _)).ennreal_ofReal).aemeasurable

/-- A nonnegative function with finite lower integral is integrable, and its integral is the lower
integral. -/
theorem ofReal_integral_of_lintegral {F : Plane → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfin : ∫⁻ x, ENNReal.ofReal (F x) < ⊤) :
    Integrable F ∧ ENNReal.ofReal (∫ x, F x) = ∫⁻ x, ENNReal.ofReal (F x) := by
  have hi : Integrable F :=
    ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)).2 hfin⟩
  exact ⟨hi, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hF0)⟩

variable {η d l}

theorem rhoPer_bounds (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (x : Plane) :
    0 ≤ periodize l (rescale d η.autocorr) x ∧
      periodize l (rescale d η.autocorr) x ≤ rescale d η.autocorr 0 :=
  resolvent_periodize_autocorr_bounds η hd (zero_lt_one.trans_le hl)
    ((ENNReal.ofReal_le_one.2 hd1).trans hl) x

theorem measurable_rhoPer (hd : 0 < d) (hl : 1 ≤ l) :
    Measurable (periodize l (rescale d η.autocorr)) :=
  (resolvent_continuous_periodize_autocorr η hd (zero_lt_one.trans_le hl)).measurable

/-- `k_s` is the heat flow of the periodised autocorrelation. -/
theorem heatAverage_rhoPer (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ}
    (hs : 0 < s) (x : Plane) :
    heatAverage s (periodize l (rescale d η.autocorr)) x = kt η d l s x := by
  have hL : l.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  have hb := rhoPer_bounds (η := η) hd hd1 hl
  have hρ0 (x : Plane) : 0 ≤ rescale d η.autocorr x := resolvent_rescale_autocorr_nonneg η x
  have hk0 (x : Plane) : 0 ≤ heatKernel s x := (kernel_pos hs x).le
  have hkm : Measurable (heatKernel s) := by unfold heatKernel; fun_prop
  have hP0 (x : Plane) : 0 ≤ periodize l (heatKernel s) x := (freeHeat_periodized_pos hL hs x).le
  have hPm : Measurable (periodize l (heatKernel s)) :=
    (Foundations.Killing.measurable_periodized_heat l).comp (measurable_const.prodMk measurable_id)
  have hA := heatAverage_integrable (measurable_rhoPer hd hl) (B := rescale d η.autocorr 0)
    (fun y => by rw [abs_of_nonneg (hb y).1]; exact (hb y).2) hs x
  have hA0 (y : Plane) : 0 ≤ heatKernel s (x - y) * periodize l (rescale d η.autocorr) y :=
    mul_nonneg (hk0 _) (hb y).1
  have hswap := lintegral_periodize_swap l (f := heatKernel s) (g := rescale d η.autocorr) hkm
    (measurable_rho η d) hk0 hρ0 (freeHeat_summable hL hs) (resolvent_summable_autocorr η hd) x
  have hlhs : ENNReal.ofReal (heatAverage s (periodize l (rescale d η.autocorr)) x) =
      ∫⁻ y, ENNReal.ofReal (heatKernel s (x - y)) *
        ENNReal.ofReal (periodize l (rescale d η.autocorr) y) := by
    rw [heatAverage, ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ hA0)]
    exact lintegral_congr fun y => ENNReal.ofReal_mul (hk0 _)
  have hFm : Measurable fun w => rescale d η.autocorr w * periodize l (heatKernel s) (x - w) :=
    (measurable_rho η d).mul (hPm.comp (measurable_const.sub measurable_id))
  have hF0 (w : Plane) : 0 ≤ rescale d η.autocorr w * periodize l (heatKernel s) (x - w) :=
    mul_nonneg (hρ0 w) (hP0 _)
  have hFl : ∫⁻ w, ENNReal.ofReal (rescale d η.autocorr w * periodize l (heatKernel s) (x - w)) =
      ENNReal.ofReal (heatAverage s (periodize l (rescale d η.autocorr)) x) := by
    rw [hlhs, hswap]
    exact lintegral_congr fun w => ENNReal.ofReal_mul (hρ0 w)
  obtain ⟨-, hK⟩ := ofReal_integral_of_lintegral hFm hF0 (hFl ▸ ENNReal.ofReal_lt_top)
  have hK' : ENNReal.ofReal (kt η d l s x) =
      ENNReal.ofReal (heatAverage s (periodize l (rescale d η.autocorr)) x) := hK.trans hFl
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hA0)
    (integral_nonneg hF0)).1 hK'.symm)

theorem kt_nonneg (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s)
    (x : Plane) : 0 ≤ kt η d l s x := by
  rw [← heatAverage_rhoPer hd hd1 hl hlt hs]
  exact (heatAverage_bounds hs (measurable_rhoPer hd hl) (fun y => (rhoPer_bounds hd hd1 hl y).1)
    (fun y => (rhoPer_bounds hd hd1 hl y).2) x).1

theorem kt_le (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s)
    (x : Plane) : kt η d l s x ≤ rescale d η.autocorr 0 := by
  rw [← heatAverage_rhoPer hd hd1 hl hlt hs]
  exact (heatAverage_bounds hs (measurable_rhoPer hd hl) (fun y => (rhoPer_bounds hd hd1 hl y).1)
    (fun y => (rhoPer_bounds hd hd1 hl y).2) x).2

theorem kt_neg (s : ℝ) (x : Plane) : kt η d l s (-x) = kt η d l s x := by
  unfold kt
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [rho_neg, show -x - -w = -(x - w) by abel, periodize_heat_neg]

theorem measurable_kt : Measurable fun p : ℝ × Plane => kt η d l p.1 p.2 := by
  have hG : Measurable fun q : (ℝ × Plane) × Plane =>
      rescale d η.autocorr q.2 * periodize l (heatKernel q.1.1) (q.1.2 - q.2) :=
    ((measurable_rho η d).comp measurable_snd).mul
      ((Foundations.Killing.measurable_periodized_heat l).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable

theorem kt_periodic (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ}
    (hs : 0 < s) : IsPeriodic l (kt η d l s) := by
  intro a ha x
  rw [← heatAverage_rhoPer hd hd1 hl hlt hs, ← heatAverage_rhoPer hd hd1 hl hlt hs]
  exact heatAverage_periodic s (fun b hb y => WeightAux.periodize_add_lattice l _ y hb) a ha x

/-- `∫_{𝕋_l} ρ^l_d = 1`. -/
theorem integral_cell_rhoPer (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∫ x in cell l, periodize l (rescale d η.autocorr) x = 1 := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hb := rhoPer_bounds (η := η) hd hd1 hl
  have hρ0 (x : Plane) : 0 ≤ rescale d η.autocorr x := resolvent_rescale_autocorr_nonneg η x
  have hl1 : ∫⁻ x in cell l, ENNReal.ofReal (periodize l (rescale d η.autocorr) x) = 1 := by
    have he (x : Plane) : ENNReal.ofReal (periodize l (rescale d η.autocorr) x) =
        moments_periodizeENN l (fun y => ENNReal.ofReal (rescale d η.autocorr y)) x :=
      moments_periodizeENN_ofReal l hρ0 (resolvent_summable_autocorr η hd x)
    simp_rw [he]
    change ∫⁻ x in cell l, ∑' β : lattice l, ENNReal.ofReal (rescale d η.autocorr (x + β)) = 1
    rw [KPZ.lintegral_cell_tsum_translate hl0 (measurable_rho η d).ennreal_ofReal,
      resolvent_lintegral_rescale_autocorr η hd]
  have hi : IntegrableOn (periodize l (rescale d η.autocorr)) (cell l) :=
    Foundations.HeatDuhamel.integrable_cell_of_bound hl0 hlt (measurable_rhoPer hd hl)
      (K := rescale d η.autocorr 0) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun x => (hb x).1),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hb x).1), hl1,
    ENNReal.toReal_one]

theorem heatFlow_eq_heatAverage {s : ℝ} (hs : 0 < s) (f : Plane → ℝ) (x : Plane) :
    heatFlow s f x = heatAverage s f x := by
  rw [heatFlow, ite_eq_left hs, heatAverage,
    ← integral_sub_left_eq_self (fun y => heatKernel s (x - y) * f y) volume x]
  simp only [sub_sub_cancel]

/-- **The heat gap for `k_s`.** `|k_s(x) - l⁻²| ≤ M e^{-cs}` for `s > 0`. -/
theorem kt_decay (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ s : ℝ, 0 < s → ∀ x,
      |kt η d l s x - zeroMode l| ≤ M * Real.exp (-c * s) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have := KPZ.isFiniteMeasure_cell hl0 hlt
  obtain ⟨c, D, hc, hD, hgap⟩ := Foundations.HeatDuhamel.heat_gap hl0 hlt
  have hb := rhoPer_bounds (η := η) hd hd1 hl
  let a := zeroMode l
  let f : Plane → ℝ := fun x => periodize l (rescale d η.autocorr) x - a
  have hfc : Continuous f :=
    (resolvent_continuous_periodize_autocorr η hd hl0).sub continuous_const
  have hf : ContDiff ℝ ((0 : ℕ) : ℕ∞) f := by
    have h0 : ContDiff ℝ 0 f := contDiff_zero.2 hfc
    exact_mod_cast h0
  have hp : IsPeriodic l f := fun b hb y => by
    simp only [f, WeightAux.periodize_add_lattice l _ y hb]
  have hi : IntegrableOn (periodize l (rescale d η.autocorr)) (cell l) :=
    Foundations.HeatDuhamel.integrable_cell_of_bound hl0 hlt (measurable_rhoPer hd hl)
      (K := rescale d η.autocorr 0) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2
  have hm : cellMean l f = 0 := by
    have hL : 0 < l.toReal := ENNReal.toReal_pos hl0.ne' hlt.ne
    rw [cellMean, integral_sub hi (integrable_const a), integral_cell_rhoPer hd hd1 hl hlt,
      setIntegral_const, smul_eq_mul, measureReal_def,
      Foundations.Tools.volume_cell_eq hl0 hlt, ENNReal.toReal_ofReal (by positivity)]
    simp only [a, zeroMode]
    field_simp
    ring
  have hfin : spatialCnNorm 0 f < ⊤ := Foundations.HeatDuhamel.spatialCnNorm_lt_top hl0 hlt hf hp
  refine ⟨c, D * (spatialCnNorm 0 f).toReal, hc, by positivity, fun s hs x => ?_⟩
  have hg := hgap hf hp hm s hs.le
  have hfin' : spatialCnNorm 0 (heatFlow s f) < ⊤ :=
    hg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have h1 := Foundations.HeatDuhamel.norm_iterated_le_toReal (le_refl 0) hfin' x
  rw [norm_iteratedFDeriv_zero] at h1
  have h2 : (spatialCnNorm 0 (heatFlow s f)).toReal ≤
      D * Real.exp (-c * s) * (spatialCnNorm 0 f).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hg
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : heatFlow s f x = kt η d l s x - a := by
    rw [heatFlow_eq_heatAverage hs, ← heatAverage_rhoPer hd hd1 hl hlt hs, heatAverage,
      heatAverage]
    simp only [f, mul_sub]
    rw [integral_sub (heatAverage_integrable (measurable_rhoPer hd hl)
        (B := rescale d η.autocorr 0)
        (fun y => by rw [abs_of_nonneg (hb y).1]; exact (hb y).2) hs x)
      ((kernel_integrable hs x).mul_const a), integral_mul_const, kernel_mass hs x, one_mul]
  rw [h3, Real.norm_eq_abs] at h1
  calc |kt η d l s x - zeroMode l| ≤ D * Real.exp (-c * s) * (spatialCnNorm 0 f).toReal :=
        h1.trans h2
    _ = D * (spatialCnNorm 0 f).toReal * Real.exp (-c * s) := by ring

/-- **The heat semigroup on the cell.** `∫_{𝕋_l} p^l_1(x) k_s(x - y) dx = k_{s+1}(y)`. -/
theorem integral_cell_heat_kt (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ}
    (hs : 0 < s) (y : Plane) :
    ∫ x in cell l, periodize l (heatKernel 1) x * kt η d l s (x - y) = kt η d l (s + 1) y := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hb := rhoPer_bounds (η := η) hd hd1 hl
  let F := kt η d l s
  have hFm : Measurable F := measurable_kt.comp (measurable_const.prodMk measurable_id)
  have hFp : IsPeriodic l F := kt_periodic hd hd1 hl hlt hs
  have hFb (x : Plane) : |F x| ≤ rescale d η.autocorr 0 := by
    rw [abs_of_nonneg (kt_nonneg hd hd1 hl hlt hs x)]; exact kt_le hd hd1 hl hlt hs x
  have hg : IsPeriodic l (fun x => F (x - y)) := fun b hb x => by
    change F (x + b - y) = F (x - y)
    rw [add_sub_right_comm]
    exact hFp b hb (x - y)
  rw [← NormalizedTest.cell_heat_integral hl0 hlt (g := fun x => F (x - y))
    (hFm.comp (measurable_id.sub_const y)) hg
    (B := rescale d η.autocorr 0) fun x => hFb _]
  rw [← integral_add_right_eq_self (fun x => heatKernel 1 x * F (x - y)) y]
  simp only [add_sub_cancel_right]
  have he : ∫ x, heatKernel 1 (x + y) * F x = heatAverage 1 F (-y) := by
    unfold heatAverage
    congr 1
    funext x
    rw [show -y - x = -(x + y) by abel, heat_neg]
  have hF : F = heatAverage s (periodize l (rescale d η.autocorr)) :=
    funext fun x => (heatAverage_rhoPer hd hd1 hl hlt hs x).symm
  rw [he, hF, heatAverage_comp (measurable_rhoPer hd hl) (B := rescale d η.autocorr 0)
    (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2) one_pos hs,
    heatAverage_rhoPer hd hd1 hl hlt (by positivity), kt_neg, add_comm]

end KPZ.Weak.TwoPoints.FixedCutoff
