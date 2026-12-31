module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import KPZ.Proofs.Common.GaussianKernels

/-!
# Differentiating the free heat kernels

The derivative formulas are from the proof of Lemma 5.12.
-/

namespace KPZ

open Set Filter MeasureTheory
open scoped ENNReal Topology

private noncomputable def freeLatticePoint (a : ℝ) (m : Fin 2 → ℤ) : Plane :=
  a • WithLp.toLp 2 (fun i => (m i : ℝ))

private theorem freeLatticePoint_injective {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (freeLatticePoint a) := by
  intro m n h
  funext i
  have hi := congrArg (fun x : Plane => x i) h
  change a * (m i : ℝ) = a * (n i : ℝ) at hi
  exact_mod_cast mul_left_cancel₀ ha hi

public noncomputable def freeLatticeEquiv (l : ℝ≥0∞) (ha : l.toReal ≠ 0) :
    (Fin 2 → ℤ) ≃ lattice l :=
  Equiv.ofInjective (freeLatticePoint l.toReal) (freeLatticePoint_injective ha)

public theorem freeGaussianLatticeSummable {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {b : ℝ} (hb : 0 < b) :
    Summable (fun β : lattice l => Real.exp (-b * ‖(β : Plane)‖ ^ 2)) := by
  let f : ℤ → ℝ := fun k => Real.exp (-(b * l.toReal ^ 2) * (k : ℝ) ^ 2)
  have hf : Summable f := KPZ.summable_int_gaussian (by positivity)
  apply (freeLatticeEquiv l hl).summable_iff.mp
  refine ((finTwoArrowEquiv ℤ).summable_iff.mpr
    (summable_mul_of_summable_norm hf.norm hf.norm)).congr (fun m => ?_)
  have hc (i : Fin 2) : (freeLatticeEquiv l hl m : Plane) i = l.toReal * (m i : ℝ) := rfl
  change f (m 0) * f (m 1) = Real.exp (-b * ‖(freeLatticeEquiv l hl m : Plane)‖ ^ 2)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hc, hc]
  simp only [f, ← Real.exp_add]
  congr 1
  ring

public noncomputable def freeHeatSpaceDeriv (t : ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  (-(heatKernel t x / t)) • innerSL ℝ x

private theorem freeHeat_hasFDerivAt {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasFDerivAt (heatKernel t) (freeHeatSpaceDeriv t x) x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
    (-(2 * t)⁻¹)).exp.const_mul (2 * Real.pi * t)⁻¹)
  convert h using 1
  · funext y
    simp only [heatKernel]
    congr 2
    ring
  · ext v
    simp only [freeHeatSpaceDeriv, heatKernel, smul_apply, smul_eq_mul]
    rw [show -(2 * t)⁻¹ * ‖x‖ ^ 2 = -‖x‖ ^ 2 / (2 * t) by ring]
    field_simp
    ring

public theorem freeHeatSpaceDeriv_norm {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖freeHeatSpaceDeriv t x‖ = heatKernel t x * (‖x‖ / t) := by
  have hp : 0 ≤ heatKernel t x := by unfold heatKernel; positivity
  rw [freeHeatSpaceDeriv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg hp ht.le)]
  ring

private noncomputable def freeHeatTimeDeriv (t : ℝ) (x : Plane) : ℝ :=
  heatKernel t x * (‖x‖ ^ 2 / (2 * t ^ 2) - t⁻¹)

private theorem freeHeat_hasDerivAt {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun s => heatKernel s x) (freeHeatTimeDeriv t x) t := by
  have hden := (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hexp := ((hasDerivAt_const t (-‖x‖ ^ 2)).div
    ((hasDerivAt_id t).const_mul 2) (by positivity : 2 * t ≠ 0)).exp
  convert (hden.inv (by positivity : 2 * Real.pi * t ≠ 0)).mul hexp using 1
  · rfl
  · change (2 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * t)) *
        (‖x‖ ^ 2 / (2 * t ^ 2) - t⁻¹) =
        -(2 * Real.pi * 1) / (2 * Real.pi * t) ^ 2 * Real.exp (-‖x‖ ^ 2 / (2 * t)) +
        (2 * Real.pi * t)⁻¹ * (Real.exp (-‖x‖ ^ 2 / (2 * t)) *
          ((0 * (2 * t) - -‖x‖ ^ 2 * (2 * 1)) / (2 * t) ^ 2))
    field_simp
    ring

private theorem freeHeat_envelope {a b R t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    {x : Plane} (hx : ‖x‖ ≤ R) (β : Plane) :
    heatKernel t (x - β) * (1 + ‖x - β‖ ^ 2) ≤
      ((2 * Real.pi * a)⁻¹ * (1 + 4 * b) * Real.exp (R ^ 2 / (4 * b))) *
        Real.exp (-(8 * b)⁻¹ * ‖β‖ ^ 2) := by
  have ht := ha.trans_le hat
  have hb := ht.trans_le htb
  let u := ‖x - β‖
  have hu : 0 ≤ u := norm_nonneg _
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have htri : ‖β‖ ≤ R + u := by
    calc
      ‖β‖ = ‖x - (x - β)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - β‖ := norm_sub_le _ _
      _ ≤ R + u := add_le_add_left hx _
  have hsq : ‖β‖ ^ 2 ≤ 2 * R ^ 2 + 2 * u ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg β) htri 2, sq_nonneg (R - u)]
  have he : 1 + u ^ 2 ≤ (1 + 4 * b) * Real.exp (u ^ 2 / (4 * b)) := by
    have h := Real.add_one_le_exp (u ^ 2 / (4 * b))
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 4 * b by positivity)
    have hcancel : 4 * b * (u ^ 2 / (4 * b)) = u ^ 2 := by field_simp
    nlinarith only [hh, hcancel, hb, show 0 ≤ u ^ 2 / (4 * b) by positivity]
  have hscale : -u ^ 2 / (2 * t) ≤ -u ^ 2 / (2 * b) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr
  have harg : -u ^ 2 / (4 * b) ≤ R ^ 2 / (4 * b) + -(8 * b)⁻¹ * ‖β‖ ^ 2 := by
    field_simp
    linarith only [hsq]
  calc
    _ ≤ (2 * Real.pi * a)⁻¹ * Real.exp (-u ^ 2 / (2 * b)) *
        ((1 + 4 * b) * Real.exp (u ^ 2 / (4 * b))) := by
      unfold heatKernel
      change (2 * Real.pi * t)⁻¹ * Real.exp (-u ^ 2 / (2 * t)) * (1 + u ^ 2) ≤ _
      gcongr
    _ = (2 * Real.pi * a)⁻¹ * (1 + 4 * b) * Real.exp (-u ^ 2 / (4 * b)) := by
      rw [show -u ^ 2 / (4 * b) = -u ^ 2 / (2 * b) + u ^ 2 / (4 * b) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc ((2 * Real.pi * a)⁻¹ * (1 + 4 * b)) _ _, ← Real.exp_add]
      gcongr

/-- On bounded spatial sets and compact positive time intervals, the kernels
and both families of first derivatives have a common summable majorant. -/
private theorem freeHeat_majorant {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ M : lattice l → ℝ, Summable M ∧ ∀ (β : lattice l) (t : ℝ) (x : Plane),
      a ≤ t → t ≤ b → ‖x‖ ≤ R →
      ‖heatKernel t (x - β)‖ ≤ M β ∧
      ‖freeHeatSpaceDeriv t (x - β)‖ ≤ M β ∧
      ‖freeHeatTimeDeriv t (x - β)‖ ≤ M β := by
  have hb := ha.trans_le hab
  let c := (2 * Real.pi * a)⁻¹ * (1 + 4 * b) * Real.exp (R ^ 2 / (4 * b))
  let d := 1 + a⁻¹ + (2 * a ^ 2)⁻¹
  refine ⟨fun β => (d * c) * Real.exp (-(8 * b)⁻¹ * ‖(β : Plane)‖ ^ 2), ?_, ?_⟩
  · exact (freeGaussianLatticeSummable hl (by positivity)).mul_left _
  intro β t x hat htb hx
  have ht := ha.trans_le hat
  let u := ‖x - (β : Plane)‖
  let p := heatKernel t (x - β)
  have hu : 0 ≤ u := norm_nonneg _
  have hp : 0 ≤ p := by dsimp [p, heatKernel]; positivity
  have h := freeHeat_envelope ha hat htb hx (β : Plane)
  change p * (1 + u ^ 2) ≤ _ at h
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hfin := mul_le_mul_of_nonneg_left h hd
  change d * (p * (1 + u ^ 2)) ≤ d * (c * _) at hfin
  rw [← mul_assoc d c] at hfin
  have hden : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha hat
  have hden₂ : (2 * t ^ 2)⁻¹ ≤ (2 * a ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have hspace : u / t ≤ d * (1 + u ^ 2) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ u * a⁻¹ := mul_le_mul_of_nonneg_left hden hu
      _ ≤ (1 + u ^ 2) * a⁻¹ := by gcongr; nlinarith only [sq_nonneg (u - 1)]
      _ ≤ _ := by
        rw [mul_comm d]
        gcongr
        dsimp only [d]
        linarith only [show 0 ≤ (2 * a ^ 2)⁻¹ by positivity]
  have htime : |u ^ 2 / (2 * t ^ 2) - t⁻¹| ≤ d * (1 + u ^ 2) := by
    calc
      _ ≤ u ^ 2 / (2 * t ^ 2) + t⁻¹ := by
        have h := abs_sub (u ^ 2 / (2 * t ^ 2)) t⁻¹
        rw [abs_of_nonneg (show 0 ≤ u ^ 2 / (2 * t ^ 2) by positivity),
          abs_of_nonneg (show 0 ≤ t⁻¹ by positivity)] at h
        exact h
      _ ≤ u ^ 2 * (2 * a ^ 2)⁻¹ + a⁻¹ := by rw [div_eq_mul_inv]; gcongr
      _ ≤ _ := by
        dsimp only [d]
        nlinarith only [sq_nonneg u, show 0 ≤ (2 * a ^ 2)⁻¹ by positivity,
          show 0 ≤ a⁻¹ * u ^ 2 by positivity]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg hp]
    have hd₁ : 1 ≤ d * (1 + u ^ 2) := by
      dsimp only [d]
      nlinarith only [sq_nonneg u, show 0 ≤ a⁻¹ by positivity,
        show 0 ≤ (2 * a ^ 2)⁻¹ by positivity,
        show 0 ≤ a⁻¹ * u ^ 2 by positivity,
        show 0 ≤ (2 * a ^ 2)⁻¹ * u ^ 2 by positivity]
    exact (le_mul_of_one_le_right hp hd₁).trans (by rw [mul_left_comm]; exact hfin)
  · rw [freeHeatSpaceDeriv_norm ht]
    exact (mul_le_mul_of_nonneg_left hspace hp).trans (by rw [mul_left_comm]; exact hfin)
  · rw [freeHeatTimeDeriv, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left htime hp).trans (by rw [mul_left_comm]; exact hfin)

public theorem freeHeat_summable {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {t : ℝ}
    (ht : 0 < t) (x : Plane) :
    Summable (fun β : lattice l => heatKernel t (x - β)) := by
  obtain ⟨M, hM, h⟩ := freeHeat_majorant hl ht (le_refl t) (R := ‖x‖)
  exact Summable.of_norm_bounded hM fun β => (h β t x le_rfl le_rfl le_rfl).1

public theorem freeHeat_spaceSummable {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {t : ℝ}
    (ht : 0 < t) (x : Plane) :
    Summable (fun β : lattice l => ‖freeHeatSpaceDeriv t (x - β)‖) := by
  obtain ⟨M, hM, h⟩ := freeHeat_majorant hl ht (le_refl t) (R := ‖x‖)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun β => (h β t x le_rfl le_rfl le_rfl).2.1) hM

public theorem freeHeat_periodized_pos {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {t : ℝ}
    (ht : 0 < t) (x : Plane) :
    0 < periodize l (heatKernel t) x := by
  let β : lattice l := ⟨0, zero_mem_lattice l⟩
  have hn (β : lattice l) : 0 ≤ heatKernel t (x - β) := by unfold heatKernel; positivity
  have hp : 0 < heatKernel t (x - β) := by unfold heatKernel; positivity
  exact hp.trans_le ((freeHeat_summable hl ht x).le_tsum β (fun β' _ => hn β'))

public theorem freeHeat_periodized_spatial {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (periodize l (heatKernel t)) ∧ ∀ x : Plane,
      HasFDerivAt (periodize l (heatKernel t))
        (∑' β : lattice l, freeHeatSpaceDeriv t (x - β)) x := by
  have hlocal (R : ℝ) (hR : 0 < R) :
      (∀ x ∈ Metric.ball (0 : Plane) R,
        HasFDerivAt (periodize l (heatKernel t))
          (∑' β : lattice l, freeHeatSpaceDeriv t (x - β)) x) ∧
      ContDiffOn ℝ 1 (periodize l (heatKernel t)) (Metric.ball (0 : Plane) R) := by
    obtain ⟨M, hM, h⟩ := freeHeat_majorant hl ht (le_refl t) (R := R)
    have hbound (β : lattice l) (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) R) :
        ‖freeHeatSpaceDeriv t (x - β)‖ ≤ M β :=
      (h β t x le_rfl le_rfl
        (by
          rw [Metric.mem_ball, dist_zero_right] at hx
          exact hx.le)).2.1
    have hdiff (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) R) :
        HasFDerivAt (periodize l (heatKernel t))
          (∑' β : lattice l, freeHeatSpaceDeriv t (x - β)) x :=
      hasFDerivAt_tsum_of_isPreconnected hM Metric.isOpen_ball
        (convex_ball (0 : Plane) R).isPreconnected
        (fun β y _ => by
          have hsub : HasFDerivAt (fun v : Plane => v - (β : Plane))
              (ContinuousLinearMap.id ℝ Plane) y :=
            (hasFDerivAt_id y).sub_const (β : Plane)
          have hc := (freeHeat_hasFDerivAt ht (y - β)).comp y hsub
          rw [ContinuousLinearMap.comp_id] at hc
          exact hc)
        hbound (Metric.mem_ball_self hR) (freeHeat_summable hl ht 0) hx
    refine ⟨hdiff, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen
      Metric.isOpen_ball]
    refine ⟨fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    apply ContinuousOn.congr _ (fun x hx => (hdiff x hx).fderiv)
    apply continuousOn_tsum (u := M) _ hM hbound
    intro β
    apply Continuous.continuousOn
    have hp : Continuous (fun x : Plane => heatKernel t (x - β)) :=
      (show Differentiable ℝ (heatKernel t) from fun x =>
        (freeHeat_hasFDerivAt ht x).differentiableAt).continuous.comp
          (continuous_id.sub continuous_const)
    exact (hp.div_const t).neg.smul
      ((innerSL ℝ (E := Plane)).continuous.comp (continuous_id.sub continuous_const))
  have hm (x : Plane) : x ∈ Metric.ball (0 : Plane) (‖x‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x =>
    (hlocal _ (by positivity)).1 x (hm x)⟩
  exact ((hlocal _ (by positivity)).2 x (hm x)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (hm x))

private theorem freeHeat_periodized_time {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun s => periodize l (heatKernel s) x)
      (∑' β : lattice l, freeHeatTimeDeriv t (x - β)) t := by
  have ha : 0 < t / 2 := by positivity
  have hab : t / 2 ≤ 2 * t := by linarith
  obtain ⟨M, hM, h⟩ := freeHeat_majorant hl ha hab (R := ‖x‖)
  have ht' : t ∈ Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo
    (convex_Ioo (t / 2) (2 * t)).isPreconnected
    (fun β s hs => freeHeat_hasDerivAt (ha.trans hs.1) (x - β))
    (fun β s hs => (h β s x hs.1.le hs.2.le le_rfl).2.2)
    ht' (freeHeat_summable hl ht x) ht'

/-- Reindex by a nearest lattice point. Coordinate rounding supplies the
nonnegative lower bound for the squared-length gap of any lift. -/
private theorem freeHeat_center {l : ℝ≥0∞} (ha : 1 ≤ l.toReal) (x : Plane) :
    ∃ e : (Fin 2 → ℤ) ≃ lattice l, torusNorm l x = ‖x - (e 0 : Plane)‖ ∧
      ∀ m : Fin 2 → ℤ,
      (torusNorm l x) ^ 2 + ∑ i, ((m i : ℝ) ^ 2 - |(m i : ℝ)|) ≤ ‖x - (e m : Plane)‖ ^ 2 := by
  let a := l.toReal
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let k : Fin 2 → ℤ := fun i => ⌊x i / a + 1 / 2⌋
  let e := (Equiv.addRight k).trans (freeLatticeEquiv l ha₀.ne')
  let u := x - (e 0 : Plane)
  have he (m : Fin 2 → ℤ) (i : Fin 2) :
      (x - (e m : Plane)) i = u i - a * (m i : ℝ) := by
    change x i - a * (((m + k) i : ℤ) : ℝ) =
      x i - a * (((0 + k) i : ℤ) : ℝ) - a * (m i : ℝ)
    rw [zero_add]
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have hu (i : Fin 2) : |u i| ≤ a / 2 := by
    have h₀ : (k i : ℝ) ≤ x i / a + 1 / 2 := Int.floor_le _
    have h₁ : x i / a + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    change |x i - a * (((0 + k) i : ℤ) : ℝ)| ≤ _
    rw [zero_add, abs_le]
    constructor
    · have h := (le_div_iff₀ ha₀).mp (show (k i : ℝ) - 1 / 2 ≤ x i / a by linarith)
      linarith
    · have h := (div_le_iff₀ ha₀).mp (show x i / a ≤ (k i : ℝ) + 1 / 2 by linarith)
      linarith
  have hcoord (m : Fin 2 → ℤ) (i : Fin 2) :
      (u i) ^ 2 + ((m i : ℝ) ^ 2 - |(m i : ℝ)|) ≤ ((x - (e m : Plane)) i) ^ 2 := by
    rw [he m i]
    have hm : 0 ≤ (m i : ℝ) ^ 2 - |(m i : ℝ)| := by
      by_cases hz : m i = 0
      · simp [hz]
      · have ho : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hz
        nlinarith only [mul_nonneg (abs_nonneg (m i : ℝ)) (sub_nonneg.mpr ho), sq_abs (m i : ℝ)]
    have hh : u i * (m i : ℝ) ≤ a / 2 * |(m i : ℝ)| := by
      calc
        _ ≤ |u i * (m i : ℝ)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; gcongr; exact hu i
    have h₁ := mul_le_mul_of_nonneg_left hh ha₀.le
    have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ a ^ 2 by nlinarith only [ha, sq_nonneg (a - 1)]) hm
    nlinarith only [h₁, h₂]
  have hgap (m : Fin 2 → ℤ) :
      ‖u‖ ^ 2 + ∑ i, ((m i : ℝ) ^ 2 - |(m i : ℝ)|) ≤ ‖x - (e m : Plane)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hcoord m i
  have hdist : torusNorm l x = ‖u‖ := by
    refine le_antisymm ((Metric.infDist_le_dist_of_mem (e 0).property).trans_eq
      (dist_eq_norm _ _)) ((Metric.le_infDist ⟨0, zero_mem_lattice l⟩).mpr ?_)
    intro β hβ
    obtain ⟨m, hm⟩ := e.surjective ⟨β, hβ⟩
    rw [dist_eq_norm, ← show (e m : Plane) = β from congrArg Subtype.val hm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine (le_add_of_nonneg_right ?_).trans (hgap m)
    apply Finset.sum_nonneg
    intro i _
    by_cases hz : m i = 0
    · simp [hz]
    · have ho : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      nlinarith only [mul_nonneg (abs_nonneg (m i : ℝ)) (sub_nonneg.mpr ho), sq_abs (m i : ℝ)]
  refine ⟨e, hdist, fun m => ?_⟩
  rw [hdist]
  exact hgap m

private theorem freeGaussianIntSum_le {b : ℝ} (hb : 0 < b) :
    (∑' k : ℤ, Real.exp (-b * (k : ℝ) ^ 2)) ≤ 1 + Real.sqrt (Real.pi / b) := by
  let f : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2)
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hb.le))
  have h := hanti.tsum_add_one_le_integral (integrable_exp_neg_mul_sq hb).integrableOn
    (fun _ _ => (Real.exp_pos _).le)
  have heven : Function.Even (fun k : ℤ => f k) := by intro k; simp [f]
  change (∑' k : ℤ, f k) ≤ _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (KPZ.summable_int_gaussian hb)]
  change f (0 : ℤ) + 2 • (∑' n : ℕ+, f (n : ℕ)) ≤ _
  have hp := tsum_pnat_eq_tsum_succ (f := fun k : ℕ => f k)
  simp only [hp, two_nsmul]
  have hi : (∫ x in Ioi 0, f x) = Real.sqrt (Real.pi / b) / 2 := integral_gaussian_Ioi b
  rw [hi] at h
  have hz : f (0 : ℤ) = 1 := by simp [f]
  rw [hz]
  push_cast at h ⊢
  linarith only [h]

private theorem freeGaussianIndexSum_le {t : ℝ} (ht : 1 ≤ t) :
    let g := fun m : Fin 2 → ℤ => Real.exp (-(8 * t)⁻¹ * ∑ i, (m i : ℝ) ^ 2)
    Summable g ∧ (∑' m, g m) ≤ (2 + 16 * Real.pi) * t := by
  let b := (8 * t)⁻¹
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hb : 0 < b := by dsimp only [b]; positivity
  let f : ℤ → ℝ := fun k => Real.exp (-b * (k : ℝ) ^ 2)
  have hf : Summable f := KPZ.summable_int_gaussian hb
  intro g
  have hg (m : Fin 2 → ℤ) : g m = f (m 0) * f (m 1) := by
    dsimp only [g, f, b]
    rw [Fin.sum_univ_two, ← Real.exp_add, mul_add]
  refine ⟨((finTwoArrowEquiv ℤ).summable_iff.mpr
    (summable_mul_of_summable_norm hf.norm hf.norm)).congr (fun m => (hg m).symm), ?_⟩
  simp_rw [hg]
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  change (∑' z : ℤ × ℤ, f z.1 * f z.2) ≤ _
  rw [← tsum_mul_tsum_of_summable_norm hf.norm hf.norm, ← sq]
  have hsum : 0 ≤ ∑' k, f k := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hs : Real.sqrt (Real.pi / b) ^ 2 = 8 * Real.pi * t := by
    rw [Real.sq_sqrt (by positivity)]
    dsimp only [b]
    rw [div_inv_eq_mul]
    ring
  calc
    _ ≤ (1 + Real.sqrt (Real.pi / b)) ^ 2 :=
      pow_le_pow_left₀ hsum (freeGaussianIntSum_le hb) 2
    _ ≤ _ := by
      nlinarith only [hs, ht, sq_nonneg (Real.sqrt (Real.pi / b) - 1)]

private noncomputable def freeHeatMomentConstant : ℝ :=
  4 * Real.exp (1 / 2) * (2 + 16 * Real.pi)

/-- Bound the second moment after subtracting the squared shortest-lift length.
The excess is absorbed by half the Gaussian exponent. The resulting lattice
sum grows at most linearly in time, which cancels one inverse time factor. -/
private theorem freeHeat_secondMoment {l : ℝ≥0∞} (ha : 1 ≤ l.toReal)
    {t : ℝ} (ht : 1 ≤ t) (x : Plane) :
    let p := periodize l (heatKernel t) x
    let P := fun β : lattice l => heatKernel t (x - β)
    Summable (fun β : lattice l => P β * (‖x - β‖ / t) ^ 2) ∧
      (∑' β : lattice l, P β * (‖x - β‖ / t) ^ 2) ≤
        ((torusNorm l x) ^ 2 + freeHeatMomentConstant) * p := by
  have ha₀ : 0 < l.toReal := zero_lt_one.trans_le ha
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  intro p P
  let d := torusNorm l x
  let D := fun β : lattice l => ‖x - β‖ ^ 2 - d ^ 2
  obtain ⟨e, hd, he⟩ := freeHeat_center ha x
  have hD (β : lattice l) : 0 ≤ D β := by
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      ((Metric.infDist_le_dist_of_mem β.property).trans_eq (dist_eq_norm _ _)) 2
  have hP (β : lattice l) : 0 ≤ P β := by dsimp only [P, heatKernel]; positivity
  have hsumP : Summable P := freeHeat_summable ha₀.ne' ht₀ x
  let g := fun m : Fin 2 → ℤ => Real.exp (-(8 * t)⁻¹ * ∑ i, (m i : ℝ) ^ 2)
  have hg := freeGaussianIndexSum_le ht
  have hshort : P (e 0) ≤ p := hsumP.le_tsum (e 0) fun β _ => hP β
  let c := (4 / t) * Real.exp (1 / 2) * P (e 0)
  have hterm (m : Fin 2 → ℤ) : P (e m) * (D (e m) / t ^ 2) ≤ c * g m := by
    have hgap : (∑ i : Fin 2, (m i : ℝ) ^ 2) / 2 - 2 ≤ D (e m) := by
      have hh := he m
      dsimp only [D, d]
      rw [Fin.sum_univ_two] at hh ⊢
      nlinarith only [hh, sq_abs (m 0 : ℝ), sq_abs (m 1 : ℝ),
        sq_nonneg (|(m 0 : ℝ)| - 1), sq_nonneg (|(m 1 : ℝ)| - 1)]
    have hweight : P (e m) = P (e 0) * Real.exp (-D (e m) / (2 * t)) := by
      dsimp only [P, heatKernel]
      rw [← hd, mul_assoc ((2 * Real.pi * t)⁻¹), ← Real.exp_add]
      congr 2
      dsimp only [D, d]
      ring
    let v := D (e m) / (4 * t)
    have hv : 0 ≤ v := by dsimp only [v]; positivity [hD (e m)]
    have hvexp : v * Real.exp (-v) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp v))
        (Real.exp_pos (-v)).le
      simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using h
    have hbnd : Real.exp (-v) ≤ Real.exp (1 / 2) * g m := by
      rw [show g m = Real.exp (-(8 * t)⁻¹ * ∑ i, (m i : ℝ) ^ 2) from rfl, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change -(D (e m) / (4 * t)) ≤ _
      field_simp
      nlinarith only [hgap, ht]
    calc
      _ = ((4 / t) * P (e 0)) * (v * Real.exp (-v)) * Real.exp (-v) := by
        rw [hweight, show -D (e m) / (2 * t) = -v + -v by dsimp only [v]; ring,
          Real.exp_add]
        dsimp only [v]
        ring
      _ ≤ ((4 / t) * P (e 0)) * 1 * (Real.exp (1 / 2) * g m) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hvexp (mul_nonneg (by positivity) (hP _)))
          hbnd (Real.exp_pos _).le (by
            rw [mul_one]
            exact mul_nonneg (by positivity) (hP _))
      _ = c * g m := by dsimp only [c]; ring
  have hsumD : Summable (fun β : lattice l => P β * (D β / t ^ 2)) :=
    e.summable_iff.mp (Summable.of_nonneg_of_le
      (fun m => mul_nonneg (hP _) (div_nonneg (hD _) (sq_nonneg t)))
      hterm (hg.1.mul_left c))
  have hgapSum : (∑' β : lattice l, P β * (D β / t ^ 2)) ≤ freeHeatMomentConstant * p := by
    rw [← e.tsum_eq (fun β : lattice l => P β * (D β / t ^ 2))]
    calc
      _ ≤ ∑' m, c * g m := (e.summable_iff.mpr hsumD).tsum_le_tsum hterm (hg.1.mul_left c)
      _ ≤ c * ((2 + 16 * Real.pi) * t) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hg.2 (by dsimp only [c]; positivity [hP (e 0)])
      _ = freeHeatMomentConstant * P (e 0) := by
        dsimp only [c, freeHeatMomentConstant]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hshort (by unfold freeHeatMomentConstant; positivity)
  have hsplit (β : lattice l) :
      P β * (‖x - β‖ / t) ^ 2 = P β * (d ^ 2 / t ^ 2) + P β * (D β / t ^ 2) := by
    dsimp only [D]
    ring
  simp_rw [hsplit]
  refine ⟨(hsumP.mul_right _).add hsumD, ?_⟩
  rw [(hsumP.mul_right _).tsum_add hsumD, tsum_mul_right]
  change p * (d ^ 2 / t ^ 2) + _ ≤ (d ^ 2 + freeHeatMomentConstant) * p
  have hp : 0 ≤ p := (freeHeat_periodized_pos ha₀.ne' ht₀ x).le
  have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hdiv : d ^ 2 / t ^ 2 ≤ d ^ 2 := div_le_self (sq_nonneg _) ht₂
  linarith only [mul_le_mul_of_nonneg_left hdiv hp, hgapSum]

public noncomputable def freeHeatBound : ℝ := 2 + freeHeatMomentConstant

public theorem freeHeatBound_pos : 0 < freeHeatBound := by
  unfold freeHeatBound freeHeatMomentConstant
  positivity

public theorem freeHeat_firstMoment {l : ℝ≥0∞} (ha : 1 ≤ l.toReal)
    {t : ℝ} (ht : 1 ≤ t) (x : Plane) :
    let P := fun β : lattice l => heatKernel t (x - β)
    Summable (fun β : lattice l => P β * (‖x - β‖ / t)) ∧
      (∑' β : lattice l, P β * (‖x - β‖ / t)) ≤
        freeHeatBound * (1 + torusNorm l x) * periodize l (heatKernel t) x := by
  intro P
  have ht₀ := zero_lt_one.trans_le ht
  have ha₀ := zero_lt_one.trans_le ha
  have hp (β : lattice l) : 0 ≤ P β := by dsimp only [P, heatKernel]; positivity
  let d := torusNorm l x
  let B := 1 + d
  let u := fun β : lattice l => ‖x - (β : Plane)‖ / t
  have hd : 0 ≤ d := Metric.infDist_nonneg
  have hB : 0 < B := by dsimp only [B]; positivity
  have hP : Summable P := freeHeat_summable ha₀.ne' ht₀ x
  have h₂ := freeHeat_secondMoment ha ht x
  have hmajor : Summable (fun β : lattice l => P β * B + (P β * (u β) ^ 2) / B) :=
    (hP.mul_right B).add (h₂.1.div_const B)
  have hu (β : lattice l) : P β * u β ≤ P β * B + (P β * (u β) ^ 2) / B := by
    have huB : u β ≤ B + (u β) ^ 2 / B := by
      have hh : (u β) ^ 2 / B * B = (u β) ^ 2 := div_mul_cancel₀ _ hB.ne'
      apply le_of_sub_nonpos
      by_contra! h
      have hm := mul_pos hB h
      nlinarith only [hm, hh, sq_nonneg (u β - B), sq_nonneg B]
    have h := mul_le_mul_of_nonneg_left huB (hp β)
    convert h using 1
    ring
  have hsum : Summable (fun β : lattice l => P β * u β) :=
    Summable.of_nonneg_of_le (fun β => mul_nonneg (hp β) (by dsimp only [u]; positivity)) hu hmajor
  refine ⟨hsum, (hsum.tsum_le_tsum hu hmajor).trans ?_⟩
  rw [(hP.mul_right B).tsum_add (h₂.1.div_const B), tsum_mul_right, tsum_div_const]
  let p := periodize l (heatKernel t) x
  change p * B + (∑' β : lattice l, P β * (u β) ^ 2) / B ≤ freeHeatBound * B * p
  have hconst : 0 ≤ freeHeatMomentConstant := by unfold freeHeatMomentConstant; positivity
  have hcoef : d ^ 2 + freeHeatMomentConstant ≤ (1 + freeHeatMomentConstant) * B ^ 2 := by
    have hh : 1 ≤ B ^ 2 := one_le_pow₀ (by dsimp only [B]; linarith)
    dsimp only [B] at ⊢
    change 1 ≤ (1 + d) ^ 2 at hh
    nlinarith only [hd, mul_le_mul_of_nonneg_left hh hconst]
  have hp₀ : 0 ≤ p := (freeHeat_periodized_pos ha₀.ne' ht₀ x).le
  calc
    _ ≤ p * B + (((1 + freeHeatMomentConstant) * B ^ 2) * p) / B := by
      exact add_le_add_right (div_le_div_of_nonneg_right
        (h₂.2.trans (mul_le_mul_of_nonneg_right hcoef hp₀)) hB.le) _
    _ = _ := by unfold freeHeatBound; field_simp; ring

public theorem freeHeat_logBounds {l : ℝ≥0∞} (ha : 1 ≤ l.toReal)
    {t : ℝ} (ht : 1 ≤ t) (x : Plane) :
    let p := fun s => periodize l (heatKernel s)
    DifferentiableAt ℝ (fun s => Real.log (p s x)) t ∧
    ‖fderiv ℝ (fun y => Real.log (p t y)) x‖ ≤ freeHeatBound * (1 + torusNorm l x) ∧
    |deriv (fun s => Real.log (p s x)) t| ≤ freeHeatBound * (1 + torusNorm l x ^ 2) := by
  intro p
  have ht₀ := zero_lt_one.trans_le ht
  have ha₀ := zero_lt_one.trans_le ha
  have hp := freeHeat_periodized_pos ha₀.ne' ht₀ x
  have hsp := (freeHeat_periodized_spatial ha₀.ne' ht₀).2 x
  have hti := freeHeat_periodized_time ha₀.ne' ht₀ x
  have h₁ := freeHeat_firstMoment ha ht x
  have h₂ := freeHeat_secondMoment ha ht x
  refine ⟨(hti.log hp.ne').differentiableAt, ?_, ?_⟩
  · rw [(hsp.log hp.ne').fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    have he (β : lattice l) := freeHeatSpaceDeriv_norm ht₀ (x - β)
    have hs : Summable (fun β : lattice l => ‖freeHeatSpaceDeriv t (x - β)‖) := by
      simpa only [he] using h₁.1
    have hn := norm_tsum_le_tsum_norm hs
    simp_rw [he] at hn
    calc
      _ ≤ (p t x)⁻¹ * (freeHeatBound * (1 + torusNorm l x) * p t x) :=
        mul_le_mul_of_nonneg_left (hn.trans h₁.2) (inv_nonneg.mpr hp.le)
      _ = _ := by
        have hp' : p t x ≠ 0 := hp.ne'
        field_simp
  · rw [(hti.log hp.ne').deriv]
    let P := fun β : lattice l => heatKernel t (x - β)
    let u := fun β : lattice l => ‖x - (β : Plane)‖ / t
    have hP : Summable P := freeHeat_summable ha₀.ne' ht₀ x
    have hmajor : Summable (fun β : lattice l => P β * (u β) ^ 2 / 2 + P β) :=
      (h₂.1.div_const 2).add hP
    have hterm (β : lattice l) :
        ‖freeHeatTimeDeriv t (x - β)‖ ≤ P β * (u β) ^ 2 / 2 + P β := by
      have hPβ : 0 ≤ P β := by dsimp only [P, heatKernel]; positivity
      have huβ : 0 ≤ (u β) ^ 2 / 2 := by positivity
      have ht₁ := inv_le_one_of_one_le₀ ht
      have h : |(u β) ^ 2 / 2 - t⁻¹| ≤ (u β) ^ 2 / 2 + 1 := by
        have h := abs_sub ((u β) ^ 2 / 2) t⁻¹
        rw [abs_of_nonneg huβ, abs_of_nonneg (inv_nonneg.mpr ht₀.le)] at h
        linarith
      have he : ‖x - (β : Plane)‖ ^ 2 / (2 * t ^ 2) = (u β) ^ 2 / 2 := by
        dsimp only [u]
        ring
      rw [freeHeatTimeDeriv, he, norm_mul, Real.norm_eq_abs, abs_of_nonneg hPβ, Real.norm_eq_abs]
      calc
        _ ≤ P β * ((u β) ^ 2 / 2 + 1) := mul_le_mul_of_nonneg_left h hPβ
        _ = _ := by ring
    have hs := Summable.of_nonneg_of_le (fun β : lattice l => norm_nonneg _) hterm hmajor
    have hn := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hmajor)
    rw [(h₂.1.div_const 2).tsum_add hP, tsum_div_const] at hn
    have hcoef : (torusNorm l x ^ 2 + freeHeatMomentConstant) / 2 + 1 ≤
        freeHeatBound * (1 + torusNorm l x ^ 2) := by
      have hc : 0 ≤ freeHeatMomentConstant := by unfold freeHeatMomentConstant; positivity
      unfold freeHeatBound
      nlinarith only [hc, sq_nonneg (torusNorm l x),
        mul_nonneg hc (sq_nonneg (torusNorm l x))]
    rw [abs_div, abs_of_nonneg hp.le, ← Real.norm_eq_abs, div_le_iff₀ hp]
    calc
      _ ≤ ((torusNorm l x ^ 2 + freeHeatMomentConstant) * p t x) / 2 + p t x := by
        exact hn.trans (add_le_add_left (div_le_div_of_nonneg_right h₂.2 (by norm_num)) _)
      _ = ((torusNorm l x ^ 2 + freeHeatMomentConstant) / 2 + 1) * p t x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hp.le

end KPZ
