module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison for the linear inequality of the backward path

For the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3215–3241). A function `e ≥ 0` with `e_r ≤ d_r + ∫_r^b L_u e_u du` is bounded by every `Ψ` with `d_r + ∫_r^b L_u Ψ_u du ≤ Ψ_r` (`le_of_supersolution`). The kernel has the
row sums `∑_y L_u(x,y) e^{c|x-y|/u} ≤ β/u` (`IsRate`), so `L_u w ≤ (β/u) w` for every weight `w` that varies slowly at the length `u` (`Slow`). The two supersolutions are `(b/u)^β v`, for a weight `v` that varies slowly at the
length `b`, and `u^{-γ} (1 + c|z-z₀|/u)` with `γ > β`. In place of the recursion of the paper for the norms in `L^p` the second one bounds every path.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

/-- The weight `w ≥ 0` varies slowly at the length `u`: `w(z') ≤ e^{c|z-z'|/u} w(z)`. -/
structure Slow (c u : ℝ) (w : Space → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  le : ∀ z z', w z' ≤ Real.exp (c * ‖z - z'‖ / u) * w z

/-- The kernels `L_u` have the rate `β/u`, with the exponential weight at the length `u`. The points of `Y` have the positions `η`. -/
@[expose] def IsRate {X Y : Type} (pos : X → Space) (η : Y → Space) (c β a b : ℝ) (L : ℝ → X → Y → ℝ≥0∞) : Prop :=
  ∀ u ∈ Icc a b, ∀ x, ∑' y, L u x y * ENNReal.ofReal (Real.exp (c * ‖pos x - η y‖ / u)) ≤ ENNReal.ofReal (β / u)

theorem Slow.mono {c u u' : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hu' : u ≤ u') {w : Space → ℝ} (h : Slow c u' w) : Slow c u w := by
  refine ⟨h.nonneg, fun z z' => (h.le z z').trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (h.nonneg z))⟩
  exact div_le_div_of_nonneg_left (by positivity) hu hu'

theorem Slow.const_mul {c u : ℝ} {w : Space → ℝ} (h : Slow c u w) {A : ℝ} (hA : 0 ≤ A) : Slow c u fun z => A * w z :=
  ⟨fun z => mul_nonneg hA (h.nonneg z), fun z z' => (mul_le_mul_of_nonneg_left (h.le z z') hA).trans_eq (by ring)⟩

/-- The weight `1 + c|z-z₀|/u`. -/
theorem slow_one_add {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (z₀ : Space) : Slow c u fun z => 1 + c * ‖z - z₀‖ / u := by
  refine ⟨fun z => by positivity, fun z z' => ?_⟩
  have h1 : ‖z' - z₀‖ ≤ ‖z - z₀‖ + ‖z - z'‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub z' z z₀
    rw [norm_sub_rev z' z] at this
    linarith
  have h2 : c * ‖z' - z₀‖ / u ≤ c * ‖z - z₀‖ / u + c * ‖z - z'‖ / u := by
    rw [← add_div, ← mul_add]
    gcongr
  have h3 := Real.add_one_le_exp (c * ‖z - z'‖ / u)
  have h4 : 0 ≤ c * ‖z - z₀‖ / u := by positivity
  have h5 : 0 ≤ c * ‖z - z'‖ / u := by positivity
  calc _ ≤ (c * ‖z - z'‖ / u + 1) * (1 + c * ‖z - z₀‖ / u) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)

/-- The weight `e^{-c|z/u-a|}`. -/
theorem slow_exp {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (a : Space) : Slow c u fun z => Real.exp (-(c * ‖u⁻¹ • z - a‖)) := by
  refine ⟨fun z => (Real.exp_pos _).le, fun z z' => ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := norm_sub_le_norm_sub_add_norm_sub (u⁻¹ • z) (u⁻¹ • z') a
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.le)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  have h3 : c * ‖z - z'‖ / u = c * (u⁻¹ * ‖z - z'‖) := by ring
  rw [h3]
  linarith

section Rate

variable {X Y : Type} {pos : X → Space} {η : Y → Space} {c β a b : ℝ} {L : ℝ → X → Y → ℝ≥0∞}

theorem IsRate.tsum_le (hL : IsRate pos η c β a b L) {u : ℝ} (hu : u ∈ Icc a b) {w : Space → ℝ} (hw : Slow c u w) (x : X) :
    ∑' y, L u x y * ENNReal.ofReal (w (η y)) ≤ ENNReal.ofReal (β / u * w (pos x)) := by
  calc _ ≤ ∑' y, L u x y * ENNReal.ofReal (Real.exp (c * ‖pos x - η y‖ / u)) * ENNReal.ofReal (w (pos x)) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact hw.le _ _
    _ ≤ ENNReal.ofReal (β / u) * ENNReal.ofReal (w (pos x)) := by
        rw [ENNReal.tsum_mul_right]
        gcongr
        exact hL u hu x
    _ = _ := (ENNReal.ofReal_mul' (hw.nonneg _)).symm

end Rate

/-! ### Integrals of powers -/

theorem lintegral_rpow {σ C r b : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hr : 0 < r) (hrb : r ≤ b) :
    ∫⁻ u in Ioc r b, ENNReal.ofReal (C / u * u ^ (-σ)) = ENNReal.ofReal (C / σ * (r ^ (-σ) - b ^ (-σ))) := by
  have hpos : ∀ u ∈ uIcc r b, 0 < u := fun u hu => by rw [uIcc_of_le hrb] at hu; exact hr.trans_le hu.1
  have hc : ContinuousOn (fun u : ℝ => C / u * u ^ (-σ)) (Icc r b) := by
    refine (continuousOn_const.div continuousOn_id fun u hu => (hr.trans_le hu.1).ne').mul (continuousOn_id.rpow_const fun u hu => Or.inl (hr.trans_le hu.1).ne')
  have hi : IntegrableOn (fun u : ℝ => C / u * u ^ (-σ)) (Ioc r b) := (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => ?_)), ← intervalIntegral.integral_of_le hrb]
  · congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(C / σ) * u ^ (-σ)) (fun u hu => ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrb).2 hi)]
    · ring
    · have h0 := hpos u hu
      refine ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl h0.ne')).const_mul (-(C / σ))).congr_deriv ?_
      rw [Real.rpow_sub_one h0.ne']
      field_simp
  · have h0 := hr.trans hu.1
    change 0 ≤ C / u * u ^ (-σ)
    positivity

/-- The first supersolution: `∫_r^b (C/u) (b/u)^β v du = (C/β) ((b/r)^β - 1) v`. -/
theorem lintegral_first {β C r b v : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hr : 0 < r) (hrb : r ≤ b) (hv : 0 ≤ v) :
    ∫⁻ u in Ioc r b, ENNReal.ofReal (C / u * ((b / u) ^ β * v)) = ENNReal.ofReal (C / β * (((b / r) ^ β - 1) * v)) := by
  have hb := hr.trans_le hrb
  have e : ∀ u : ℝ, 0 < u → (b / u) ^ β = b ^ β * u ^ (-β) := fun u hu => by rw [Real.div_rpow hb.le hu.le, Real.rpow_neg hu.le, div_eq_mul_inv]
  rw [setLIntegral_congr_fun (g := fun u => ENNReal.ofReal (C * b ^ β * v / u * u ^ (-β))) measurableSet_Ioc fun u hu => ?_, lintegral_rpow hβ (by positivity) hr hrb]
  · congr 1
    have h1 : b ^ β * b ^ (-β) = 1 := by rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
    rw [e r hr]
    calc _ = C / β * ((b ^ β * r ^ (-β) - b ^ β * b ^ (-β)) * v) := by ring
      _ = _ := by rw [h1]
  · beta_reduce
    rw [e u (hr.trans hu.1)]
    congr 1
    ring

/-- The second supersolution: `∫_r^b (C/u) u^{-γ} (1 + s/u) du ≤ (C/γ) r^{-γ} (1 + s/r)`. -/
theorem lintegral_second {γ C r b s : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hr : 0 < r) (hrb : r ≤ b) (hs : 0 ≤ s) :
    ∫⁻ u in Ioc r b, ENNReal.ofReal (C / u * (u ^ (-γ) * (1 + s / u))) ≤ ENNReal.ofReal (C / γ * (r ^ (-γ) * (1 + s / r))) := by
  have hb := hr.trans_le hrb
  have h1 : 0 ≤ 1 + s / r := by positivity
  calc _ ≤ ∫⁻ u in Ioc r b, ENNReal.ofReal (C * (1 + s / r) / u * u ^ (-γ)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
        have hu0 := hr.trans hu.1
        have h2 : s / u ≤ s / r := div_le_div_of_nonneg_left hs hr hu.1.le
        calc _ ≤ C / u * (u ^ (-γ) * (1 + s / r)) := by gcongr
          _ = _ := by ring
    _ = _ := lintegral_rpow hγ (by positivity) hr hrb
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : 0 ≤ C * (1 + s / r) / γ := by positivity
        calc _ ≤ C * (1 + s / r) / γ * r ^ (-γ) := mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hb.le (-γ)]) h2
          _ = _ := by ring

/-! ### The comparison -/

theorem tsum_split {Y : Type} (f A B : Y → ℝ≥0∞) (D : ℝ≥0∞) : ∑' y, f y * (A y + D * B y) = ∑' y, f y * A y + D * ∑' y, f y * B y := by
  simp only [mul_add, ENNReal.tsum_add, mul_left_comm _ D, ENNReal.tsum_mul_left]

section Compare

variable {X Y : Type} {pos : X → Space} {ρ : Y → X} {c β a b : ℝ} {L : ℝ → X → Y → ℝ≥0∞}

/-- **Comparison.** No measurability of `e` and `Ψ` is needed. -/
theorem le_of_supersolution (hL : IsRate pos (fun y => pos (ρ y)) c β a b L) (hc : 0 < c) (hβ : 0 < β) (ha : 0 < a) {e d Ψ : ℝ → X → ℝ≥0∞} {C : ℝ}
    (hb : ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal (C * (1 + ‖pos x‖)))
    (he : ∀ r ∈ Icc a b, ∀ x, e r x ≤ d r x + ∫⁻ u in Ioc r b, ∑' y, L u x y * e u (ρ y))
    (hΨ : ∀ r ∈ Icc a b, ∀ x, d r x + ∫⁻ u in Ioc r b, ∑' y, L u x y * Ψ u (ρ y) ≤ Ψ r x) :
    ∀ r ∈ Icc a b, ∀ x, e r x ≤ Ψ r x := by
  intro r₀ hr₀ x₀
  have hb0 : 0 < b := ha.trans_le (hr₀.1.trans hr₀.2)
  let w : Space → ℝ := fun z => 1 + c * ‖z - 0‖ / b
  have hw : Slow c b w := slow_one_add hc.le hb0 0
  set A := |C| * (1 + b / c) with hA
  have hA0 : 0 ≤ A := by positivity
  let E : ℕ → ℝ → Space → ℝ := fun n u z => A * (1 / 2) ^ n * ((b / u) ^ (2 * β) * w z)
  have hE0 (n : ℕ) {u : ℝ} (hu : u ∈ Icc a b) (z : Space) : 0 ≤ E n u z := by
    have := ha.trans_le hu.1
    have := hw.nonneg z
    positivity
  have hEs (n : ℕ) : ∀ u ∈ Icc a b, Slow c u (E n u) := by
    intro u hu
    have hu0 := ha.trans_le hu.1
    exact ((hw.mono hc.le hu0 hu.2).const_mul (by positivity)).const_mul (by positivity)
  have key (n : ℕ) : ∀ r ∈ Icc a b, ∀ x, e r x ≤ Ψ r x + ENNReal.ofReal (E n r (pos x)) := by
    induction n with
    | zero =>
      intro r hr x
      refine (hb r hr x).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self)
      have hr0 := ha.trans_le hr.1
      have h1 : (1 : ℝ) ≤ (b / r) ^ (2 * β) := Real.one_le_rpow ((one_le_div hr0).2 hr.2) (by positivity)
      have h2 : 1 + ‖pos x‖ ≤ (1 + b / c) * w (pos x) := by
        simp only [w, sub_zero]
        have e1 : (1 + b / c) * (1 + c * ‖pos x‖ / b) = 1 + ‖pos x‖ + (b / c + c * ‖pos x‖ / b) := by field_simp; ring
        rw [e1]
        have : 0 ≤ b / c + c * ‖pos x‖ / b := by positivity
        linarith
      simp only [E, pow_zero, mul_one]
      calc _ ≤ |C| * ((1 + b / c) * w (pos x)) := mul_le_mul (le_abs_self C) h2 (by positivity) (abs_nonneg C)
        _ = A * (1 * w (pos x)) := by rw [hA]; ring
        _ ≤ _ := by
          have := hw.nonneg (pos x)
          gcongr
    | succ n ih =>
      intro r hr x
      have hr0 := ha.trans_le hr.1
      have hg : Measurable fun u : ℝ => ENNReal.ofReal (β / u * E n u (pos x)) := by fun_prop
      have h1 : ∫⁻ u in Ioc r b, ∑' y, L u x y * e u (ρ y) ≤ (∫⁻ u in Ioc r b, ∑' y, L u x y * Ψ u (ρ y)) + ∫⁻ u in Ioc r b, ENNReal.ofReal (β / u * E n u (pos x)) := by
        rw [← lintegral_add_right _ hg]
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        have hu' : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
        refine le_trans ?_ (add_le_add le_rfl (hL.tsum_le hu' (hEs n u hu') x))
        rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [← mul_add]
        gcongr
        exact ih u hu' _
      have h2 : ∫⁻ u in Ioc r b, ENNReal.ofReal (β / u * E n u (pos x)) ≤ ENNReal.ofReal (E (n + 1) r (pos x)) := by
        have hw0 := hw.nonneg (pos x)
        have e1 : (fun u : ℝ => ENNReal.ofReal (β / u * E n u (pos x))) = fun u => ENNReal.ofReal (β / u * ((b / u) ^ (2 * β) * (A * (1 / 2) ^ n * w (pos x)))) := by
          funext u
          congr 1
          simp only [E]
          ring
        rw [e1, lintegral_first (by positivity) hβ.le hr0 hr.2 (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 0 ≤ A * (1 / 2) ^ n * w (pos x) := by positivity
        have e2 : E (n + 1) r (pos x) = β / (2 * β) * ((b / r) ^ (2 * β) * (A * (1 / 2) ^ n * w (pos x))) := by
          simp only [E]
          field_simp
          ring
        rw [e2]
        have h4 : (0 : ℝ) ≤ β / (2 * β) := by positivity
        gcongr
        linarith
      calc _ ≤ _ := he r hr x
        _ ≤ d r x + ((∫⁻ u in Ioc r b, ∑' y, L u x y * Ψ u (ρ y)) + ENNReal.ofReal (E (n + 1) r (pos x))) := by
          gcongr
          exact h1.trans (add_le_add le_rfl h2)
        _ ≤ _ := by
          rw [← add_assoc]
          gcongr
          exact hΨ r hr x
  have hlim : Tendsto (fun n : ℕ => Ψ r₀ x₀ + ENNReal.ofReal (E n r₀ (pos x₀))) atTop (𝓝 (Ψ r₀ x₀ + ENNReal.ofReal 0)) := by
    refine Tendsto.const_add _ ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul A).mul_const ((b / r₀) ^ (2 * β) * w (pos x₀))
    simpa only [mul_zero, zero_mul] using h
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n r₀ hr₀ x₀

/-- The bound with both supersolutions. The number `D ∈ [0,∞]` is the size of the noise. -/
theorem le_of_two_terms (hL : IsRate pos (fun y => pos (ρ y)) c β a b L) (hc : 0 < c) (hβ : 0 < β) (ha : 0 < a) {γ : ℝ} (hγ : 4 * β ≤ 3 * γ) {e : ℝ → X → ℝ≥0∞} {C : ℝ}
    (hb : ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal (C * (1 + ‖pos x‖))) {v : Space → ℝ} (hv : Slow c b v) {D : ℝ≥0∞} {z₀ : Space}
    (he : ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal (v (pos x)) + D * ENNReal.ofReal (r ^ (-γ) * (1 + c * ‖pos x - z₀‖ / r)) + ∫⁻ u in Ioc r b, ∑' y, L u x y * e u (ρ y)) :
    ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal ((b / r) ^ β * v (pos x)) + 4 * D * ENNReal.ofReal (r ^ (-γ) * (1 + c * ‖pos x - z₀‖ / r)) := by
  have hγ0 : 0 < γ := by linarith
  refine le_of_supersolution hL hc hβ ha hb he fun r hr x => ?_
  have hr0 := ha.trans_le hr.1
  have hs1 : ∀ u ∈ Icc a b, Slow c u fun z => (b / u) ^ β * v z := fun u hu =>
    (hv.mono hc.le (ha.trans_le hu.1) hu.2).const_mul (Real.rpow_nonneg (div_nonneg ((ha.trans_le hu.1).le.trans hu.2) (ha.trans_le hu.1).le) _)
  have hs2 : ∀ u ∈ Icc a b, Slow c u fun z => u ^ (-γ) * (1 + c * ‖z - z₀‖ / u) := fun u hu =>
    (slow_one_add hc.le (ha.trans_le hu.1) z₀).const_mul (Real.rpow_nonneg (ha.trans_le hu.1).le _)
  have h1 : ∫⁻ u in Ioc r b, ∑' y, L u x y * (ENNReal.ofReal ((b / u) ^ β * v (pos (ρ y))) + 4 * D * ENNReal.ofReal (u ^ (-γ) * (1 + c * ‖pos (ρ y) - z₀‖ / u))) ≤
      ENNReal.ofReal (((b / r) ^ β - 1) * v (pos x)) + 4 * D * ENNReal.ofReal (3 / 4 * (r ^ (-γ) * (1 + c * ‖pos x - z₀‖ / r))) := by
    have hm1 : Measurable fun u : ℝ => ENNReal.ofReal (β / u * ((b / u) ^ β * v (pos x))) := by fun_prop
    have hm2 : Measurable fun u : ℝ => ENNReal.ofReal (β / u * (u ^ (-γ) * (1 + c * ‖pos x - z₀‖ / u))) := by fun_prop
    calc _ ≤ ∫⁻ u in Ioc r b, (ENNReal.ofReal (β / u * ((b / u) ^ β * v (pos x))) + 4 * D * ENNReal.ofReal (β / u * (u ^ (-γ) * (1 + c * ‖pos x - z₀‖ / u)))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
          have hu' : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
          rw [tsum_split]
          exact add_le_add (hL.tsum_le hu' (hs1 u hu') x) (mul_le_mul_right (hL.tsum_le hu' (hs2 u hu') x) _)
      _ = _ := by rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
      _ ≤ _ := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [lintegral_first hβ hβ.le hr0 hr.2 (hv.nonneg _), div_self hβ.ne', one_mul]
          · gcongr
            refine (lintegral_second hγ0 hβ.le hr0 hr.2 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
            have : β / γ ≤ 3 / 4 := by rw [div_le_iff₀ hγ0]; linarith
            gcongr
  have h2 : (1 : ℝ) ≤ (b / r) ^ β := Real.one_le_rpow ((one_le_div hr0).2 hr.2) hβ.le
  have h3 : 0 ≤ r ^ (-γ) * (1 + c * ‖pos x - z₀‖ / r) := by positivity
  refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
  have e1 : ENNReal.ofReal ((b / r) ^ β * v (pos x)) = ENNReal.ofReal (v (pos x)) + ENNReal.ofReal (((b / r) ^ β - 1) * v (pos x)) := by
    rw [← ENNReal.ofReal_add (hv.nonneg _) (mul_nonneg (by linarith) (hv.nonneg _))]
    congr 1
    ring
  have e2 : 4 * D * ENNReal.ofReal (3 / 4 * (r ^ (-γ) * (1 + c * ‖pos x - z₀‖ / r))) = 3 * D * ENNReal.ofReal (r ^ (-γ) * (1 + c * ‖pos x - z₀‖ / r)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    congr 1
    have : (4 : ℝ≥0∞) * ENNReal.ofReal (3 / 4) = 3 := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), show (OfNat.ofNat 4 : ℝ) * (3 / 4) = 3 by norm_num, ENNReal.ofReal_ofNat]
    rw [mul_right_comm, this]
  rw [e1, e2]
  ring

/-- An operator with the rate `C/u` applied to such a function. -/
theorem lintegral_two_terms {X' Y' : Type} {pos' : X' → Space} {η : Y' → Space} {L' : ℝ → X' → Y' → ℝ≥0∞} {C : ℝ} (hL : IsRate pos' η c C a b L') (hC : 0 ≤ C) (hc : 0 < c) (hβ : 0 < β) (ha : 0 < a) {γ : ℝ}
    (hγ : 0 < γ) {e : ℝ → Y' → ℝ≥0∞} {v : Space → ℝ} (hv : Slow c b v) {D : ℝ≥0∞} {z₀ : Space} {r : ℝ} (hr : r ∈ Icc a b)
    (he : ∀ u ∈ Icc r b, ∀ y, e u y ≤ ENNReal.ofReal ((b / u) ^ β * v (η y)) + D * ENNReal.ofReal (u ^ (-γ) * (1 + c * ‖η y - z₀‖ / u))) (x : X') :
    ∫⁻ u in Ioc r b, ∑' y, L' u x y * e u y ≤
      ENNReal.ofReal (C / β * ((b / r) ^ β * v (pos' x))) + D * ENNReal.ofReal (C / γ * (r ^ (-γ) * (1 + c * ‖pos' x - z₀‖ / r))) := by
  have hr0 := ha.trans_le hr.1
  have hs1 : ∀ u ∈ Icc a b, Slow c u fun z => (b / u) ^ β * v z := fun u hu =>
    (hv.mono hc.le (ha.trans_le hu.1) hu.2).const_mul (Real.rpow_nonneg (div_nonneg ((ha.trans_le hu.1).le.trans hu.2) (ha.trans_le hu.1).le) _)
  have hs2 : ∀ u ∈ Icc a b, Slow c u fun z => u ^ (-γ) * (1 + c * ‖z - z₀‖ / u) := fun u hu =>
    (slow_one_add hc.le (ha.trans_le hu.1) z₀).const_mul (Real.rpow_nonneg (ha.trans_le hu.1).le _)
  have hm1 : Measurable fun u : ℝ => ENNReal.ofReal (C / u * ((b / u) ^ β * v (pos' x))) := by fun_prop
  have hm2 : Measurable fun u : ℝ => ENNReal.ofReal (C / u * (u ^ (-γ) * (1 + c * ‖pos' x - z₀‖ / u))) := by fun_prop
  calc _ ≤ ∫⁻ u in Ioc r b, (ENNReal.ofReal (C / u * ((b / u) ^ β * v (pos' x))) + D * ENNReal.ofReal (C / u * (u ^ (-γ) * (1 + c * ‖pos' x - z₀‖ / u)))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        have hu' : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
        refine (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (he u ⟨hu.1.le, hu.2⟩ y) _).trans ?_
        rw [tsum_split]
        exact add_le_add (hL.tsum_le hu' (hs1 u hu') x) (mul_le_mul_right (hL.tsum_le hu' (hs2 u hu') x) _)
    _ = _ := by rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
    _ ≤ _ := by
        refine add_le_add ?_ (mul_le_mul_right (lintegral_second hγ hC hr0 hr.2 (by positivity)) _)
        rw [lintegral_first hβ hC hr0 hr.2 (hv.nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hv.nonneg (pos' x)
        have h4 : 0 ≤ C / β := by positivity
        gcongr
        linarith

end Compare

end Phi44Eps.Proofs.BackPath
