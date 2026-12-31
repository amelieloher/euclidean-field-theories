module

public import KPZ.Proofs.SHF.TheoremE.Increment
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Theorem E(a), Step 2: the fourth moments of the increments of the sampled path

Source: `paper-shf/sections/07-polymer.tex:52-56` (Step 2 of the proof of Theorem E(a)): the
Gaussian tails of `[ALstrong, Lemma 4.2]` give `E|Y_{u'} - Y_u|⁴ ≤ C A_v(T)² (u' - u)²`, the moment
bound of the criterion of Kolmogorov and Chentsov.

* `lintegral_pow_four_le`: a nonnegative function with the Gaussian tail
  `μ[w < g] ≤ C e^{-a w²}` has `∫ g⁴ dμ ≤ 2C/a²` (`∫₀^∞ 4 t³ e^{-a t²} dt = 2/a²`);
* `increment_moment`: `∫ |Y_t - Y_s|⁴ dμ ≤ (8C/c²) A² (t - s)²` for `0 ≤ s ≤ t ≤ T`, `t - s < T`,
  under `AffineTails μ T A C c`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace KPZ.SHF.TheoremEProof

/-- **The fourth moment from a Gaussian tail.** -/
public theorem lintegral_pow_four_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ w : ℝ, 0 < w → μ {x | w < g x} ≤ ENNReal.ofReal (C * exp (-a * w ^ 2))) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 4) ∂μ ≤ ENNReal.ofReal (2 * C / a ^ 2) := by
  have h4 : ∀ x, g x ^ 4 = g x ^ (4 : ℝ) := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  simp_rw [h4]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hg0)
    hg.aemeasurable (by norm_num : (0 : ℝ) < 4)]
  have hint : IntegrableOn (fun t : ℝ => t ^ (3 : ℝ) * exp (-a * t ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq ha (by norm_num)
  have hval : ∫ t in Ioi (0 : ℝ), t ^ (3 : ℝ) * exp (-a * t ^ 2) = 1 / (2 * a ^ 2) := by
    have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := a) two_pos
      (by norm_num) ha
    simp_rw [rpow_two] at this
    rw [this, show (-((3 : ℝ) + 1) / 2) = -((2 : ℕ) : ℝ) by norm_num,
      show ((3 : ℝ) + 1) / 2 = ((1 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial,
      rpow_neg ha.le, rpow_natCast]
    simp only [Nat.factorial_one, Nat.cast_one]
    ring
  calc ENNReal.ofReal 4 * ∫⁻ t in Ioi 0, μ {x | t < g x} * ENNReal.ofReal (t ^ ((4 : ℝ) - 1))
      ≤ ENNReal.ofReal 4 * ∫⁻ t in Ioi 0,
          ENNReal.ofReal (C * (t ^ (3 : ℝ) * exp (-a * t ^ 2))) := by
        gcongr ENNReal.ofReal 4 * ?_
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        rw [show (4 : ℝ) - 1 = 3 by norm_num, mul_comm (t ^ (3 : ℝ)), ← mul_assoc,
          ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact htail t ht
    _ = ENNReal.ofReal 4 * ENNReal.ofReal (C * (1 / (2 * a ^ 2))) := by
        rw [← hval, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul C)]
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have : (0 : ℝ) < t := ht
        positivity
    _ = ENNReal.ofReal (2 * C / a ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        field_simp
        ring

/-- `|v - w|⁴ ≤ 2 (|v₀ - w₀|⁴ + |v₁ - w₁|⁴)` in the plane. -/
theorem dist_pow_four_le (v w : Plane) :
    dist v w ^ 4 ≤ 2 * |w 0 - v 0| ^ 4 + 2 * |w 1 - v 1| ^ 4 := by
  have hd : dist v w ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
  have h0 : |w 0 - v 0| ^ 4 = ((v 0 - w 0) ^ 2) ^ 2 := by
    rw [abs_sub_comm, ← sq_abs (v 0 - w 0), ← pow_mul]
  have h1 : |w 1 - v 1| ^ 4 = ((v 1 - w 1) ^ 2) ^ 2 := by
    rw [abs_sub_comm, ← sq_abs (v 1 - w 1), ← pow_mul]
  rw [h0, h1, show dist v w ^ 4 = (dist v w ^ 2) ^ 2 by ring, hd]
  nlinarith [sq_nonneg ((v 0 - w 0) ^ 2 - (v 1 - w 1) ^ 2)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure (Ω × Path)} {T A C c : ℝ}

/-- **The fourth moment of an increment of the sampled path**:
`∫ |Y_t - Y_s|⁴ dμ ≤ (8C/c²) A² (t - s)²`. -/
public theorem increment_moment (hAff : AffineTails μ T A C c) (hT : 0 < T) (hA : 0 < A)
    (hC : 0 ≤ C) (hc : 0 < c) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hlt : t - s < T) :
    ∫⁻ p, edist (p.2 s) (p.2 t) ^ 4 ∂μ ≤
      ENNReal.ofReal (8 * C / c ^ 2 * A ^ 2 * (t - s) ^ 2) := by
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  set ℓ := t - s with hℓ
  have hℓ0 : 0 < ℓ := sub_pos.2 hst'
  set a := c / (ℓ * A) with ha
  have ha0 : 0 < a := div_pos hc (mul_pos hℓ0 hA)
  have hmeas : ∀ i : Fin 2, Measurable fun p : Ω × Path => |p.2 t i - p.2 s i| := by
    intro i
    have hcont : Continuous fun X : Path => |X t i - X s i| := by fun_prop
    exact hcont.measurable.comp measurable_snd
  have hi : ∀ i : Fin 2, ∫⁻ p, ENNReal.ofReal (|p.2 t i - p.2 s i| ^ 4) ∂μ ≤
      ENNReal.ofReal (2 * C / a ^ 2) := by
    intro i
    refine lintegral_pow_four_le (hmeas i) (fun _ => abs_nonneg _) hC ha0 fun w hw => ?_
    have := increment_tail hAff hT hA hC hc.le hs hst ht hlt le_rfl i hw.le
    rw [ha, neg_mul, div_mul_eq_mul_div, ← neg_div, ← neg_mul]
    exact this
  calc ∫⁻ p, edist (p.2 s) (p.2 t) ^ 4 ∂μ
      ≤ ∫⁻ p, (2 * ENNReal.ofReal (|p.2 t 0 - p.2 s 0| ^ 4) +
          2 * ENNReal.ofReal (|p.2 t 1 - p.2 s 1| ^ 4)) ∂μ := by
        refine lintegral_mono fun p => ?_
        rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
        refine (ENNReal.ofReal_le_ofReal (dist_pow_four_le _ _)).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = 2 * ∫⁻ p, ENNReal.ofReal (|p.2 t 0 - p.2 s 0| ^ 4) ∂μ +
          2 * ∫⁻ p, ENNReal.ofReal (|p.2 t 1 - p.2 s 1| ^ 4) ∂μ := by
        rw [lintegral_add_left (((hmeas 0).pow_const 4).ennreal_ofReal.const_mul 2),
          lintegral_const_mul _ ((hmeas 0).pow_const 4).ennreal_ofReal,
          lintegral_const_mul _ ((hmeas 1).pow_const 4).ennreal_ofReal]
    _ ≤ 2 * ENNReal.ofReal (2 * C / a ^ 2) + 2 * ENNReal.ofReal (2 * C / a ^ 2) := by
        gcongr
        · exact hi 0
        · exact hi 1
    _ = ENNReal.ofReal (8 * C / c ^ 2 * A ^ 2 * ℓ ^ 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [ha]
        field_simp
        ring

end KPZ.SHF.TheoremEProof
