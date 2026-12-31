module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Moments of the square outside the quarter disc

The square representation of γ₂ reduces the digit calculation in
`paper/phi44eps.tex:409,8080` to polynomial moments. Subtract the quarter-disc
moments in polar coordinates from the moments of the whole square.
-/

open MeasureTheory Set Real
open Finset (range sum_congr sum_range_succ)

namespace Phi44Eps.Proofs.GammaDigits

private def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private def quarterDisc : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The domain of the square representation of γ₂. -/
@[expose] public def outerSquare : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2}

public theorem isCompact_outerSquare : IsCompact outerSquare := by
  have hd : outerSquare = square ∩ {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} := by
    ext p
    exact and_assoc.symm
  rw [hd]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))

private theorem measurableSet_quarterDisc : MeasurableSet quarterDisc :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
        (by fun_prop) measurable_const))

private theorem quarterDisc_subset_square : quarterDisc ⊆ square := by
  rintro ⟨s, u⟩ ⟨hs, hu, hsu⟩
  change s ^ 2 + u ^ 2 < 1 at hsu
  exact ⟨⟨hs, by nlinarith [sq_nonneg u]⟩, ⟨hu, by nlinarith [sq_nonneg s]⟩⟩

private def polarQuarter : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Icc 0 (π / 2)

private theorem polarQuarter_subset_target : polarQuarter ⊆ polarCoord.target := by
  intro p hp
  rcases hp with ⟨⟨hr, _⟩, ⟨hθ₀, hθ₁⟩⟩
  rw [polarCoord_target]
  exact ⟨hr, by constructor <;> linarith [pi_pos]⟩

private theorem mem_quarterDisc_polar {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    polarCoord.symm p ∈ quarterDisc ↔ p ∈ polarQuarter := by
  rw [polarCoord_target] at hp
  obtain ⟨hr, hθ⟩ := hp
  change 0 < p.1 at hr
  change -π < p.2 ∧ p.2 < π at hθ
  have hrad : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  change (0 ≤ p.1 * cos p.2 ∧ 0 ≤ p.1 * sin p.2 ∧
    (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 < 1) ↔ _
  rw [hrad, mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left hr]
  constructor
  · rintro ⟨hc, hs, hsq⟩
    refine ⟨⟨hr, by nlinarith⟩, ⟨?_, ?_⟩⟩
    · by_contra! h
      exact (not_lt_of_ge hs) (sin_neg_of_neg_of_neg_pi_lt h hθ.1)
    · by_contra! h
      exact (not_lt_of_ge hc) (cos_neg_of_pi_div_two_lt_of_lt h (by linarith [pi_pos]))
  · rintro ⟨⟨_, hr₁⟩, ⟨hθ₀, hθ₁⟩⟩
    exact ⟨cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos, hθ₀]) hθ₁,
      sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [pi_pos, hθ₁]),
      (pow_lt_pow_left₀ hr₁ hr.le (by decide : (2 : ℕ) ≠ 0)).trans_le (by norm_num)⟩

private theorem integral_quarterDisc (a b : ℕ) :
    (∫ p in quarterDisc, p.1 ^ a * p.2 ^ b) =
      (∫ r in (0 : ℝ)..1, r ^ (a + b + 1)) *
        ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ a * sin θ ^ b := by
  let f : ℝ × ℝ → ℝ := fun p => p.1 ^ a * p.2 ^ b
  let g : ℝ × ℝ → ℝ := fun p => p.1 ^ (a + b + 1) * (cos p.2 ^ a * sin p.2 ^ b)
  change (∫ p in quarterDisc, f p) = _
  calc
    _ = ∫ p in polarCoord.target, p.1 • quarterDisc.indicator f (polarCoord.symm p) := by
      rw [integral_comp_polarCoord_symm, integral_indicator measurableSet_quarterDisc]
    _ = ∫ p in polarCoord.target, polarQuarter.indicator g p := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      by_cases h : p ∈ polarQuarter
      · rw [indicator_of_mem h, indicator_of_mem ((mem_quarterDisc_polar hp).2 h)]
        change p.1 * ((p.1 * cos p.2) ^ a * (p.1 * sin p.2) ^ b) = g p
        simp only [g, mul_pow, pow_succ, pow_add]
        ac_rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (mt (mem_quarterDisc_polar hp).1 h),
          smul_zero]
    _ = ∫ p in polarQuarter, g p := by
      have hm : MeasurableSet polarQuarter := measurableSet_Ioo.prod measurableSet_Icc
      rw [integral_indicator hm, Measure.restrict_restrict hm,
        inter_eq_left.mpr polarQuarter_subset_target]
    _ = _ := by
      dsimp only [polarQuarter, g]
      rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r ^ (a + b + 1))
        (fun θ : ℝ => cos θ ^ a * sin θ ^ b), intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le (by positivity : 0 ≤ π / 2),
        integral_Icc_eq_integral_Ioc, ← integral_Ioc_eq_integral_Ioo]

private theorem integral_angle_step (a b : ℕ) :
    (∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (a + 2) * sin θ ^ b) =
      ((a : ℝ) + 1) / (a + b + 2) *
        ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ a * sin θ ^ b := by
  let f : ℝ → ℝ := fun θ => cos θ ^ (a + 1) * sin θ ^ (b + 1)
  have hd (θ : ℝ) : HasDerivAt f
      (((a : ℝ) + b + 2) * (cos θ ^ (a + 2) * sin θ ^ b) -
        ((a : ℝ) + 1) * (cos θ ^ a * sin θ ^ b)) θ := by
    convert ((hasDerivAt_cos θ).pow (a + 1)).mul ((hasDerivAt_sin θ).pow (b + 1)) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ, Pi.pow_apply]
    linear_combination ((a : ℝ) + 1) * cos θ ^ a * sin θ ^ b * cos_sq_add_sin_sq θ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
  rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hf : f (π / 2) - f 0 = 0 := by
    simp only [f, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, pow_succ,
      mul_zero, zero_mul, sub_zero]
  rw [hf] at h
  have hpos : 0 < (a : ℝ) + b + 2 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  linarith

private theorem integral_angle_one (b : ℕ) :
    (∫ θ in (0 : ℝ)..(π / 2), cos θ ^ 1 * sin θ ^ b) = 1 / ((b : ℝ) + 1) := by
  have hd (θ : ℝ) : HasDerivAt (fun t => sin t ^ (b + 1))
      (((b : ℝ) + 1) * (cos θ ^ 1 * sin θ ^ b)) θ := by
    convert (hasDerivAt_sin θ).pow (b + 1) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_one]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
  rw [intervalIntegral.integral_const_mul] at h
  have hf : sin (π / 2) ^ (b + 1) - sin 0 ^ (b + 1) = 1 := by
    simp [pow_succ]
  rw [hf] at h
  rw [eq_div_iff (by positivity : (b : ℝ) + 1 ≠ 0), mul_comm]
  exact h

private theorem integral_angle_swap (a b : ℕ) :
    (∫ θ in (0 : ℝ)..(π / 2), cos θ ^ a * sin θ ^ b) =
      ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ b * sin θ ^ a := by
  simpa only [sub_self, sub_zero, sin_pi_div_two_sub, cos_pi_div_two_sub, mul_comm] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun θ => cos θ ^ b * sin θ ^ a) (π / 2))

private noncomputable def cosineMoment : ℕ → ℝ
  | 0 => π / 2
  | 1 => 1
  | a + 2 => ((a : ℝ) + 1) / (a + 2) * cosineMoment a

private theorem integral_cosineMoment : ∀ a : ℕ,
    (∫ θ in (0 : ℝ)..(π / 2), cos θ ^ a * sin θ ^ 0) = cosineMoment a
  | 0 => by simp [cosineMoment]
  | 1 => by simp [cosineMoment]
  | a + 2 => by
    rw [integral_angle_step, integral_cosineMoment a, cosineMoment, Nat.cast_zero, add_zero]

private noncomputable def angleMoment : ℕ → ℕ → ℝ
  | 0, b => cosineMoment b
  | 1, b => 1 / ((b : ℝ) + 1)
  | a + 2, b => ((a : ℝ) + 1) / (a + b + 2) * angleMoment a b

private theorem integral_angleMoment (b : ℕ) : ∀ a : ℕ,
    (∫ θ in (0 : ℝ)..(π / 2), cos θ ^ a * sin θ ^ b) = angleMoment a b
  | 0 => (integral_angle_swap 0 b).trans (integral_cosineMoment b)
  | 1 => integral_angle_one b
  | a + 2 => by rw [integral_angle_step, integral_angleMoment b a, angleMoment]

private theorem integral_unit_pow (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [integral_pow]
  simp

/-- The monomial moment is the moment of the square minus the radial and angular factors. -/
private theorem integral_outerSquare_monomial (a b : ℕ) :
    (∫ p in outerSquare, p.1 ^ a * p.2 ^ b) =
      1 / ((a : ℝ) + 1) * (1 / ((b : ℝ) + 1)) -
        (1 / ((a : ℝ) + b + 2)) * angleMoment a b := by
  have hdiff : outerSquare = square \ quarterDisc := by
    ext p
    change (_ ∧ _ ∧ _) ↔ (_ ∧ ¬ (_ ∧ _ ∧ _))
    simp only [square, mem_prod, not_and, not_lt]
    constructor
    · rintro ⟨h₁, h₂, h⟩
      exact ⟨⟨h₁, h₂⟩, fun _ _ => h⟩
    · rintro ⟨⟨h₁, h₂⟩, h⟩
      exact ⟨h₁, h₂, h h₁.1 h₂.1⟩
  have hsq : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b) square :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (by fun_prop)
  rw [hdiff, setIntegral_sdiff measurableSet_quarterDisc hsq quarterDisc_subset_square,
    integral_quarterDisc, integral_angleMoment]
  dsimp only [square]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun s : ℝ => s ^ a) (fun u : ℝ => u ^ b)]
  simp only [integral_Icc_eq_integral_Ioc]
  simp only [← intervalIntegral.integral_of_le zero_le_one, integral_unit_pow, Nat.cast_add,
    Nat.cast_one]
  ring

private noncomputable def cubeSumMoment (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
    (1 / ((3 * i : ℕ) + 1 : ℝ) * (1 / ((3 * (k - i) : ℕ) + 1 : ℝ)) -
      (1 / ((3 * i : ℕ) + (3 * (k - i) : ℕ) + 2 : ℝ)) * angleMoment (3 * i) (3 * (k - i)))

private theorem integral_cubeSum_pow (k : ℕ) :
    (∫ p in outerSquare, (p.1 ^ 3 + p.2 ^ 3) ^ k) = cubeSumMoment k := by
  have hexpand (p : ℝ × ℝ) : (p.1 ^ 3 + p.2 ^ 3) ^ k =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (p.1 ^ (3 * i) * p.2 ^ (3 * (k - i))) := by
    rw [add_pow]
    simp only [pow_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · simp only [cubeSumMoment, integral_const_mul, integral_outerSquare_monomial]
  · intro i _
    exact ContinuousOn.integrableOn_compact isCompact_outerSquare (by fun_prop)

private def coefficient : ℕ → ℝ
  | 0 => 515816
  | 1 => -440816
  | 2 => 290816
  | 3 => -130816
  | 4 => 34816
  | 5 => -4096
  | _ => 0

/-- The first six geometric-series terms for `1 / (1 + x)`, centered at `x = 5 / 4`. -/
@[expose] public noncomputable def lowerPolynomial (x : ℝ) : ℝ :=
  let r := (5 / 4 - x) / (9 / 4)
  4 / 9 * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5)

public theorem integral_lowerPolynomial :
    (∫ p in outerSquare, lowerPolynomial (p.1 ^ 3 + p.2 ^ 3)) =
      242702435888 / 258973856505 - (986380 / 3720087) * π := by
  have hpoly (x : ℝ) : lowerPolynomial x =
      (∑ k ∈ range 6, coefficient k * x ^ k) / 531441 := by
    norm_num [lowerPolynomial, sum_range_succ, coefficient]
    ring
  simp_rw [hpoly]
  rw [integral_div, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_cubeSum_pow]
    norm_num [sum_range_succ, coefficient, cubeSumMoment, Nat.choose, angleMoment, cosineMoment]
    ring
  · intro i _
    exact ContinuousOn.integrableOn_compact isCompact_outerSquare (by fun_prop)

public theorem integral_outerSquare_one : (∫ _ : ℝ × ℝ in outerSquare, (1 : ℝ)) = 1 - π / 4 := by
  have h := integral_outerSquare_monomial 0 0
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, angleMoment, cosineMoment] at h
  rw [h]
  ring

end Phi44Eps.Proofs.GammaDigits
