module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithms of positive path masses

The reciprocal average bounds the reciprocal of the mass in (8.4).
The derivative bounds for the height in (2.2) follow by composition with the logarithm.
-/

open Set MeasureTheory

namespace KPZ.Foundations.SmoothStart

/-- Jensen’s inequality for the reciprocal gives `1 ≤ E[f] E[1/f]` for positive integrable `f`
with integrable reciprocal. -/
public theorem reciprocal_average {B : Type} [MeasurableSpace B] {Q : Measure B}
    [IsProbabilityMeasure Q] {f : B → ℝ} (hf : ∀ b, 0 < f b)
    (hi : Integrable f Q) (hinv : Integrable (fun b => (f b)⁻¹) Q) :
    0 < (∫ b, f b ∂Q) ∧ (1 : ℝ) ≤ (∫ b, f b ∂Q) * (∫ b, (f b)⁻¹ ∂Q) := by
  let m := ∫ b, f b ∂Q
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun b => (hf b).le) hi).mpr
    rw [show Function.support f = univ from eq_univ_of_forall (fun b => (hf b).ne'), measure_univ]
    exact zero_lt_one
  have hb (b : B) : 2 / m - m⁻¹ ^ 2 * f b ≤ (f b)⁻¹ := by
    field_simp [hm.ne', (hf b).ne']
    apply (le_div_iff₀ (hf b)).2
    nlinarith only [sq_nonneg (m - f b)]
  have he := integral_mono ((integrable_const (2 / m)).sub (hi.const_mul (m⁻¹ ^ 2)))
    hinv hb
  simp only [Pi.sub_apply] at he
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul] at he
  change 2 / m - m⁻¹ ^ 2 * m ≤ _ at he
  have hs : 2 / m - m⁻¹ ^ 2 * m = m⁻¹ := by field_simp; ring
  rw [hs] at he
  exact ⟨hm, by simpa only [mul_inv_cancel₀ hm.ne'] using mul_le_mul_of_nonneg_left he hm.le⟩

private theorem abs_log_le_of_bounds {u A : ℝ} (hu : 0 < u) (hU : u ≤ A) (hi : u⁻¹ ≤ A) :
    |Real.log u| ≤ A := by
  rw [abs_le]
  constructor
  · have h := (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)).trans
      (sub_le_self _ zero_le_one)
    rw [Real.log_inv] at h
    exact neg_le.mp (h.trans hi)
  · exact ((Real.log_le_sub_one_of_pos hu).trans (sub_le_self _ zero_le_one)).trans hU

private theorem norm_log_jet {u A : ℝ} (hu : 0 < u) (hA : 1 ≤ A)
    (hU : u ≤ A) (hi : u⁻¹ ≤ A) (j i : ℕ) (hij : i ≤ j) :
    ‖iteratedFDeriv ℝ i Real.log u‖ ≤ (j.factorial : ℝ) * A ^ (j + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  cases i with
  | zero =>
    rw [iteratedDeriv_zero]
    refine (abs_log_le_of_bounds hu hU hi).trans ?_
    have hpow : A ≤ A ^ (j + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hA (Nat.succ_le_succ (Nat.zero_le j))
    exact hpow.trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.factorial_pos j))
  | succ i =>
    have he : iteratedDeriv (i + 1) Real.log u =
        (-1 : ℝ) ^ i * (i.factorial : ℝ) * u ^ (-1 - (i : ℤ)) := by
      rw [iteratedDeriv_succ']
      rw [Real.deriv_log', show (Inv.inv : ℝ → ℝ) = (fun x => 1 / x) from
        funext (fun x => (one_div x).symm)]
      rw [← iteratedDerivWithin_of_isOpen isOpen_univ (Set.mem_univ u)]
      exact iteratedDerivWithin_one_div i isOpen_univ (Set.mem_univ u)
    rw [he, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (zpow_nonneg hu.le _)]
    have hz : (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hz, zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le (Nat.le_of_succ_le hij))
      ((pow_le_pow_left₀ (inv_nonneg.mpr hu.le) hi _).trans
        (pow_le_pow_right₀ hA (hij.trans (Nat.le_succ _)))) (by positivity) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `U > 0` is smooth, `A ≥ 1`, `U(z)⁻¹ ≤ A` and `‖D^i U(z)‖ ≤ A` for `i ≤ j`, then `‖D^j(log ∘
U)(z)‖ ≤ (j!)² A^{2j+1}`. -/
public theorem norm_log_comp_jet {U : E → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hpos : ∀ z, 0 < U z) (j : ℕ) (z : E) {A : ℝ} (hA : 1 ≤ A)
    (hi : (U z)⁻¹ ≤ A) (hjets : ∀ i ≤ j, ‖iteratedFDeriv ℝ i U z‖ ≤ A) :
    ‖iteratedFDeriv ℝ j (Real.log ∘ U) z‖ ≤ ((j.factorial : ℝ) ^ 2) * A ^ (2 * j + 1) := by
  have h0 := hjets 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hpos z).le] at h0
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Ioi 0) :=
    fun u hu => ((Real.contDiffAt_log.mpr (ne_of_gt hu))).contDiffWithinAt
  have hb := norm_iteratedFDeriv_comp_le' (g := Real.log) (f := U)
    (show range U ⊆ Ioi 0 from fun _ ⟨x, hx⟩ => hx ▸ hpos x)
    isOpen_Ioi.uniqueDiffOn hs hU (by simp) z
    (fun i hi' => by
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (hpos z)]
      exact norm_log_jet (hpos z) hA h0 hi j i hi')
    (fun i h1 h2 => (hjets i h2).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hA h1))
  refine hb.trans_eq ?_
  rw [show 2 * j + 1 = (j + 1) + j by omega, pow_add]
  ring

end KPZ.Foundations.SmoothStart
