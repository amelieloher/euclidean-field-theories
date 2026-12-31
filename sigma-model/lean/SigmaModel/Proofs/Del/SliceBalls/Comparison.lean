module

public import SigmaModel.Statements.Del.Balls

/-! Squared differences and marginal domination in `DelSliceBalls`, P2:L3935–3943. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Squared distance with its natural range for lower integrals. -/
def sqDist (a b : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖a - b‖ ^ 2)

theorem sqDist_comm (a b : ℂ) : sqDist a b = sqDist b a := by
  simp [sqDist, norm_sub_rev]

@[simp] theorem sqDist_self (a : ℂ) : sqDist a a = 0 := by simp [sqDist]

/-- Three successive differences control the difference of the endpoints. -/
theorem sqDist_split_three (a b c d : ℂ) :
    sqDist a d ≤ 3 * (sqDist a b + sqDist b c + sqDist c d) := by
  have he : a - d = (a - b) + (b - c) + (c - d) := by ring
  have h := (norm_add_le ((a - b) + (b - c)) (c - d)).trans
    (add_le_add_left (norm_add_le (a - b) (b - c)) ‖c - d‖)
  rw [← he] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsq : (‖a - b‖ + ‖b - c‖ + ‖c - d‖) ^ 2 ≤
      3 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - d‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖), sq_nonneg (‖b - c‖ - ‖c - d‖),
      sq_nonneg (‖c - d‖ - ‖a - b‖)]
  simpa only [sqDist, ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity : 0 ≤ ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2) (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using ENNReal.ofReal_le_ofReal (hh.trans hsq)

theorem sqDist_split_two (a b c : ℂ) : sqDist a c ≤ 3 * (sqDist a b + sqDist b c) := by
  simpa using sqDist_split_three a b c c

/-- The squared-difference cost of a finite chain with a uniform cost per step. -/
theorem chain_sqDist {L : ℕ} (a : ℕ → ℂ) {M w : ℝ≥0∞}
    (h : ∀ j < L, w * sqDist (a j) (a (j + 1)) ≤ M) :
    w * sqDist (a 0) (a L) ≤ (6 : ℝ≥0∞) ^ L * M := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hp : w * sqDist (a 0) (a L) ≤ 6 ^ L * M := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h₁ : w * sqDist (a L) (a (L + 1)) ≤ 6 ^ L * M := by
      refine (h L (Nat.lt_succ_self _)).trans ?_
      exact (one_mul M).symm.le.trans (mul_le_mul_left (one_le_pow₀ (by norm_num)) _)
    calc
      _ ≤ w * (3 * (sqDist (a 0) (a L) + sqDist (a L) (a (L + 1)))) :=
        mul_le_mul_right (sqDist_split_two _ _ _) _
      _ = 3 * (w * sqDist (a 0) (a L) + w * sqDist (a L) (a (L + 1))) := by
        rw [← mul_assoc, mul_comm w, mul_assoc, mul_add]
      _ ≤ 3 * (6 ^ L * M + 6 ^ L * M) := mul_le_mul_right (add_le_add hp h₁) _
      _ = _ := by
        rw [← two_mul, ← mul_assoc, show (3 : ℝ≥0∞) * 2 = 6 by norm_num, pow_succ', mul_assoc]

/-- A bound on the discrepancy of two constants from a coupling of nearby samples. -/
theorem integrate_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) (a d : ℂ) :
    μ univ * sqDist a d ≤ 3 * ((∫⁻ x, sqDist a (f x) ∂μ) +
      (∫⁻ x, sqDist (f x) (g x) ∂μ) + (∫⁻ x, sqDist (g x) d ∂μ)) := by
  have ha : Measurable (fun x => sqDist a (f x)) := by unfold sqDist; fun_prop
  have hb : Measurable (fun x => sqDist (f x) (g x)) := by unfold sqDist; fun_prop
  rw [mul_comm (μ univ), ← lintegral_const]
  refine (lintegral_mono fun x => sqDist_split_three a (f x) (g x) d).trans_eq ?_
  have hab : Measurable (fun x => sqDist a (f x) + sqDist (f x) (g x)) := ha.add hb
  rw [lintegral_const_mul _ (by unfold sqDist; fun_prop),
    lintegral_add_left hab, lintegral_add_left ha]

theorem integrate_split_endpoints {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) (a d : ℂ) :
    (∫⁻ x, sqDist (f x) (g x) ∂μ) ≤ 3 * ((∫⁻ x, sqDist (f x) a ∂μ) +
      μ univ * sqDist a d + (∫⁻ x, sqDist (g x) d ∂μ)) := by
  have ha : Measurable (fun x => sqDist (f x) a) := by unfold sqDist; fun_prop
  rw [mul_comm (μ univ), ← lintegral_const]
  refine (lintegral_mono (g := fun x => 3 * (sqDist (f x) a + sqDist a d + sqDist (g x) d))
    fun x => ?_).trans_eq ?_
  · simpa only [sqDist_comm d (g x)] using sqDist_split_three (f x) a d (g x)
  · have hab : Measurable (fun x => sqDist (f x) a + sqDist a d) := ha.add measurable_const
    rw [lintegral_const_mul _ (by unfold sqDist; fun_prop),
      lintegral_add_left hab, lintegral_add_left ha]

/-- Put a test with support in a given set under a dominated marginal. -/
theorem lintegral_marginal_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {p : X → Y} (hp : Measurable p)
    {s : Set Y} (hs : MeasurableSet s) (hm : ν.map p ≤ μ)
    (hv : ∀ᵐ z ∂ν, p z ∈ s) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (p z) ∂ν) ≤ ∫⁻ y in s, g y ∂μ := by
  rw [← lintegral_map hg hp]
  have ha : ∀ᵐ y ∂ν.map p, y ∈ s := (ae_map_iff hp.aemeasurable hs).2 hv
  have he := Measure.restrict_eq_self_of_ae_mem ha
  conv_lhs => rw [← he]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl hm) le_rfl

end

end SigmaModel.DelSliceBalls
