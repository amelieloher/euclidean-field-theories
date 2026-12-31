module

public import SigmaModel.Statements.Exp.Prediction
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Polynomial moments of the predictor in `FarPrediction` (L1378–L1402). -/

public section

namespace SigmaModel.FarPrediction

/-- An exponential weight dominates every fixed polynomial in distance. -/
theorem polynomial_le_exp {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ d ≤ C * Real.exp (a * t) := by
  refine ⟨(d.factorial : ℝ) * (a⁻¹) ^ d * Real.exp a, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (a * (1 + t)) (by positivity) d
  rw [div_le_iff₀ (by positivity), mul_pow, mul_comm a, add_mul, one_mul, Real.exp_add] at h
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ a⁻¹ ^ d by positivity)
  calc
    _ = ((1 + t) ^ d * a ^ d) * a⁻¹ ^ d := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, mul_one]
    _ ≤ _ := (by
      rw [mul_comm ((1 + t) ^ d) (a ^ d)]
      exact h'.trans_eq (by rw [mul_comm t a]; ring))

/-- Weighted absolute moments survive folding over the fibres of a projection. -/
theorem fold_moments {I J : Type*} (p : I → J) {a : I → ℝ} {v : J → ℝ}
    (hv : ∀ y, 0 ≤ v y) (ha : Summable fun i => |a i|)
    (hm : Summable fun i => |a i| * v (p i)) :
    Summable (fun y => |∑' i : {i // p i = y}, a i| * v y) ∧
      (∑' y, |∑' i : {i // p i = y}, a i| * v y) ≤ ∑' i, |a i| * v (p i) := by
  let e := Equiv.sigmaFiberEquiv p
  let f (i : I) := |a i| * v (p i)
  have hsum : Summable (fun z : (y : J) × {i // p i = y} => f (e z)) :=
    e.summable_iff.mpr hm
  have hb (y : J) : |∑' i : {i // p i = y}, a i| * v y ≤
      ∑' i : {i // p i = y}, f (e ⟨y, i⟩) := by
    have he : (fun i : {i // p i = y} => f (e ⟨y, i⟩)) =
        fun (i : {i // p i = y}) => |a i| * v y := by
      funext i
      change |a i| * v (p i) = _
      rw [i.property]
    rw [he, tsum_mul_right]
    have hsub : Summable (fun i : {i // p i = y} => ‖a i‖) := by
      simp only [Real.norm_eq_abs]
      exact ha.subtype (fun i => p i = y)
    have hn : |∑' i : {i // p i = y}, a i| ≤ ∑' i : {i // p i = y}, |a i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub
    exact mul_le_mul_of_nonneg_right hn (hv y)
  have hs := hsum.sigma.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hv y)) hb
  refine ⟨hs, (hs.tsum_le_tsum hb hsum.sigma).trans_eq ?_⟩
  exact hsum.tsum_sigma.symm.trans (e.tsum_eq f)

/-- An exponential row provides all moments of a polynomially bounded readout. -/
theorem moment_row {I : Type*} {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f t : I → ℝ) (B : ℝ), (∀ i, 0 ≤ t i) →
      Summable (fun i => Real.exp (a * t i) * |f i|) →
      (∑' i, Real.exp (a * t i) * |f i|) ≤ B →
      Summable (fun i => |f i| * (1 + t i) ^ d) ∧
        (∑' i, |f i| * (1 + t i) ^ d) ≤ C * B := by
  obtain ⟨C, hC, h⟩ := polynomial_le_exp ha d
  refine ⟨C, hC, fun f t B ht hs hB => ?_⟩
  have hl (i : I) : |f i| * (1 + t i) ^ d ≤ C * (Real.exp (a * t i) * |f i|) := by
    calc
      _ ≤ |f i| * (C * Real.exp (a * t i)) :=
        mul_le_mul_of_nonneg_left (h (t i) (ht i)) (abs_nonneg _)
      _ = _ := by ring
  have hsum := (hs.mul_left C).of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [ht i]) _)) hl
  refine ⟨hsum, (hsum.tsum_le_tsum hl (hs.mul_left C)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB hC.le

end SigmaModel.FarPrediction
