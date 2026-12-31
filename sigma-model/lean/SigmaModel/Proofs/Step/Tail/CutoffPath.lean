module

public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! Fixed-order jets of the attachment and graph cutoffs (L1818–L1823). -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore

/-- The scalar cutoff loses a fixed inverse power of the transition width. -/
theorem cutoff_outer_budget : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (t a b v : ℝ), 0 < t → t ≤ 1 → t ≤ b - a →
      LiftFlatScore.JetAt 8 (Bg.descendingCutoff a b) v (C * t⁻¹ ^ 8) := by
  classical
  choose C hC h using Bg.RescaledCutoff.proof
  let B := 1 + ∑ j ∈ Finset.range 9, C j
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hC j).le)
  refine ⟨B, hB, ?_⟩
  intro t a b v ht ht₁ htgap
  have hab : a < b := by linarith
  refine ⟨((h 0 a b hab).1.of_le (by simp)).contDiffAt, fun j hj => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hc : C j ≤ B := by
    refine (Finset.single_le_sum (fun k _ => (hC k).le)
      (Finset.mem_range.mpr (by omega : j < 9))).trans ?_
    dsimp [B]
    linarith
  have hgap : 0 < b - a := by linarith
  have hi : (b - a)⁻¹ ≤ t⁻¹ := inv_anti₀ ht htgap
  have hi' : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht₁
  calc
    _ ≤ C j / (b - a) ^ j := (h j a b hab).2.2.2.2 v
    _ = C j * ((b - a)⁻¹) ^ j := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ B * t⁻¹ ^ 8 := by
      exact mul_le_mul hc ((pow_le_pow_left₀ (inv_nonneg.mpr hgap.le) hi _).trans
        (pow_le_pow_right₀ hi' hj)) (by positivity) (by linarith)

/-- A product of bounded cutoff factors costs a polynomial in their number and
their positive-order jet bounds. -/
theorem cutoff_product_budget {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : Finset I) (a : D) (B : ℝ) (hB : 1 ≤ B) (f : I → D → ℝ)
    (hf : ∀ i ∈ s, LiftFlatScore.JetAt 8 (f i) a B ∧ ‖f i a‖ ≤ 1) :
    LiftFlatScore.JetAt 8 (fun z => ∏ i ∈ s, f i z) a (((1 + (s.card : ℝ)) * B) ^ 8) := by
  have h := Tools.jetBound_finset_prod_at (a := fun _ => 1) (B := fun _ => B) s
    (fun i hi => (hf i hi).1.smooth) (fun _ _ => zero_le_one.trans hB)
    (fun i hi j hj => by
      by_cases hz : j = 0
      · subst j
        simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul] using (hf i hi).2
      · rw [one_mul]
        exact ((hf i hi).1.norm_le j hj).trans (le_self_pow₀ hB hz))
  refine ⟨h.1, fun j hj => (h.2 j hj).trans ?_⟩
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, one_mul]
  have hb : 1 ≤ (1 + (s.card : ℝ)) * B :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) hB
  have hcard : (s.card : ℝ) * B ≤ (1 + (s.card : ℝ)) * B :=
    mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hB)
  exact (pow_le_pow_left₀ (by positivity) hcard _).trans
    (pow_le_pow_right₀ hb hj)

end SigmaModel.StepTail
