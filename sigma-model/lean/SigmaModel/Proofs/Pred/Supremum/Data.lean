module
public import SigmaModel.Proofs.Pred.Supremum.Schur
public import SigmaModel.Proofs.Pred.Supremum.Weighted

/-! Weighted data calculus for CutSupremum, P2:L2415–2430. -/

public section
namespace SigmaModel.PredSup
noncomputable section

open SigmaModel.Pred

theorem weighted_data_of_sqrt {X : Type} {p : X → Lattice} {χ : Lattice → ℝ}
    {f : X → ℝ} {A : ℝ} (_hA : 0 ≤ A)
    (hs : Summable (fun x => (χ (p x) * f x)^2))
    (h : Real.sqrt (∑' x, (χ (p x) * f x)^2) ≤ A) : WeightedData p χ f A A :=
  ⟨hs, (Real.sqrt_le_iff.mp h).2, fun x => (square_point hs x).trans h⟩

theorem weighted_data_mono {X : Type} {p : X → Lattice} {χ : Lattice → ℝ} {f : X → ℝ}
    {A B A' B' : ℝ} (hA : 0 ≤ A) (h : WeightedData p χ f A B)
    (ha : A ≤ A') (hb : B ≤ B') : WeightedData p χ f A' B' :=
  ⟨h.1, h.2.1.trans (pow_le_pow_left₀ hA ha 2), fun x => (h.2.2 x).trans hb⟩

theorem weighted_data_add {X : Type} {p : X → Lattice} {χ : Lattice → ℝ} {f h : X → ℝ}
    {A B C D : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : WeightedData p χ f A B) (hh : WeightedData p χ h C D) :
    WeightedData p χ (fun x => f x+h x) (2*(A+C)) (B+D) := by
  have hle (x : X) : (χ (p x) * (f x + h x))^2 ≤
      2*((χ (p x)*f x)^2 + (χ (p x)*h x)^2) := by
    rw [mul_add]
    nlinarith [sq_nonneg (χ (p x)*f x-χ (p x)*h x)]
  have hm := (hf.1.add hh.1).mul_left 2
  have hs := hm.of_nonneg_of_le (fun _ => sq_nonneg _) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hm).trans ?_, fun x => ?_⟩
  · rw [tsum_mul_left, hf.1.tsum_add hh.1]
    nlinarith [hf.2.1, hh.2.1, mul_nonneg hA hC]
  · rw [mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hf.2.2 x) (hh.2.2 x))

theorem weighted_data_neg {X : Type} {p : X → Lattice} {χ : Lattice → ℝ} {f : X → ℝ}
    {A B : ℝ} (hf : WeightedData p χ f A B) :
    WeightedData p χ (fun x => -f x) A B := by
  simpa only [WeightedData, mul_neg, neg_sq, abs_neg] using hf

theorem weighted_data_scale {X : Type} {p : X → Lattice} {χ : Lattice → ℝ} {f : X → ℝ}
    {A B : ℝ} (hf : WeightedData p χ f A B) (t : ℝ) :
    WeightedData p χ (fun x => t*f x) (|t| *A) (|t| *B) := by
  have he (x : X) : χ (p x) * (t*f x) = t*(χ (p x)*f x) := by ring
  simp only [WeightedData, he]
  have hp (x : X) : (t * (χ (p x)*f x))^2 = t^2*(χ (p x)*f x)^2 :=
    mul_pow _ _ _
  simp only [hp]
  refine ⟨hf.1.mul_left (t^2), ?_, ?_⟩
  · rw [tsum_mul_left, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left hf.2.1 (sq_nonneg t)
  · intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.2.2 x) (abs_nonneg t)

theorem weighted_data_action {X Y : Type} {p : X → Lattice} {q : Y → Lattice}
    {χ : Lattice → ℝ} (hχ : ∀ x, 0 < χ x) {K : X → Y → ℝ} {f : Y → ℝ}
    {R A B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hr : RowMass (conjugate χ p q K) R)
    (hc : RowMass (kerT (conjugate χ p q K)) R)
    (hf : WeightedData q χ f A B) :
    WeightedData p χ (action K f) (R*A) (R*B) := by
  have he (x : X) := weighted_action χ p q hχ K f x
  simp only [WeightedData, he]
  have hs := action_schur hR hR hr hc hf.1
  refine ⟨hs.1, hs.2.trans ?_, fun x => action_sup hr hB hf.2.2 x⟩
  rw [mul_pow, pow_two R]
  exact mul_le_mul_of_nonneg_left hf.2.1 (mul_nonneg hR hR)

theorem weighted_action_cauchy {X Y : Type} {p : X → Lattice} {q : Y → Lattice}
    {χ : Lattice → ℝ} (hχ : ∀ x, 0 < χ x) {K : X → Y → ℝ} {f : Y → ℝ}
    {A B : ℝ} (hA : 0 ≤ A) (hf : WeightedData q χ f A B)
    {R : ℝ} (hR : 0 ≤ R) (x : X)
    (hrow : Summable (fun y => conjugate χ p q K x y ^ 2))
    (hrow₂ : Real.sqrt (∑' y, conjugate χ p q K x y ^ 2) ≤ R) :
    |χ (p x)*action K f x| ≤ R*A := by
  rw [weighted_action χ p q hχ K f x]
  have hc := (counting_cauchy hrow hf.1).2
  refine hc.trans ?_
  exact mul_le_mul hrow₂
    ((Real.sqrt_le_iff).2 ⟨hA, hf.2.1⟩) (Real.sqrt_nonneg _) hR

theorem weighted_action_sup {X Y : Type} {p : X → Lattice} {q : Y → Lattice}
    {χ : Lattice → ℝ} (hχ : ∀ x, 0 < χ x) {K : X → Y → ℝ} {f : Y → ℝ}
    {R B : ℝ} (hB : 0 ≤ B) (hr : RowMass (conjugate χ p q K) R)
    (hf : ∀ y, |χ (q y)*f y| ≤ B) (x : X) :
    |χ (p x)*action K f x| ≤ R*B := by
  rw [weighted_action χ p q hχ K f x]
  exact action_sup hr hB hf x

end
end SigmaModel.PredSup


