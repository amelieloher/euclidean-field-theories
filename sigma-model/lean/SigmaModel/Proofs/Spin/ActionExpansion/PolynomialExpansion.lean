module

public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialSum

/-!
# Full polynomial expansion for SpinActionExpansion

L3477 retains the first inverse-strength degree-two and degree-four
terms; the second inverse-strength terms enter the error.
-/

@[expose] public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

def polynomialChart {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (e : Sph n) (K : StepRules) (i : ℕ) (σ s : ℝ)
    (z : G × Fin n → ℝ) : ℝ :=
  ∑ p ∈ polyOrders, s ^ ((p.1 : ℤ) - p.2) *
    ∑ t ∈ retainedShapes σ p.2, shapeCoef K i p t * shapeEval T e t.1 t.2 s z

theorem polynomial_expansion (n : ℕ) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
      (K : StepRules) (i : ℕ) (σ : ℝ) {rates : ℕ → ℕ → ℝ} {Bcoef : ℝ},
      0 < Bcoef → CoefBound (K.poly i) rates Bcoef →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 → 8 * η ≤ rates 1 1 → 8 * η ≤ rates 1 2 →
      ∃ (a₂ : (Fin 2 → G × Fin n) → ℝ) (a₄ : (Fin 4 → G × Fin n) → ℝ),
      (∀ o, spinWickIncident (fun i j => T.dist i.1 j.1) η o a₂ +
        spinWickIncident (fun i j => T.dist i.1 j.1) η o a₄ ≤ B * Bcoef) ∧
      ∀ s R : ℝ, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
        ∀ z, ‖z‖ ≤ R →
          ErrorLe (fun v => polynomialChart T e K i σ s v -
            s * (spinWickEval a₂ v + spinWickEval a₄ v)) z
            ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ 6) * Bcoef) := by
  obtain ⟨d₁,C₁,B₁,hd₁,hC₁,hB₁,H₁⟩ := quadratic_shape_expansion n
  obtain ⟨d₂,C₂,B₂,hd₂,hC₂,hB₂,H₂⟩ := quartic_shape_expansion n
  obtain ⟨d₃,C₃,hd₃,hC₃,H₃⟩ := higher_shape_bound n 1 (by decide)
  obtain ⟨d₄,C₄,hd₄,hC₄,H₄⟩ := higher_shape_bound n 2 (by decide)
  obtain ⟨d₅,C₅,hd₅,hC₅,H₅⟩ := higher_shape_bound n 3 (by decide)
  let δ := min d₁ (min d₂ (min d₃ (min d₄ d₅)))
  let C := 9 * (C₁+C₂+C₃+C₄+C₅)
  let B := (8 + Real.exp 8) * (B₁+B₂)
  refine ⟨δ,C,B,by dsimp [δ]; positivity,by dsimp [C]; positivity,
    by dsimp [B]; positivity,?_⟩
  intro G _ _ T e K i σ rates Bcoef hBC hcoef η hη hη₁ hη₁₁ hη₁₂
  have h₁ := polynomial_order_one hC₁ hB₁ 4 (by simp [polyOrders])
    (h := 1) (n := n) (m := 2) (δ := d₁) (by
      intro G' _ _ T' e' r c
      obtain ⟨a,ha,herr⟩ := H₁ T' e' r c
      exact ⟨a, ha, by simpa using herr⟩)
    T e K i σ hBC hcoef η hη (by norm_num; linarith)
  have h₂ := polynomial_order_one hC₂ hB₂ 8 (by simp [polyOrders])
    (h := 2) (n := n) (m := 4) (δ := d₂) (by
      intro G' _ _ T' e' r c
      obtain ⟨a,ha,herr⟩ := H₂ T' e' r c
      exact ⟨a,ha,by simpa only [Nat.cast_ofNat, Int.reduceSub, zpow_neg_one, div_eq_inv_mul,
        Nat.reduceMul, Nat.reduceAdd] using herr⟩)
    T e K i σ hBC hcoef η hη hη₁₂
  obtain ⟨a₂,ha₂,herr₂⟩ := h₁
  obtain ⟨a₄,ha₄,herr₄⟩ := h₂
  refine ⟨a₂,a₄,?_,?_⟩
  · intro o
    have hb₁ : Real.exp (4 * η) ≤ Real.exp 8 := Real.exp_le_exp.mpr (by linarith)
    have hb₂ : Real.exp (8 * η) ≤ Real.exp 8 := Real.exp_le_exp.mpr (by linarith)
    have h₁ := ha₂ o
    have h₂ := ha₄ o
    dsimp [B]
    push_cast at h₁ h₂
    nlinarith only [h₁,h₂,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb₁ hBC.le) hB₁.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb₂ hBC.le) hB₂.le]
  · intro s R hs hR hsmall z hz
    have hD₁ : δ ≤ d₁ := min_le_left _ _
    have hD₂ : δ ≤ d₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hD₃ : δ ≤ d₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hD₄ : δ ≤ d₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hD₅ : δ ≤ d₅ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have e₁ := herr₂ s R hs hR (hsmall.trans_le hD₁) z hz
    have e₂ := herr₄ s R hs hR (hsmall.trans_le hD₂) z hz
    have e₃ := polynomial_order_two hC₃ (by simp [polyOrders]) H₃ T e K i σ hcoef
      s R hs hR (hsmall.trans_le hD₃) z hz
    have e₄ := polynomial_order_two hC₄ (by simp [polyOrders]) H₄ T e K i σ hcoef
      s R hs hR (hsmall.trans_le hD₄) z hz
    have e₅ := polynomial_order_two hC₅ (by simp [polyOrders]) H₅ T e K i σ hcoef
      s R hs hR (hsmall.trans_le hD₅) z hz
    have he := (((e₁.add e₂).add e₃).add e₄).add e₅
    have hb : R ^ 2 ≤ R ^ 6 := pow_le_pow_right₀ hR (by decide)
    have hb' : R ^ 4 ≤ R ^ 6 := pow_le_pow_right₀ hR (by decide)
    refine (he.mono ?_).congr (Filter.EventuallyEq.of_eq ?_)
    · dsimp [C]
      nlinarith only [
        mul_le_mul_of_nonneg_left hb'
          (show 0 ≤ (Fintype.card G : ℝ)*C₁*s^2*(9*Bcoef) by positivity),
        mul_le_mul_of_nonneg_left hb
          (show 0 ≤ (Fintype.card G : ℝ)*C₃*s^2*(9*Bcoef) by positivity),
        mul_le_mul_of_nonneg_left hb'
          (show 0 ≤ (Fintype.card G : ℝ)*C₄*s^2*(9*Bcoef) by positivity)]
    · funext v
      simp [polynomialChart, polyOrders]
      ring

end

end SigmaModel.SpinActionExpansion
