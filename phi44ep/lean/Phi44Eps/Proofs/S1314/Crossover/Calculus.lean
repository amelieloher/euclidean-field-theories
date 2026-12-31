module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalar differential comparison for the crossover

The two differential equations at paper lines 5007–5015 can be combined
by a monotone comparison with an explicit primitive of the error bound.
-/

public section

open Set

namespace Phi44Eps.Proofs.Crossover

/-- Scalar form of the differential comparison used at lines 5007–5015. -/
theorem logComparison {a b ε d A : ℝ} {G F L : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (he : 0 < ε) (hd : 0 < d) (hA : 0 ≤ A)
    (h : ∀ x ∈ Icc a b, ∃ B f : ℝ,
      d ≤ B ∧ 0 < G x ∧ G x ≤ 1 ∧
      HasDerivAt L (B * G x / x) x ∧
      HasDerivAt G ((ε * G x - B * G x ^ 2) / x) x ∧
      HasDerivAt F f x ∧
      |x * f + B * G x / 3| ≤ A * (G x ^ 2 + G x * (a / x))) :
    |F b - F a + (L b - L a) / 3| ≤
      A / d / d * ε * (L b - L a) + A / d + A := by
  let P := A / d
  let Q := P / d
  let J := fun x => Q * ε * L x - P * G x - A * a / x
  let H := fun x => F x + L x / 3
  have hp : 0 ≤ P := div_nonneg hA hd.le
  have hq : 0 ≤ Q := div_nonneg hp hd.le
  have hder (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ j k : ℝ, HasDerivAt J j x ∧ HasDerivAt H k x ∧ |k| ≤ j := by
    obtain ⟨B, f, hB, hG, hG1, hL, hGd, hF, hbound⟩ := h x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hj := (((hL.const_mul (Q * ε)).sub (hGd.const_mul P)).sub
      ((hasDerivAt_const x (A * a)).div (hasDerivAt_id x) hx0.ne'))
    have hk := hF.add (hL.div_const 3)
    refine ⟨_, _, hj, hk, ?_⟩
    have h1 : A ≤ P * B := by
      calc A = P * d := by dsimp [P]; field_simp
        _ ≤ P * B := mul_le_mul_of_nonneg_left hB hp
    have h2 : P ≤ Q * B := by
      calc P = Q * d := by dsimp [Q]; field_simp
        _ ≤ Q * B := mul_le_mul_of_nonneg_left hB hq
    have hk' : |f + B * G x / x / 3| ≤ A * (G x ^ 2 + G x * (a / x)) / x := by
      have heq : f + B * G x / x / 3 = (x * f + B * G x / 3) / x := by field_simp
      rw [heq, abs_div, abs_of_pos hx0]
      exact div_le_div_of_nonneg_right hbound hx0.le
    refine hk'.trans ?_
    have hG2 : 0 ≤ G x ^ 2 := sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 hG2
    have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg he.le hG.le)
    have h5 := mul_le_mul_of_nonneg_left hG1 (mul_nonneg hA ha.le)
    simp only [zero_mul, id_eq, mul_one, zero_sub]
    rw [div_le_iff₀ hx0]
    field_simp
    nlinarith only [h3, h4, h5, hx0]
  have hmono (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      MonotoneOn (fun x => J x + σ * H x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      obtain ⟨j, k, hj, hk, _⟩ := hder x hx
      exact (hj.add (hk.const_mul σ)).continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨j, k, hj, hk, _⟩ := hder x (interior_subset hx)
      exact (hj.add (hk.const_mul σ)).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨j, k, hj, hk, hjk⟩ := hder x (interior_subset hx)
      have hD : HasDerivAt (fun x => J x + σ * H x) (j + σ * k) x := hj.add (hk.const_mul σ)
      rw [hD.deriv]
      rcases hσ with rfl | rfl
      · linarith [(neg_abs_le k)]
      · linarith [(le_abs_self k)]
  have hplus := hmono 1 (Or.inl rfl) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hminus := hmono (-1) (Or.inr rfl) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hbound : |H b - H a| ≤ J b - J a := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨_, _, _, hGa, hGa1, _, _, _, _⟩ := h a (left_mem_Icc.2 hab)
  obtain ⟨_, _, _, hGb, _, _, _, _, _⟩ := h b (right_mem_Icc.2 hab)
  have heq : H b - H a = F b - F a + (L b - L a) / 3 := by dsimp [H]; ring
  rw [← heq]
  refine hbound.trans ?_
  have hb : 0 < b := ha.trans_le hab
  have hpa := mul_le_mul_of_nonneg_left hGa1 hp
  have hpb := mul_nonneg hp hGb.le
  have hAb := div_nonneg (mul_nonneg hA ha.le) hb.le
  have hAa : A * a / a = A := by field_simp
  dsimp [J, Q, P] at *
  rw [hAa]
  nlinarith only [hpa, hpb, hAb]

end Phi44Eps.Proofs.Crossover
