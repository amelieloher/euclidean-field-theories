module

public import SigmaModel.Proofs.Pin.HistoryWedge.Calculus
public import SigmaModel.Proofs.Pin.HistoryWedge.Algebra

/-! Coefficient product rule for a pushed two-vector (L4334–L4344, L4362). -/

@[expose] public section

open scoped Matrix
open Finset

namespace SigmaModel.PinHistoryWedge

noncomputable section

variable {G I : Type*} [Fintype G] [Fintype I] {n : ℕ}
local notation "Λ" => LiftLabel G n

/-- Coefficients of the bracket of two variable rotation arrays. -/
def fieldBracket (P : Config G n → Matrix Λ I ℝ) (a b : I)
    (q : Config G n) (y : Λ) : ℝ :=
  -pinComm (fun x => P q x a) (fun x => P q x b) y +
    ∑ x, (P q x a * liftBasisDeriv x (fun r => P r y b) q -
      P q x b * liftBasisDeriv x (fun r => P r y a) q)

private theorem tensor_derivative (P : Config G n → Matrix Λ I ℝ)
    (C : Config G n → Matrix I I ℝ) (hP : ∀ x a, PinSmooth (fun q => P q x a))
    (hC : ∀ a b, PinSmooth (fun q => C q a b)) (q : Config G n) (x y : Λ) :
    liftBasisDeriv x (fun r => liftTensor (P r) (C r) x y) q =
      ∑ a, ∑ b, (liftBasisDeriv x (fun r => C r a b) q * P q x a * P q y b +
        C q a b * liftBasisDeriv x (fun r => P r x a) q * P q y b +
        C q a b * P q x a * liftBasisDeriv x (fun r => P r y b) q) := by
  simp_rw [tensor_entry]
  rw [basisDeriv_sum x q (fun a => smooth_sum (fun b =>
    smooth_mul (smooth_mul (hC a b) (hP x a)) (hP y b)))]
  apply sum_congr rfl
  intro a _
  rw [basisDeriv_sum x q (fun b => smooth_mul (smooth_mul (hC a b) (hP x a)) (hP y b))]
  apply sum_congr rfl
  intro b _
  rw [basisDeriv_mul x q (smooth_mul (hC a b) (hP x a)) (hP y b),
    basisDeriv_mul x q (hC a b) (hP x a)]
  ring

private theorem tensor_comm (P : Matrix Λ I ℝ) (C : Matrix I I ℝ) (y : Λ) :
    (∑ x, ∑ z, liftTensor P C x z * pinComm (pinBasis x) (pinBasis z) y) =
      ∑ a, ∑ b, C a b * pinComm (fun x => P x a) (fun x => P x b) y := by
  simp only [tensor_entry, sum_mul]
  simp_rw [comm_expand (fun x => P x _) (fun x => P x _), mul_sum]
  calc
    _ = ∑ x, ∑ a, ∑ z, ∑ b, C a b * P x a * P z b *
          pinComm (pinBasis x) (pinBasis z) y := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ a, ∑ x, ∑ z, ∑ b, C a b * P x a * P z b *
          pinComm (pinBasis x) (pinBasis z) y := sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ z, C a b * (P x a * P z b *
          pinComm (pinBasis x) (pinBasis z) y) := by
      apply sum_congr rfl
      intro a _
      calc
        _ = ∑ x, ∑ b, ∑ z, C a b * P x a * P z b *
            pinComm (pinBasis x) (pinBasis z) y := by
          apply sum_congr rfl
          intro x _
          rw [sum_comm]
        _ = ∑ b, ∑ x, ∑ z, C a b * P x a * P z b *
            pinComm (pinBasis x) (pinBasis z) y := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro b _
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro z _
          ring
    _ = _ := rfl

/-- The raw divergence expansion, prior to using skew symmetry. -/
private theorem tensor_div_raw (D : Config G n → ℝ)
    (P : Config G n → Matrix Λ I ℝ) (C : Config G n → Matrix I I ℝ)
    (hP : ∀ x a, PinSmooth (fun q => P q x a))
    (hC : ∀ a b, PinSmooth (fun q => C q a b)) (q : Config G n) (y : Λ) :
    liftDiv D (fun r x => liftTensor (P r) (C r) x y) q =
      ∑ a, ∑ b, (C q a b * liftDiv D (fun r x => P r x a) q * P q y b -
        (∑ x, P q x a * liftBasisDeriv x (fun r => C r a b) q) * P q y b -
        C q a b * (∑ x, P q x a * liftBasisDeriv x (fun r => P r y b) q)) := by
  unfold liftDiv
  simp_rw [tensor_derivative P C hP hC, tensor_entry]
  simp only [sum_mul, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  ring

theorem tensor_div (D : Config G n → ℝ)
    (P : Config G n → Matrix Λ I ℝ) (C : Config G n → Matrix I I ℝ)
    (hP : ∀ x a, PinSmooth (fun q => P q x a))
    (hC : ∀ a b, PinSmooth (fun q => C q a b)) (q : Config G n)
    (ha : PinAlternating (C q)) (y : Λ) :
    pinDiv D (fun r => liftTensor (P r) (C r)) q y =
      (∑ a, ∑ b, (C q a b * liftDiv D (fun r x => P r x a) q -
        ∑ x, P q x a * liftBasisDeriv x (fun r => C r a b) q) * P q y b) -
      (∑ a, ∑ b, C q a b * fieldBracket P a b q y) / 2 := by
  unfold pinDiv
  rw [tensor_div_raw D P C hP hC, tensor_comm]
  let H (a b : I) := ∑ x, P q x a * liftBasisDeriv x (fun r => P r y b) q
  have hb (a b : I) : fieldBracket P a b q y =
      -pinComm (fun x => P q x a) (fun x => P q x b) y + H a b - H b a := by
    unfold fieldBracket H
    rw [sum_sub_distrib]
    ring
  simp_rw [hb]
  have hs := alternating_swap (C q) ha H
  simp only [mul_sub, mul_add, mul_neg, sum_sub_distrib, sum_add_distrib,
    sum_neg_distrib] at *
  change _ = _
  -- Distribute the coefficient of the derivative of the second column.
  simp_rw [sub_mul, sum_sub_distrib]
  have hH : (∑ a, ∑ b, C q a b * (∑ x, P q x a *
      liftBasisDeriv x (fun r => P r y b) q)) = ∑ a, ∑ b, C q a b * H a b := rfl
  rw [hH, hs]
  ring

end

end SigmaModel.PinHistoryWedge
