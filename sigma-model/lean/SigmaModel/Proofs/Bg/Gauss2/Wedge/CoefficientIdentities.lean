module

public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra
import Mathlib.Tactic.Ring

/-! # WedgeBracket and WedgeContraction

The weighted coefficient identities of L3902–L3904, L3939, L4336–L4343 and L4448.
-/

public section

open Finset

namespace SigmaModel.Bg

variable {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]

private def weighted (F : CoefficientFrame A ι) (s : ι → A) (a : ι) : A →ₗ[ℝ] A where
  toFun f := f * s a - F.R a f
  map_add' f g := by rw [add_mul, map_add]; abel
  map_smul' r f := by simp [smul_sub]

private theorem weighted_comm (F : CoefficientFrame A ι) (D : A) (a b : ι) (f : A) :
    let Q := weighted F (fun l => F.R l D)
    Q b (Q a f) - Q a (Q b f) = -∑ l, F.c a b l • Q l f := by
  dsimp [weighted]
  calc
    _ = f * (F.R a (F.R b D) - F.R b (F.R a D)) -
        (F.R a (F.R b f) - F.R b (F.R a f)) := by
      simp only [map_sub, Derivation.leibniz, smul_eq_mul]
      ring
    _ = _ := by
      rw [F.comm, F.comm]
      simp only [mul_neg, mul_sum, mul_smul_comm, smul_sub, sum_sub_distrib]
      abel

private theorem half_alt_sum (f g : ι → ι → A) (h : ∀ a b, g b a = -f a b) :
    (∑ a, ∑ b, f a b) = (1 / 2 : ℝ) • ∑ a, ∑ b, (f a b - g a b) := by
  have hg : (∑ a, ∑ b, g a b) = -∑ a, ∑ b, f a b := by
    rw [sum_comm]
    simp only [h, sum_neg_distrib]
  simp only [sum_sub_distrib]
  rw [hg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

private theorem div_divTwo (F : CoefficientFrame A ι) (D : A) (C : TwoCoeffs ι A)
    (hC : ∀ a b, C a b = -C b a) :
    F.div (fun a => F.R a D) (F.divTwo (fun a => F.R a D) C) = 0 := by
  let Q := weighted F (fun a => F.R a D)
  change (∑ b, Q b ((∑ a, Q a (C a b)) +
    (1 / 2 : ℝ) • ∑ a, ∑ l, F.c a l b • C a l)) = 0
  simp only [map_add, map_smul, map_sum, sum_add_distrib, ← smul_sum]
  have hswap : (∑ b, ∑ a, Q b (Q a (C a b))) =
      (1 / 2 : ℝ) • ∑ a, ∑ b, (Q b (Q a (C a b)) - Q a (Q b (C a b))) := by
    rw [sum_comm]
    apply half_alt_sum
    intro a b
    rw [hC b a, map_neg, map_neg]
  have hcomp : (∑ b, ∑ a, ∑ l, F.c a l b • Q b (C a l)) =
      ∑ a, ∑ b, ∑ l, F.c a b l • Q l (C a b) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hswap, hcomp]
  simp only [show ∀ a b f, Q b (Q a f) - Q a (Q b f) = -∑ l, F.c a b l • Q l f
    from weighted_comm F D, sum_neg_distrib, smul_neg, neg_add_cancel]

private theorem contract_twice (F : CoefficientFrame A ι) (W : A) (C : TwoCoeffs ι A)
    (hC : ∀ a b, C a b = -C b a) :
    (∑ b, F.R b W * ∑ a, F.R a W * C a b) = 0 := by
  simp only [mul_sum]
  let f := fun b a => F.R b W * (F.R a W * C a b)
  have h := half_alt_sum f f (fun a b => by dsimp [f]; rw [hC b a]; ring)
  simpa only [sub_self, sum_const_zero, smul_zero, f] using h

private theorem div_score_add (F : CoefficientFrame A ι) (s t X : ι → A) :
    F.div (fun a => s a + t a) X = F.div s X + ∑ a, t a * X a := by
  unfold CoefficientFrame.div
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

private theorem div_field_add (F : CoefficientFrame A ι) (s X Y : ι → A) :
    F.div s (fun a => X a + Y a) = F.div s X + F.div s Y := by
  unfold CoefficientFrame.div
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => by rw [map_add]; ring

theorem WedgeContraction.proof : WedgeContraction.Stmt := by
  intro A ι _ _ _ F D W C hC s E₁ E₂
  have hD := div_divTwo F D C hC
  have hW := contract_twice F W C hC
  refine ⟨hD, hW, ?_⟩
  let t := fun a => F.R a W
  have hshift (b : ι) :
      F.divTwo (fun a => s a + t a) C b = F.divTwo s C b + E₂ b := by
    unfold CoefficientFrame.divTwo
    rw [div_score_add]
    change (F.div s (fun a => C a b) + E₂ b) + _ = _
    abel
  have h := div_divTwo F (D + W) C hC
  change F.div (fun a => F.R a (D + W)) (F.divTwo (fun a => F.R a (D + W)) C) = 0 at h
  simp only [map_add] at h
  change F.div (fun a => s a + t a) (F.divTwo (fun a => s a + t a) C) = 0 at h
  rw [show F.divTwo (fun a => s a + t a) C = fun b => F.divTwo s C b + E₂ b from
      funext hshift, div_score_add, div_field_add] at h
  change F.div s (F.divTwo s C) + F.div s E₂ + (∑ a, t a * (F.divTwo s C a + E₂ a)) = 0 at h
  simp only [mul_add, sum_add_distrib] at h
  change F.div s (F.divTwo s C) + F.div s E₂ + (E₁ (F.divTwo s C) + E₁ E₂) = 0 at h
  rw [show F.div s (F.divTwo s C) = 0 from hD, show E₁ E₂ = 0 from hW,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem div_wedge (F : CoefficientFrame A ι) (s X Y : ι → A) (l : ι) :
    F.divTwo s (wedgeCoeffs X Y) l =
      F.div s X * Y l - F.div s Y * X l - F.bracket X Y l := by
  have hcorr :
      (1 / 2 : ℝ) • ∑ a, ∑ b, F.c a b l • wedgeCoeffs X Y a b =
        ∑ a, ∑ b, F.c a b l • (X a * Y b) := by
    simp only [wedgeCoeffs, smul_sub]
    symm
    apply half_alt_sum
    intro a b
    rw [F.c_antisymm b a l, neg_smul]
  have hdiv : F.div s (fun a => wedgeCoeffs X Y a l) =
      F.div s X * Y l - F.div s Y * X l - (F.along X (Y l) - F.along Y (X l)) := by
    simp only [CoefficientFrame.div, CoefficientFrame.along, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    simp only [wedgeCoeffs, map_sub, Derivation.leibniz, smul_eq_mul]
    ring
  rw [CoefficientFrame.divTwo, hcorr, hdiv, CoefficientFrame.bracket]
  abel

private theorem div_field_sub (F : CoefficientFrame A ι) (s X Y : ι → A) :
    F.div s (fun a => X a - Y a) = F.div s X - F.div s Y := by
  unfold CoefficientFrame.div
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [map_sub]; ring

private theorem div_field_mul (F : CoefficientFrame A ι) (s X : ι → A) (f : A) :
    F.div s (fun a => f * X a) = f * F.div s X - F.along X f := by
  simp only [CoefficientFrame.div, CoefficientFrame.along, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem WedgeBracket.proof : WedgeBracket.Stmt := by
  intro A ι _ _ _ F X Y D s
  refine ⟨div_wedge F s X Y, ?_⟩
  have hC : ∀ a b, wedgeCoeffs X Y a b = -wedgeCoeffs X Y b a := by
    intro a b
    simp only [wedgeCoeffs]
    abel
  have h := div_divTwo F D (wedgeCoeffs X Y) hC
  change F.div s (F.divTwo s (wedgeCoeffs X Y)) = 0 at h
  rw [funext (div_wedge F s X Y), div_field_sub, div_field_sub,
    div_field_mul, div_field_mul] at h
  rw [← sub_eq_zero.mp h]
  ring

end SigmaModel.Bg
