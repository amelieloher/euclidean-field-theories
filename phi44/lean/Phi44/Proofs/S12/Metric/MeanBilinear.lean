module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Real.Sqrt

/-!
# Bilinear bounds for the mean recursion

A symmetric quadratic-form bound controls mixed test vectors by
polarization. This lets the mean-Hessian estimate of paper line 3990
be used inside the products in (3912).
-/

open Matrix Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-- Polarize the two-sided quadratic-form bound by applying it to the
sum and difference of the two test vectors, then balance their sizes. -/
public theorem metric_bilinear_of_quadratic (P : Matrix X X ℝ) (hP : P.IsSymm)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ v, |v ⬝ᵥ (P *ᵥ v)| ≤ A * ∑ x, v x ^ 2)
    (u v : X → ℝ) :
    |u ⬝ᵥ (P *ᵥ v)| ≤ A * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
  have hpol (f g : X → ℝ) :
      |f ⬝ᵥ (P *ᵥ g)| ≤ A / 2 * ((∑ x, f x ^ 2) + ∑ x, g x ^ 2) := by
    have hh₁ := h (f + g)
    have hh₂ := h (f - g)
    have he : (f + g) ⬝ᵥ (P *ᵥ (f + g)) - (f - g) ⬝ᵥ (P *ᵥ (f - g)) =
        4 * (f ⬝ᵥ (P *ᵥ g)) := by
      simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
        dotProduct_sub, hP.dotProduct_mulVec_comm (x := g) (y := f)]
      ring
    have hs : (∑ x, (f + g) x ^ 2) + (∑ x, (f - g) x ^ 2) =
        2 * ((∑ x, f x ^ 2) + ∑ x, g x ^ 2) := by
      simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    obtain ⟨hl₁, hu₁⟩ := abs_le.mp hh₁
    obtain ⟨hl₂, hu₂⟩ := abs_le.mp hh₂
    have hs' := congrArg (A * ·) hs
    apply abs_le.mpr
    constructor <;> nlinarith only [hl₁, hl₂, hu₁, hu₂, he, hs']
  let df := ∑ x, u x ^ 2
  let dg := ∑ x, v x ^ 2
  have hdf : 0 ≤ df := sum_nonneg fun _ _ => sq_nonneg _
  have hdg : 0 ≤ dg := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hf : √df = 0
  · have hs : df = 0 := by
      have hh := sq_sqrt hdf
      rw [hf, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
      exact hh.symm
    have hzero : u = 0 := by
      funext i
      have hi : u i ^ 2 ≤ df :=
        single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)
      rw [hs] at hi
      have hi' := le_antisymm hi (sq_nonneg _)
      simpa only [Pi.zero_apply, sq_eq_zero_iff] using hi'
    rw [hzero, zero_dotProduct, abs_zero]
    positivity
  by_cases hg : √dg = 0
  · have hs : dg = 0 := by
      have hh := sq_sqrt hdg
      rw [hg, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
      exact hh.symm
    have hzero : v = 0 := by
      funext i
      have hi : v i ^ 2 ≤ dg :=
        single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)
      rw [hs] at hi
      have hi' := le_antisymm hi (sq_nonneg _)
      simpa only [Pi.zero_apply, sq_eq_zero_iff] using hi'
    rw [hzero, mulVec_zero, dotProduct_zero, abs_zero]
    positivity
  have hp : 0 < √df * √dg :=
    mul_pos (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hf)) (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hg))
  have he := hpol (√dg • u) (√df • v)
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, abs_mul,
    abs_of_nonneg (sqrt_nonneg _), Pi.smul_apply, mul_pow, ← mul_sum, sq_sqrt hdf,
    sq_sqrt hdg] at he
  change _ ≤ A * √df * √dg
  apply le_of_mul_le_mul_left _ hp
  have hprod : (√df * √dg) ^ 2 = df * dg := by rw [mul_pow, sq_sqrt hdf, sq_sqrt hdg]
  change √df * (√dg * |u ⬝ᵥ P *ᵥ v|) ≤ A / 2 * (dg * df + df * dg) at he
  rw [show (√df * √dg) * (A * √df * √dg) = A * (√df * √dg) ^ 2 by ring, hprod]
  nlinarith only [he]

/-- A bilinear bound controls the Euclidean size of a matrix-vector
product, including the zero case. -/
public theorem metric_mulVec_size (P : Matrix X Y ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ u v, |u ⬝ᵥ (P *ᵥ v)| ≤ A * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))
    (v : Y → ℝ) : √(∑ x, (P *ᵥ v) x ^ 2) ≤ A * √(∑ y, v y ^ 2) := by
  let w := P *ᵥ v
  let s := √(∑ x, w x ^ 2)
  have hq : w ⬝ᵥ w = s ^ 2 := by
    rw [show s ^ 2 = ∑ x, w x ^ 2 from sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [dotProduct, sq]
  have hh := h w v
  change |w ⬝ᵥ w| ≤ A * s * √(∑ y, v y ^ 2) at hh
  rw [hq, abs_of_nonneg (sq_nonneg _), mul_comm A s, mul_assoc s A] at hh
  change s ≤ _
  by_cases hs : s = 0
  · rw [hs]
    positivity
  · rw [sq] at hh
    exact le_of_mul_le_mul_left hh (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hs))

/-- Compose two bilinear estimates. All constants are ordinary real
bounds and may therefore be chosen before the torus size. -/
public theorem metric_bilinear_mul [Fintype Z] (P : Matrix X Y ℝ) (Q : Matrix Y Z ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : ∀ u v, |u ⬝ᵥ (P *ᵥ v)| ≤ A * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))
    (hQ : ∀ u v, |u ⬝ᵥ (Q *ᵥ v)| ≤ B * √(∑ y, u y ^ 2) * √(∑ z, v z ^ 2))
    (u : X → ℝ) (v : Z → ℝ) :
    |u ⬝ᵥ ((P * Q) *ᵥ v)| ≤ (A * B) * √(∑ x, u x ^ 2) * √(∑ z, v z ^ 2) := by
  rw [← mulVec_mulVec]
  refine (hP u (Q *ᵥ v)).trans ((mul_le_mul_of_nonneg_left (metric_mulVec_size Q hB hQ v)
    (mul_nonneg hA (sqrt_nonneg _))).trans_eq ?_)
  ring

end Phi44.Proofs
