module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite matrix identities and estimates used in Sections 7.1–7.4. -/

public section

open scoped Matrix
open Matrix

namespace Phi44.Proofs

theorem conjugationIdentity : ConjugationIdentity.Stmt := by
  intro X _ Θ ψ f hΘ
  let c (x y : X) := Θ x y * f x * f y
  let d (x y : X) := Real.cosh (ψ x - ψ y) - 1
  have hc (x y : X) : c y x = c x y := by
    dsimp [c]
    rw [hΘ.apply x y]
    ring
  have hd (x y : X) : d y x = d x y := by
    dsimp [d]
    rw [show ψ y - ψ x = -(ψ x - ψ y) by ring, Real.cosh_neg]
  have hd₀ (x y : X) : 0 ≤ d x y := sub_nonneg.mpr (Real.one_le_cosh _)
  have he : (∑ x, ∑ y, c x y * Real.exp (ψ x - ψ y)) =
      ∑ x, ∑ y, c x y * Real.exp (-(ψ x - ψ y)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hc, neg_sub]
  constructor
  · have hleft : (fun x => Real.exp (ψ x) * f x) ⬝ᵥ
        (Θ *ᵥ fun x => Real.exp (-ψ x) * f x) =
        ∑ x, ∑ y, c x y * Real.exp (ψ x - ψ y) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      dsimp [c]
      rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
      ring
    rw [hleft]
    have hright : f ⬝ᵥ (Θ *ᵥ f) + ∑ x, ∑ y, c x y * d x y =
        ∑ x, ∑ y, c x y * Real.cosh (ψ x - ψ y) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      dsimp [c, d]
      ring
    change _ = f ⬝ᵥ (Θ *ᵥ f) + ∑ x, ∑ y, c x y * d x y
    rw [hright]
    simp only [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [← he]
    ring
  · let w (x y : X) := |Θ x y| * d x y
    have hw (x y : X) : w y x = w x y := by
      dsimp [w]
      rw [hΘ.apply x y, hd]
    have hswap : (∑ x, ∑ y, w x y * f y ^ 2) = ∑ x, ∑ y, w x y * f x ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [hw]
    have hpoint (x y : X) :
        -(w x y * f x ^ 2 + w x y * f y ^ 2) / 2 ≤ c x y * d x y := by
      have hy : 2 * |f x * f y| ≤ f x ^ 2 + f y ^ 2 := by
        rw [abs_mul]
        nlinarith only [sq_nonneg (|f x| - |f y|), sq_abs (f x), sq_abs (f y)]
      have hz := mul_le_mul_of_nonneg_left hy
        (show 0 ≤ w x y from mul_nonneg (abs_nonneg _) (hd₀ x y))
      have ht := mul_le_mul_of_nonneg_right (neg_abs_le (c x y)) (hd₀ x y)
      have ha : |c x y| * d x y = w x y * |f x * f y| := by
        rw [show c x y = Θ x y * (f x * f y) by simp only [c, mul_assoc], abs_mul]
        dsimp [w]
        ring
      rw [neg_mul, ha] at ht
      linarith only [hz, ht]
    have hs : (∑ x, ∑ y, -(w x y * f x ^ 2 + w x y * f y ^ 2) / 2) ≤
        ∑ x, ∑ y, c x y * d x y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpoint x y
    simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, hswap] at hs
    change - ∑ x, f x ^ 2 * ∑ y, w x y ≤ ∑ x, ∑ y, c x y * d x y
    simp only [Finset.mul_sum]
    simp_rw [mul_comm (f _ ^ 2)]
    linarith only [hs]

theorem schurTest : SchurTest.Stmt := by
  intro X Y _ _ A p q α β hp hq hrow hcol f g
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [dotProduct]
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · simp [dotProduct, mulVec]
  have hα : 0 ≤ α :=
    nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun y _ =>
      mul_nonneg (abs_nonneg (A x₀ y)) (hq y).le).trans (hrow x₀)) (hp x₀)
  have hβ : 0 ≤ β :=
    nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun x _ =>
      mul_nonneg (abs_nonneg (A x y₀)) (hp x).le).trans (hcol y₀)) (hq y₀)
  let U (x : X) (y : Y) := |A x y| * q y * (f x ^ 2 / p x)
  let V (x : X) (y : Y) := |A x y| * p x * (g y ^ 2 / q y)
  have hU (x : X) (y : Y) : 0 ≤ U x y := by dsimp [U]; exact mul_nonneg (mul_nonneg (abs_nonneg _) (hq y).le) (div_nonneg (sq_nonneg _) (hp x).le)
  have hV (x : X) (y : Y) : 0 ≤ V x y := by dsimp [V]; exact mul_nonneg (mul_nonneg (abs_nonneg _) (hp x).le) (div_nonneg (sq_nonneg _) (hq y).le)
  have hprod (x : X) (y : Y) :
      Real.sqrt (U x y) * Real.sqrt (V x y) = |f x * (A x y * g y)| := by
    rw [← Real.sqrt_mul (hU x y)]
    have h : U x y * V x y = (f x * (A x y * g y)) ^ 2 := by
      dsimp [U, V]
      field_simp [(hp x).ne', (hq y).ne']
      rw [sq_abs]
      ring
    rw [h, Real.sqrt_sq_eq_abs]
  have hUs : (∑ x, ∑ y, U x y) ≤ α * ∑ x, f x ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [U]
    rw [← Finset.sum_mul]
    calc
      _ ≤ (α * p x) * (f x ^ 2 / p x) :=
        mul_le_mul_of_nonneg_right (hrow x) (div_nonneg (sq_nonneg _) (hp x).le)
      _ = _ := by field_simp [(hp x).ne']
  have hVs : (∑ x, ∑ y, V x y) ≤ β * ∑ y, g y ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    dsimp only [V]
    rw [← Finset.sum_mul]
    calc
      _ ≤ (β * q y) * (g y ^ 2 / q y) :=
        mul_le_mul_of_nonneg_right (hcol y) (div_nonneg (sq_nonneg _) (hq y).le)
      _ = _ := by field_simp [(hq y).ne']
  have hcs := Real.sum_sqrt_mul_sqrt_le (ι := X × Y) Finset.univ
    (fun z => hU z.1 z.2) (fun z => hV z.1 z.2)
  simp only [Fintype.sum_prod_type, hprod] at hcs
  calc
    |f ⬝ᵥ (A *ᵥ g)| ≤ ∑ x, ∑ y, |f x * (A x y * g y)| := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := hcs
    _ ≤ Real.sqrt (α * ∑ x, f x ^ 2) * Real.sqrt (β * ∑ y, g y ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hUs) (Real.sqrt_le_sqrt hVs)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hα, Real.sqrt_mul hβ, Real.sqrt_mul hα]; ring

theorem completingSquare : CompletingSquare.Stmt := by
  intro X _ _ A D g hA hB
  let B := A + D
  let v := A⁻¹ *ᵥ g
  let z := B⁻¹ *ᵥ g
  have hv : A *ᵥ v = g := by
    dsimp only [v]
    rw [mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), one_mulVec]
  have hz : B *ᵥ z = g := by
    dsimp only [z]
    rw [mulVec_mulVec, B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hB.isUnit), one_mulVec]
  have hsymA (u w : X → ℝ) : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ u) := by
    simpa using hA.isHermitian.star_dotProduct_mulVec_comm u w
  have hsymB (u w : X → ℝ) : u ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (B *ᵥ u) := by
    simpa using hB.isHermitian.star_dotProduct_mulVec_comm u w
  have hcomplete (u : X → ℝ) :
      u ⬝ᵥ (D *ᵥ u) + (u - v) ⬝ᵥ (A *ᵥ (u - v)) =
        (u - z) ⬝ᵥ (B *ᵥ (u - z)) + g ⬝ᵥ (v - z) := by
    have hadd : u ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (D *ᵥ u) := by
      dsimp only [B]
      rw [add_mulVec, dotProduct_add]
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hsymA v u, hsymB z u, hv, hz,
      hadd, dotProduct_comm v g, dotProduct_comm z g]
    ring
  have hvalue : z ⬝ᵥ (D *ᵥ z) + (z - v) ⬝ᵥ (A *ᵥ (z - v)) = g ⬝ᵥ (v - z) := by
    simpa using hcomplete z
  constructor
  · intro u
    change z ⬝ᵥ (D *ᵥ z) + (z - v) ⬝ᵥ (A *ᵥ (z - v)) ≤
      u ⬝ᵥ (D *ᵥ u) + (u - v) ⬝ᵥ (A *ᵥ (u - v))
    rw [hvalue, hcomplete]
    have hnonneg : 0 ≤ (u - z) ⬝ᵥ (B *ᵥ (u - z)) := by
      simpa using hB.posSemidef.dotProduct_mulVec_nonneg (u - z)
    exact le_add_of_nonneg_left hnonneg
  · rw [sub_mulVec]
    exact hvalue

end Phi44.Proofs
