module

public import Phi44.Proofs.S8b.Coef.CubicContraction
import Phi44.Proofs.S8b.Coef.ContractionBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the factors in a cubic contraction

After factoring out the exponential weights, a product difference is
bounded by changing one factor at a time. The remaining eight edge
weights form the same summable tree as for the quartic contraction
(paper lines 2136–2140).
-/

open Finset Real

namespace Phi44.Proofs

private theorem coef_weighted_product_diff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F G d : ι → ℝ) {a U ε : ℝ} (hU : 1 ≤ U) (hε : 0 ≤ ε)
    (hF : ∀ i, |F i| ≤ U * exp (-a * d i))
    (hG : ∀ i, |G i| ≤ U * exp (-a * d i))
    (hD : ∀ i, |F i - G i| ≤ ε * exp (-a * d i)) :
    |(∏ i ∈ s, F i) - ∏ i ∈ s, G i| ≤
      (s.card : ℝ) * U ^ s.card * ε * exp (-a * ∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, sum_insert hi]
    have hGprod : |∏ j ∈ s, G j| ≤ U ^ s.card * exp (-a * ∑ j ∈ s, d j) := by
      rw [abs_prod]
      refine (prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hG j)).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_sum, ← mul_sum]
    rw [show F i * (∏ j ∈ s, F j) - G i * (∏ j ∈ s, G j) =
        F i * ((∏ j ∈ s, F j) - ∏ j ∈ s, G j) + (F i - G i) * ∏ j ∈ s, G j by ring]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    refine (add_le_add (mul_le_mul (hF i) ih (abs_nonneg _) (by positivity))
      (mul_le_mul (hD i) hGprod (abs_nonneg _) (by positivity))).trans ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_add (-a), exp_add]
    nlinarith only [show 0 ≤ (U - 1) * U ^ s.card * ε * exp (-a * d i) * exp (-a * ∑ j ∈ s, d j) by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hU) (by positivity))
        hε) (exp_nonneg _)) (exp_nonneg _)]

private theorem coef_cubic_contraction_reindex {κ η : Type*} [Fintype κ]
    (P : (Fin 4 → κ) → ℝ) (J : κ → η → ℝ)
    (G C C' : κ → κ → ℝ) (u v : η) :
    coef_cubic_contraction P P J J G C C' u v =
      ∑ e, ∑ a, ∑ d, ∑ r, ∑ s, ∑ f, ∑ g, ∑ h,
        G a d * C r s * C' f g * P ![a, r, f, e] * P ![d, s, g, h] * J e u * J h v := by
  unfold coef_cubic_contraction coef_one_external
  simp only [Fintype.sum_prod_type, sum_mul, mul_sum]
  have H (a d r s f g e h : κ) :
      G a d * C r s * C' f g * (P ![a, r, f, e] * J e u) * (P ![d, s, g, h] * J h v) =
        G a d * C r s * C' f g * P ![a, r, f, e] * P ![d, s, g, h] * J e u * J h v := by ring
  -- Bring the external index at the root of the tree to the outside.
  conv_lhs =>
    enter [2, a, 2, d, 2, r, 2, s, 2, f, 2, g]
    rw [sum_comm]
  simp only [H]
  conv_lhs =>
    enter [2, a, 2, d, 2, r, 2, s, 2, f]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a, 2, d, 2, r, 2, s]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a, 2, d, 2, r]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a, 2, d]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [sum_comm]
  rw [sum_comm]

private theorem coef_eightfold_abs_dom {κ : Type*} [Fintype κ]
    (F G : κ → κ → κ → κ → κ → κ → κ → κ → ℝ)
    (h : ∀ a b c d e f g j, |F a b c d e f g j| ≤ G a b c d e f g j) :
    |∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, ∑ j, F a b c d e f g j| ≤
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, ∑ j, G a b c d e f g j := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h a b c d e f g j)

/-- Consecutive cubic contractions have a pointwise exponential comparison.
Both long lines are measured only by their suprema. -/
public theorem coef_cubic_contraction_difference {κ η : Type*} [Fintype κ]
    (d : κ → κ → ℝ) (center : η → κ)
    (hd₀ : ∀ x y, 0 ≤ d x y) (hdS : ∀ x y, d x y = d y x)
    (hdT : ∀ x y z, d x z ≤ d x y + d y z)
    (P P' : (Fin 4 → κ) → ℝ) (J J' : κ → η → ℝ) (G G' C C' D D' : κ → κ → ℝ)
    {α S U δ : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S) (hU : 1 ≤ U) (hδ : 0 ≤ δ)
    (hrow : ∀ x, ∑ y, exp (-(α / 2) * d x y) ≤ S)
    (hp : ∀ a r f e, |P ![a, r, f, e]| ≤ U * exp (-α * (d a r + d a f + d a e)))
    (hp' : ∀ a r f e, |P' ![a, r, f, e]| ≤ U * exp (-α * (d a r + d a f + d a e)))
    (hP : ∀ a r f e, |(P - P') ![a, r, f, e]| ≤ δ * exp (-α * (d a r + d a f + d a e)))
    (hj : ∀ z v, |J z v| ≤ U * exp (-α * d z (center v)))
    (hj' : ∀ z v, |J' z v| ≤ U * exp (-α * d z (center v)))
    (hJ : ∀ z v, |(J - J') z v| ≤ δ * exp (-α * d z (center v)))
    (hg : ∀ z z', |G z z'| ≤ U * exp (-α * d z z'))
    (hg' : ∀ z z', |G' z z'| ≤ U * exp (-α * d z z'))
    (hG : ∀ z z', |(G - G') z z'| ≤ δ * exp (-α * d z z'))
    (hc : ∀ z z', |C z z'| ≤ U) (hc' : ∀ z z', |C' z z'| ≤ U) (hC : ∀ z z', |(C - C') z z'| ≤ δ)
    (hℓ : ∀ z z', |D z z'| ≤ U) (hℓ' : ∀ z z', |D' z z'| ≤ U) (hD : ∀ z z', |(D - D') z z'| ≤ δ)
    (u v : η) :
    |coef_cubic_contraction P P J J G C D u v - coef_cubic_contraction P' P' J' J' G' C' D' u v| ≤
      7 * U ^ 7 * δ * S ^ 8 * exp (-(α / 2) * d (center u) (center v)) := by
  let o := center u
  let p := center v
  let E (x y : κ) := exp (-(α / 2) * d x y)
  let K := 7 * U ^ 7 * δ * exp (-(α / 2) * d o p)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hterm (e a z r s f g h : κ) :
      |G a z * C r s * D f g * P ![a, r, f, e] * P ![z, s, g, h] * J e u * J h v -
       G' a z * C' r s * D' f g * P' ![a, r, f, e] * P' ![z, s, g, h] * J' e u * J' h v| ≤
        K * (E o e * E e a * E a z * E a r * E z s * E a f * E z g * E z h) := by
    let V : Fin 7 → ℝ := ![G a z, C r s, D f g, P ![a, r, f, e], P ![z, s, g, h], J e u, J h v]
    let V' : Fin 7 → ℝ := ![G' a z, C' r s, D' f g, P' ![a, r, f, e], P' ![z, s, g, h], J' e u, J' h v]
    let w : Fin 7 → ℝ := ![d a z, 0, 0, d a r + d a f + d a e, d z s + d z g + d z h, d e o, d h p]
    have hV (i : Fin 7) : |V i| ≤ U * exp (-α * w i) := by
      fin_cases i
      · exact hg _ _
      · change |C r s| ≤ U * exp (-α * 0)
        simpa only [mul_zero, exp_zero, mul_one] using hc r s
      · change |D f g| ≤ U * exp (-α * 0)
        simpa only [mul_zero, exp_zero, mul_one] using hℓ f g
      · exact hp _ _ _ _
      · exact hp _ _ _ _
      · exact hj _ _
      · exact hj _ _
    have hV' (i : Fin 7) : |V' i| ≤ U * exp (-α * w i) := by
      fin_cases i
      · exact hg' _ _
      · change |C' r s| ≤ U * exp (-α * 0)
        simpa only [mul_zero, exp_zero, mul_one] using hc' r s
      · change |D' f g| ≤ U * exp (-α * 0)
        simpa only [mul_zero, exp_zero, mul_one] using hℓ' f g
      · exact hp' _ _ _ _
      · exact hp' _ _ _ _
      · exact hj' _ _
      · exact hj' _ _
    have hVd (i : Fin 7) : |V i - V' i| ≤ δ * exp (-α * w i) := by
      fin_cases i
      · exact hG _ _
      · change |(C - C') r s| ≤ δ * exp (-α * 0)
        simpa only [mul_zero, exp_zero, mul_one] using hC r s
      · change |(D - D') f g| ≤ δ * exp (-α * 0)
        simpa only [mul_zero, exp_zero, mul_one] using hD f g
      · exact hP _ _ _ _
      · exact hP _ _ _ _
      · exact hJ _ _
      · exact hJ _ _
    have H := coef_weighted_product_diff univ V V' w hU hδ hV hV' hVd
    simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat] at H
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one] at H
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one] at H
    change |G a z * (C r s * (D f g * (P ![a, r, f, e] * (P ![z, s, g, h] * (J e u * J h v))))) -
      G' a z * (C' r s * (D' f g * (P' ![a, r, f, e] * (P' ![z, s, g, h] * (J' e u * J' h v)))))| ≤
        7 * U ^ 7 * δ * exp (-α * ∑ i, w i) at H
    have H₀ :
        |G a z * C r s * D f g * P ![a, r, f, e] * P ![z, s, g, h] * J e u * J h v -
          G' a z * C' r s * D' f g * P' ![a, r, f, e] * P' ![z, s, g, h] * J' e u * J' h v| ≤
          7 * U ^ 7 * δ * exp (-α * ∑ i, w i) := by
      convert H using 2; ring
    let T := d o e + d e a + d a z + d a r + d z s + d a f + d z g + d z h
    have hpath : d o p ≤ T + d h p := by
      dsimp only [T]
      linarith only [hdT o e p, hdT e a p, hdT a z p, hdT z h p,
        hd₀ a r, hd₀ z s, hd₀ a f, hd₀ z g]
    have hW : (∑ i, w i) = T + d h p := by
      simp only [Fin.sum_univ_succ, w, Matrix.cons_val_zero, Matrix.cons_val_succ, T, hdS e a, hdS e o]
      ring
    refine H₀.trans ?_
    calc
      _ ≤ 7 * U ^ 7 * δ * exp (-(α / 2) * d o p + -(α / 2) * T) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
          rw [hW]
          nlinarith only [mul_le_mul_of_nonneg_left hpath hα, mul_nonneg hα (hd₀ h p)])) (by positivity)
      _ = _ := by
        dsimp only [K, E, T]
        simp only [mul_add, exp_add]
        ring
  rw [coef_cubic_contraction_reindex, coef_cubic_contraction_reindex]
  simp_rw [← sum_sub_distrib]
  have Hsum := coef_tree_row E S hS (fun _ _ => exp_nonneg _) hrow o
  let Fdiff (e a z r s f g h : κ) :=
    G a z * C r s * D f g * P ![a, r, f, e] * P ![z, s, g, h] * J e u * J h v -
    G' a z * C' r s * D' f g * P' ![a, r, f, e] * P' ![z, s, g, h] * J' e u * J' h v
  let T (e a z r s f g h : κ) := E o e * E e a * E a z * E a r * E z s * E a f * E z g * E z h
  have H := coef_eightfold_abs_dom Fdiff (fun e a z r s f g h => K * T e a z r s f g h) hterm
  calc
    _ ≤ _ := H
    _ = K * (∑ e, ∑ a, ∑ z, ∑ r, ∑ s, ∑ f, ∑ g, ∑ h, T e a z r s f g h) := by
      simp only [← mul_sum]
    _ ≤ K * S ^ 8 := mul_le_mul_of_nonneg_left Hsum hK
    _ = _ := by dsimp only [K, o, p]; ring

end Phi44.Proofs
