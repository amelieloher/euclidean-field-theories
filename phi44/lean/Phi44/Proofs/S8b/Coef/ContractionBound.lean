module

public import Phi44.Proofs.S8b.Coef.ProfileContraction
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the localized quartic contraction

The short line, the two profiles, and the external legs form a tree. Use half
of its exponential decay for the external distances and sum the remaining
weights one leaf at a time (paper line 2136).
-/

open Finset Real

namespace Phi44.Proofs

/-- The quartic contraction with separate data for each occurrence of a
profile and each external leg. -/
@[expose] public noncomputable def coef_quartic_mixed {κ η : Type*} [Fintype κ]
    (P₁ P₂ : (Fin 4 → κ) → ℝ) (J : Fin 4 → κ → η → ℝ)
    (G C : κ → κ → ℝ) (u : Fin 4 → η) : ℝ :=
  ∑ e, ∑ a, ∑ d, ∑ r, ∑ s, ∑ f, ∑ g, ∑ h,
    G a d * C r s * P₁ ![a, r, e, f] * P₂ ![d, s, g, h] *
      J 0 e (u 0) * J 1 f (u 1) * J 2 g (u 2) * J 3 h (u 3)

/-- Specializing the separate factors recovers the quartic contraction. -/
public theorem coef_quartic_mixed_same {κ η : Type*} [Fintype κ]
    (P : (Fin 4 → κ) → ℝ) (J : κ → η → ℝ) (G C : κ → κ → ℝ) (u : Fin 4 → η) :
    coef_quartic_mixed P P (fun _ => J) G C u =
      coef_quartic_contraction P J G C (u 0) (u 1) (u 2) (u 3) := by
  unfold coef_quartic_mixed coef_quartic_contraction coef_two_external
  have he (a r d s : κ) :
      G a d * C r s * (∑ e, ∑ f, P ![a, r, e, f] * J e (u 0) * J f (u 1)) *
        (∑ g, ∑ h, P ![d, s, g, h] * J g (u 2) * J h (u 3)) =
      ∑ e, ∑ f, ∑ g, ∑ h,
        G a d * C r s * P ![a, r, e, f] * P ![d, s, g, h] *
          J e (u 0) * J f (u 1) * J g (u 2) * J h (u 3) := by
    calc
      _ = (∑ e, ∑ f, G a d * C r s * (P ![a, r, e, f] * J e (u 0) * J f (u 1))) *
          (∑ g, ∑ h, P ![d, s, g, h] * J g (u 2) * J h (u 3)) := by
        simp_rw [← mul_sum]
      _ = _ := by
        rw [sum_mul]
        simp_rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro e _
        apply sum_congr rfl
        intro f _
        apply sum_congr rfl
        intro g _
        apply sum_congr rfl
        intro h _
        ring
  simp only [he]
  conv_rhs =>
    enter [2, a, 2, r, 2, d]
    rw [sum_comm]
  conv_rhs =>
    enter [2, a, 2, r]
    rw [sum_comm]
  conv_rhs =>
    enter [2, a]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

/-- Sum the eight edge weights of the contraction tree from its leaves. -/
public theorem coef_tree_row {κ : Type*} [Fintype κ]
    (E : κ → κ → ℝ) (S : ℝ) (hS : 0 ≤ S) (hE : ∀ x y, 0 ≤ E x y)
    (hr : ∀ x, ∑ y, E x y ≤ S) (o : κ) :
    (∑ e, ∑ a, ∑ d, ∑ r, ∑ s, ∑ f, ∑ g, ∑ h,
      E o e * E e a * E a d * E a r * E d s * E a f * E d g * E d h) ≤ S ^ 8 := by
  have leaf (A : ℝ) (hA : 0 ≤ A) (x : κ) : ∑ y, A * E x y ≤ A * S := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr x) hA
  have leafPow (A : ℝ) (hA : 0 ≤ A) (x : κ) (n : ℕ) :
      ∑ y, A * E x y * S ^ n ≤ A * S ^ (n + 1) := by
    rw [← sum_mul, pow_succ, mul_comm (S ^ n) S, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (leaf A hA x) (pow_nonneg hS _)
  have he (e a d r s f g : κ) : ∑ h,
      E o e * E e a * E a d * E a r * E d s * E a f * E d g * E d h ≤
        E o e * E e a * E a d * E a r * E d s * E a f * E d g * S :=
    leaf _ (by repeat first | apply mul_nonneg | exact hE _ _) _
  have h₁ (e a d r s f : κ) : ∑ g,
      E o e * E e a * E a d * E a r * E d s * E a f * E d g * S ≤
        E o e * E e a * E a d * E a r * E d s * E a f * S ^ 2 := by
    simpa only [pow_one] using leafPow _ (by repeat first | apply mul_nonneg | exact hE _ _) d 1
  have h₂ (e a d r s : κ) : ∑ f,
      E o e * E e a * E a d * E a r * E d s * E a f * S ^ 2 ≤
        E o e * E e a * E a d * E a r * E d s * S ^ 3 :=
    leafPow _ (by repeat first | apply mul_nonneg | exact hE _ _) a 2
  have h₃ (e a d r : κ) : ∑ s,
      E o e * E e a * E a d * E a r * E d s * S ^ 3 ≤ E o e * E e a * E a d * E a r * S ^ 4 :=
    leafPow _ (by repeat first | apply mul_nonneg | exact hE _ _) d 3
  have h₄ (e a d : κ) : ∑ r,
      E o e * E e a * E a d * E a r * S ^ 4 ≤ E o e * E e a * E a d * S ^ 5 :=
    leafPow _ (by repeat first | apply mul_nonneg | exact hE _ _) a 4
  have h₅ (e a : κ) : ∑ d,
      E o e * E e a * E a d * S ^ 5 ≤ E o e * E e a * S ^ 6 :=
    leafPow _ (by repeat first | apply mul_nonneg | exact hE _ _) a 5
  have h₆ (e : κ) : ∑ a, E o e * E e a * S ^ 6 ≤ E o e * S ^ 7 :=
    leafPow _ (by repeat first | apply mul_nonneg | exact hE _ _) e 6
  have h₇ : ∑ e, E o e * S ^ 7 ≤ S ^ 8 := by
    simpa only [one_mul] using leafPow 1 (by norm_num) o 7
  refine (sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun d _ =>
    sum_le_sum fun r _ => sum_le_sum fun s _ => sum_le_sum fun f _ =>
    sum_le_sum fun g _ => he e a d r s f g).trans ?_
  refine (sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun d _ =>
    sum_le_sum fun r _ => sum_le_sum fun s _ => sum_le_sum fun f _ => h₁ e a d r s f).trans ?_
  refine (sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun d _ =>
    sum_le_sum fun r _ => sum_le_sum fun s _ => h₂ e a d r s).trans ?_
  refine (sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun d _ =>
    sum_le_sum fun r _ => h₃ e a d r).trans ?_
  refine (sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun d _ => h₄ e a d).trans ?_
  exact (sum_le_sum fun e _ => sum_le_sum fun a _ => h₅ e a).trans
    ((sum_le_sum fun e _ => h₆ e).trans h₇)

/-- Exponential pointwise bounds on the short factors control the quartic
contraction in a weight anchored at any external leg. The long line needs
only a uniform entrywise bound. -/
public theorem coef_quartic_mixed_bound {κ η : Type*} [Fintype κ]
    (d : κ → κ → ℝ) (center : η → κ)
    (hd₀ : ∀ x y, 0 ≤ d x y) (hdS : ∀ x y, d x y = d y x)
    (hdT : ∀ x y z, d x z ≤ d x y + d y z)
    (P₁ P₂ : (Fin 4 → κ) → ℝ) (J : Fin 4 → κ → η → ℝ) (G C : κ → κ → ℝ)
    {α S U₁ U₂ U₃ U₄ : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (hU₃ : 0 ≤ U₃) (hU₄ : 0 ≤ U₄)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hrow : ∀ x, ∑ y, exp (-(α / 2) * d x y) ≤ S)
    (hp₁ : ∀ a r e f, |P₁ ![a, r, e, f]| ≤ U₁ * exp (-α * (d a r + d a e + d a f)))
    (hp₂ : ∀ a r e f, |P₂ ![a, r, e, f]| ≤ U₂ * exp (-α * (d a r + d a e + d a f)))
    (hJ : ∀ i z v, |J i z v| ≤ B i * exp (-α * d z (center v)))
    (hG : ∀ z z', |G z z'| ≤ U₃ * exp (-α * d z z'))
    (hC : ∀ z z', |C z z'| ≤ U₄)
    (u : Fin 4 → η) (j : Fin 4) :
    |coef_quartic_mixed P₁ P₂ J G C u| ≤
      U₁ * U₂ * U₃ * U₄ * (∏ i, B i) * S ^ 8 *
        exp (-(α / 16) * ∑ i, d (center (u j)) (center (u i))) := by
  let o i := center (u i)
  let E (x y : κ) := exp (-(α / 2) * d x y)
  let M := U₁ * U₂ * U₃ * U₄ * (∏ i, B i)
  let K := M * exp (-(α / 16) * ∑ i, d (o j) (o i))
  have hnn : 0 ≤ M := by
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ => hB i)
  have hK : 0 ≤ K := mul_nonneg hnn (exp_nonneg _)
  have hterm (e a w r s f g h : κ) :
      |G a w * C r s * P₁ ![a, r, e, f] * P₂ ![w, s, g, h] *
        J 0 e (u 0) * J 1 f (u 1) * J 2 g (u 2) * J 3 h (u 3)| ≤
        K * (E (o 0) e * E e a * E a w * E a r * E w s * E a f * E w g * E w h) := by
    let D := d a w + d a r + d a e + d a f + d w s + d w g + d w h +
      d e (o 0) + d f (o 1) + d g (o 2) + d h (o 3)
    let D' := d (o 0) e + d e a + d a w + d a r + d w s + d a f + d w g + d w h
    have hD' : D' ≤ D := by
      dsimp only [D, D']
      rw [hdS (o 0) e, hdS e a]
      linarith only [hd₀ f (o 1), hd₀ g (o 2), hd₀ h (o 3)]
    have hprox (i : Fin 4) : d a (o i) ≤ D := by
      fin_cases i
      · change d a (o 0) ≤ D
        dsimp only [D]
        linarith only [hdT a e (o 0), hd₀ a w, hd₀ a r, hd₀ a f, hd₀ w s,
          hd₀ w g, hd₀ w h, hd₀ f (o 1), hd₀ g (o 2), hd₀ h (o 3)]
      · change d a (o 1) ≤ D
        dsimp only [D]
        linarith only [hdT a f (o 1), hd₀ a w, hd₀ a r, hd₀ a e, hd₀ w s,
          hd₀ w g, hd₀ w h, hd₀ e (o 0), hd₀ g (o 2), hd₀ h (o 3)]
      · change d a (o 2) ≤ D
        dsimp only [D]
        linarith only [hdT a w (o 2), hdT w g (o 2), hd₀ a r, hd₀ a e, hd₀ a f,
          hd₀ w s, hd₀ w h, hd₀ e (o 0), hd₀ f (o 1), hd₀ h (o 3)]
      · change d a (o 3) ≤ D
        dsimp only [D]
        linarith only [hdT a w (o 3), hdT w h (o 3), hd₀ a r, hd₀ a e, hd₀ a f,
          hd₀ w s, hd₀ w g, hd₀ e (o 0), hd₀ f (o 1), hd₀ g (o 2)]
    have hdist i : d (o j) (o i) ≤ 2 * D := by
      have hh := hdT (o j) a (o i)
      rw [hdS (o j) a] at hh
      linarith only [hh, hprox i, hprox j]
    have hsum : ∑ i, d (o j) (o i) ≤ 8 * D := by
      rw [Fin.sum_univ_four]
      linarith only [hdist 0, hdist 1, hdist 2, hdist 3]
    have hw : exp (-α * D) ≤ exp (-(α / 16) * ∑ i, d (o j) (o i)) * exp (-(α / 2) * D') := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsum hα, mul_le_mul_of_nonneg_left hD' hα]
    simp only [abs_mul]
    calc
      _ ≤ U₃ * exp (-α * d a w) * U₄ *
          (U₁ * exp (-α * (d a r + d a e + d a f))) *
          (U₂ * exp (-α * (d w s + d w g + d w h))) *
          (B 0 * exp (-α * d e (o 0))) * (B 1 * exp (-α * d f (o 1))) *
          (B 2 * exp (-α * d g (o 2))) * (B 3 * exp (-α * d h (o 3))) := by
        have hb0 := hB 0
        have hb1 := hB 1
        have hb2 := hB 2
        have hb3 := hB 3
        gcongr <;> first
          | exact hG a w
          | exact hC r s
          | exact hp₁ a r e f
          | exact hp₂ w s g h
          | exact hJ 0 e (u 0)
          | exact hJ 1 f (u 1)
          | exact hJ 2 g (u 2)
          | exact hJ 3 h (u 3)
      _ = M * (exp (-α * d a w) * exp (-α * (d a r + d a e + d a f)) *
          exp (-α * (d w s + d w g + d w h)) * exp (-α * d e (o 0)) *
          exp (-α * d f (o 1)) * exp (-α * d g (o 2)) * exp (-α * d h (o 3))) := by
        dsimp only [M]
        rw [Fin.prod_univ_four]
        ring
      _ = M * exp (-α * D) := by
        simp only [← exp_add, D]
        congr 2
        ring
      _ ≤ M * (exp (-(α / 16) * ∑ i, d (o j) (o i)) * exp (-(α / 2) * D')) :=
        mul_le_mul_of_nonneg_left hw hnn
      _ = K * exp (-(α / 2) * D') := by rw [← mul_assoc]
      _ = _ := by
        dsimp only [E, D']
        simp only [← exp_add]
        congr 2
        ring
  let F (e a w r s f g h : κ) :=
    G a w * C r s * P₁ ![a, r, e, f] * P₂ ![w, s, g, h] *
      J 0 e (u 0) * J 1 f (u 1) * J 2 g (u 2) * J 3 h (u 3)
  let T (e a w r s f g h : κ) := E (o 0) e * E e a * E a w * E a r * E w s * E a f * E w g * E w h
  calc
    _ ≤ ∑ e, ∑ a, ∑ w, ∑ r, ∑ s, ∑ f, ∑ g, ∑ h, |F e a w r s f g h| := by
      unfold coef_quartic_mixed
      repeat' (apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro _ _)
      rfl
    _ ≤ ∑ e, ∑ a, ∑ w, ∑ r, ∑ s, ∑ f, ∑ g, ∑ h, K * T e a w r s f g h := by
      exact sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun w _ =>
        sum_le_sum fun r _ => sum_le_sum fun s _ => sum_le_sum fun f _ =>
        sum_le_sum fun g _ => sum_le_sum fun h _ => hterm e a w r s f g h
    _ = K * ∑ e, ∑ a, ∑ w, ∑ r, ∑ s, ∑ f, ∑ g, ∑ h, T e a w r s f g h := by
      simp only [mul_sum]
    _ ≤ K * S ^ 8 :=
      mul_le_mul_of_nonneg_left (coef_tree_row E S hS (fun _ _ => exp_nonneg _) hrow _) hK
    _ = _ := by dsimp only [M, K, o]; ring

end Phi44.Proofs
