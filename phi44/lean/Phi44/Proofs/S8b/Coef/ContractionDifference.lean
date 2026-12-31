module

public import Phi44.Proofs.S8b.Coef.ContractionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the factors in a quartic contraction

Change the two profiles, the four legs and the short and long lines one at
a time. Each term then contains exactly one difference (paper line 2136).
-/

open Finset Real

namespace Phi44.Proofs

private theorem coef_abs_add8 (f : Fin 8 → ℝ) (K : ℝ)
    (h : ∀ i, |f i| ≤ K) : |∑ i, f i| ≤ 8 * K := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  simp

private noncomputable def coef_sum8 {κ : Type*} [Fintype κ]
    (f : κ → κ → κ → κ → κ → κ → κ → κ → ℝ) : ℝ :=
  ∑ e, ∑ a, ∑ d, ∑ r, ∑ s, ∑ f', ∑ g, ∑ h, f e a d r s f' g h

private theorem coef_sum8_add {κ : Type*} [Fintype κ]
    (f g : κ → κ → κ → κ → κ → κ → κ → κ → ℝ) :
    coef_sum8 f + coef_sum8 g = coef_sum8 (fun a b c d e j k l =>
      f a b c d e j k l + g a b c d e j k l) := by
  simp only [coef_sum8, sum_add_distrib]

private theorem coef_sum8_sub {κ : Type*} [Fintype κ]
    (f g : κ → κ → κ → κ → κ → κ → κ → κ → ℝ) :
    coef_sum8 f - coef_sum8 g = coef_sum8 (fun a b c d e j k l =>
      f a b c d e j k l - g a b c d e j k l) := by
  simp only [coef_sum8, sum_sub_distrib]

private theorem coef_mixed_as_sum {κ η : Type*} [Fintype κ]
    (P₁ P₂ : (Fin 4 → κ) → ℝ) (J₀ J₁ J₂ J₃ : κ → η → ℝ)
    (G C : κ → κ → ℝ) (u : Fin 4 → η) :
    coef_quartic_mixed P₁ P₂ ![J₀, J₁, J₂, J₃] G C u =
      coef_sum8 (fun e a d r s f g h => G a d * C r s * P₁ ![a, r, e, f] * P₂ ![d, s, g, h] *
        J₀ e (u 0) * J₁ f (u 1) * J₂ g (u 2) * J₃ h (u 3)) := rfl

private theorem coef_mixed_telescope {κ η : Type*} [Fintype κ]
    (P P' : (Fin 4 → κ) → ℝ) (J J' : κ → η → ℝ) (G G' C C' : κ → κ → ℝ)
    (u : Fin 4 → η) :
    let F (A A' : (Fin 4 → κ) → ℝ) (H₀ H₁ H₂ H₃ : κ → η → ℝ) (L L' : κ → κ → ℝ) :=
      coef_quartic_mixed A A' ![H₀, H₁, H₂, H₃] L L' u
    F P P J J J J G C - F P' P' J' J' J' J' G' C' =
      F (P - P') P J J J J G C +
      F P' (P - P') J J J J G C +
      F P' P' (J - J') J J J G C +
      F P' P' J' (J - J') J J G C +
      F P' P' J' J' (J - J') J G C +
      F P' P' J' J' J' (J - J') G C +
      F P' P' J' J' J' J' (G - G') C +
      F P' P' J' J' J' J' G' (C - C') := by
  dsimp only
  simp only [coef_mixed_as_sum, coef_sum8_add, coef_sum8_sub]
  congr 1
  funext e a d r s f g h
  simp only [Pi.sub_apply]
  ring

/-- Substituting perturbed factors in one arrangement of the quartic
contraction preserves the exponential weight and costs the product of the
seven undifferenced bounds times the perturbation bound. -/
public theorem coef_quartic_contraction_difference {κ η : Type*} [Fintype κ]
    (d : κ → κ → ℝ) (center : η → κ)
    (hd₀ : ∀ x y, 0 ≤ d x y) (hdS : ∀ x y, d x y = d y x)
    (hdT : ∀ x y z, d x z ≤ d x y + d y z)
    (P P' : (Fin 4 → κ) → ℝ) (J J' : κ → η → ℝ) (G G' C C' : κ → κ → ℝ)
    {α S U δ : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S) (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    (hrow : ∀ x, ∑ y, exp (-(α / 2) * d x y) ≤ S)
    (hp : ∀ a r e f, |P ![a, r, e, f]| ≤ U * exp (-α * (d a r + d a e + d a f)))
    (hp' : ∀ a r e f, |P' ![a, r, e, f]| ≤ U * exp (-α * (d a r + d a e + d a f)))
    (hP : ∀ a r e f, |(P - P') ![a, r, e, f]| ≤ δ * exp (-α * (d a r + d a e + d a f)))
    (hj : ∀ z v, |J z v| ≤ U * exp (-α * d z (center v)))
    (hj' : ∀ z v, |J' z v| ≤ U * exp (-α * d z (center v)))
    (hJ : ∀ z v, |(J - J') z v| ≤ δ * exp (-α * d z (center v)))
    (hg : ∀ z z', |G z z'| ≤ U * exp (-α * d z z'))
    (hg' : ∀ z z', |G' z z'| ≤ U * exp (-α * d z z'))
    (hG : ∀ z z', |(G - G') z z'| ≤ δ * exp (-α * d z z'))
    (hc : ∀ z z', |C z z'| ≤ U)
    (hC : ∀ z z', |(C - C') z z'| ≤ δ)
    (u : Fin 4 → η) (j : Fin 4) :
    |coef_quartic_contraction P J G C (u 0) (u 1) (u 2) (u 3) -
      coef_quartic_contraction P' J' G' C' (u 0) (u 1) (u 2) (u 3)| ≤
        8 * U ^ 7 * δ * S ^ 8 * exp (-(α / 16) * ∑ i, d (center (u j)) (center (u i))) := by
  let W := S ^ 8 * exp (-(α / 16) * ∑ i, d (center (u j)) (center (u i)))
  let F (A A' : (Fin 4 → κ) → ℝ) (H₀ H₁ H₂ H₃ : κ → η → ℝ)
      (L L' : κ → κ → ℝ) :=
    coef_quartic_mixed A A' ![H₀, H₁, H₂, H₃] L L' u
  let t (i : Fin 8) := ![
    F (P - P') P J J J J G C,
    F P' (P - P') J J J J G C,
    F P' P' (J - J') J J J G C,
    F P' P' J' (J - J') J J G C,
    F P' P' J' J' (J - J') J G C,
    F P' P' J' J' J' (J - J') G C,
    F P' P' J' J' J' J' (G - G') C,
    F P' P' J' J' J' J' G' (C - C')] i
  have htel : F P P J J J J G C - F P' P' J' J' J' J' G' C' = ∑ i, t i := by
    rw [Fin.sum_univ_eight]
    exact coef_mixed_telescope P P' J J' G G' C C' u
  have hgeneral (A A' : (Fin 4 → κ) → ℝ) (H₀ H₁ H₂ H₃ : κ → η → ℝ) (L L' : κ → κ → ℝ)
      (p p' v₀ v₁ v₂ v₃ g c : ℝ)
      (h0 : 0 ≤ p) (h1 : 0 ≤ p') (h2 : 0 ≤ v₀) (h3 : 0 ≤ v₁)
      (h4 : 0 ≤ v₂) (h5 : 0 ≤ v₃) (h6 : 0 ≤ g) (h7 : 0 ≤ c)
      (ha : ∀ a r e f, |A ![a, r, e, f]| ≤ p * exp (-α * (d a r + d a e + d a f)))
      (ha' : ∀ a r e f, |A' ![a, r, e, f]| ≤ p' * exp (-α * (d a r + d a e + d a f)))
      (h₀ : ∀ z v, |H₀ z v| ≤ v₀ * exp (-α * d z (center v)))
      (h₁ : ∀ z v, |H₁ z v| ≤ v₁ * exp (-α * d z (center v)))
      (h₂ : ∀ z v, |H₂ z v| ≤ v₂ * exp (-α * d z (center v)))
      (h₃ : ∀ z v, |H₃ z v| ≤ v₃ * exp (-α * d z (center v)))
      (hl : ∀ z z', |L z z'| ≤ g * exp (-α * d z z'))
      (hl' : ∀ z z', |L' z z'| ≤ c) :
      |F A A' H₀ H₁ H₂ H₃ L L'| ≤ p * p' * g * c * (v₀ * v₁ * v₂ * v₃) * W := by
    have hv (i : Fin 4) : 0 ≤ (![v₀, v₁, v₂, v₃] : Fin 4 → ℝ) i := by
      fin_cases i <;> first | exact h2 | exact h3 | exact h4 | exact h5
    have hleg (i : Fin 4) (z : κ) (v : η) :
        |(![H₀, H₁, H₂, H₃] : Fin 4 → κ → η → ℝ) i z v| ≤
          (![v₀, v₁, v₂, v₃] : Fin 4 → ℝ) i * exp (-α * d z (center v)) := by
      fin_cases i <;> first | exact h₀ z v | exact h₁ z v | exact h₂ z v | exact h₃ z v
    change |coef_quartic_mixed A A' ![H₀, H₁, H₂, H₃] L L' u| ≤ _
    refine (coef_quartic_mixed_bound d center hd₀ hdS hdT A A' _ L L' hα hS h0 h1 h6 h7 _
      hv hrow ha ha' hleg hl hl' u j).trans_eq ?_
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, W]
    ring
  have hterm (i : Fin 8) : |t i| ≤ U ^ 7 * δ * W := by
    fin_cases i
    · change |F (P - P') P J J J J G C| ≤ _
      exact (hgeneral (P - P') P J J J J G C δ U U U U U U U
        hδ hU hU hU hU hU hU hU hP hp hj hj hj hj hg hc).trans_eq (by ring)
    · change |F P' (P - P') J J J J G C| ≤ _
      exact (hgeneral P' (P - P') J J J J G C U δ U U U U U U
        hU hδ hU hU hU hU hU hU hp' hP hj hj hj hj hg hc).trans_eq (by ring)
    · change |F P' P' (J - J') J J J G C| ≤ _
      exact (hgeneral P' P' (J - J') J J J G C U U δ U U U U U
        hU hU hδ hU hU hU hU hU hp' hp' hJ hj hj hj hg hc).trans_eq (by ring)
    · change |F P' P' J' (J - J') J J G C| ≤ _
      exact (hgeneral P' P' J' (J - J') J J G C U U U δ U U U U
        hU hU hU hδ hU hU hU hU hp' hp' hj' hJ hj hj hg hc).trans_eq (by ring)
    · change |F P' P' J' J' (J - J') J G C| ≤ _
      exact (hgeneral P' P' J' J' (J - J') J G C U U U U δ U U U
        hU hU hU hU hδ hU hU hU hp' hp' hj' hj' hJ hj hg hc).trans_eq (by ring)
    · change |F P' P' J' J' J' (J - J') G C| ≤ _
      exact (hgeneral P' P' J' J' J' (J - J') G C U U U U U δ U U
        hU hU hU hU hU hδ hU hU hp' hp' hj' hj' hj' hJ hg hc).trans_eq (by ring)
    · change |F P' P' J' J' J' J' (G - G') C| ≤ _
      exact (hgeneral P' P' J' J' J' J' (G - G') C U U U U U U δ U
        hU hU hU hU hU hU hδ hU hp' hp' hj' hj' hj' hj' hG hc).trans_eq (by ring)
    · change |F P' P' J' J' J' J' G' (C - C')| ≤ _
      exact (hgeneral P' P' J' J' J' J' G' (C - C') U U U U U U U δ
        hU hU hU hU hU hU hU hδ hp' hp' hj' hj' hj' hj' hg' hC).trans_eq (by ring)
  have he (A : (Fin 4 → κ) → ℝ) (B : κ → η → ℝ) (K L : κ → κ → ℝ) :
      F A A B B B B K L = coef_quartic_contraction A B K L (u 0) (u 1) (u 2) (u 3) := by
    have hh : (![B, B, B, B] : Fin 4 → κ → η → ℝ) = fun _ => B := by
      funext i
      fin_cases i <;> rfl
    dsimp only [F]
    rw [hh, coef_quartic_mixed_same]
  rw [← he P, ← he P', htel]
  exact (coef_abs_add8 t _ hterm).trans_eq (by dsimp only [W]; ring)

end Phi44.Proofs
