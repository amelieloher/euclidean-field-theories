module

public import Phi44.Proofs.S7.Capacity.WeightedTrial
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Coercive.Scalar
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential conjugation of an envelope bounded kernel

Paper lines 1174–1178. The conjugation error gains an inverse block
side, after absorbing one power of the distance into exponential decay.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The geometric-mean version of Cauchy–Schwarz for a nonnegative form. -/
public theorem capacity_form_cauchy {X : Type*} [Fintype X] {P : Matrix X X ℝ}
    (hPs : P.IsSymm) (hP : FormLE 0 P) (u v : X → ℝ) :
    |u ⬝ᵥ (P *ᵥ v)| ≤ Real.sqrt (u ⬝ᵥ (P *ᵥ u)) * Real.sqrt (v ⬝ᵥ (P *ᵥ v)) := by
  let a := u ⬝ᵥ (P *ᵥ u)
  let c := v ⬝ᵥ (P *ᵥ v)
  let m := u ⬝ᵥ (P *ᵥ v)
  have ha : 0 ≤ a := by simpa only [a, zero_mulVec, dotProduct_zero] using hP u
  have hc : 0 ≤ c := by simpa only [c, zero_mulVec, dotProduct_zero] using hP v
  have hh (t : ℝ) : 0 ≤ a * (t * t) + (2 * m) * t + c := by
    have h := hP (t • u + v)
    simp only [zero_mulVec, dotProduct_zero, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, capacity_bilinear_comm hPs v u,
      smul_eq_mul] at h
    dsimp only [a, c, m]
    linarith only [h]
  have hd := discrim_le_zero hh
  unfold discrim at hd
  change |m| ≤ Real.sqrt a * Real.sqrt c
  have hh' : |m| ^ 2 ≤ (Real.sqrt a * Real.sqrt c) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]
    nlinarith only [hd]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hh' 

/-- The envelope bound for the conjugation error before the choice of block side. -/
public theorem capacity_conjugation_error {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N b : ℕ) [NeZero N] (η A : ℝ), 0 ≤ η → 0 ≤ A →
      η / (b : ℝ) ≤ r / 4 → ∀ (w ψ u v : TorusField N)
        (D : Matrix (TorusSite N) (TorusSite N) ℝ),
      (∀ x, 0 ≤ w x) →
      (∀ x y, |ψ x - ψ y| ≤ (η / (b : ℝ)) * torusDist x y) →
      (∀ x y, |D x y| ≤ A * env r w ![x, y]) →
      |capacityConjugated ψ D u v - u ⬝ᵥ (D *ᵥ v)| ≤
        (B * A * η / (b : ℝ)) *
          (Real.sqrt (capacityR (r / 4) w u) * Real.sqrt (capacityR (r / 4) w v)) := by
  obtain ⟨K, hK, henv⟩ := capacity_envelope_bilinear (show 0 < r / 4 by positivity)
  refine ⟨(2 / r) * K, by positivity, ?_⟩
  intro N b _ η A hη hA hsmall w ψ u v D hw hψ hD
  let L := η / (b : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcomb (x y : TorusSite N) :
      |Real.exp (ψ x - ψ y) - 1| * env r w ![x, y] ≤
        (2 / r) * L * env (r / 4) w ![x, y] := by
    let d := torusDist x y
    have hd : 0 ≤ d := coercive_dist_nonneg _ _
    have ht : |ψ x - ψ y| ≤ (r / 4) * d :=
      (hψ x y).trans (mul_le_mul_of_nonneg_right hsmall hd)
    simp only [env, mul_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine sum_le_sum fun z _ => ?_
    let s := torusDist z x + torusDist z y
    have hds : d ≤ s := by
      dsimp only [s, d]
      rw [coercive_dist_comm z x]
      exact coercive_dist_triangle _ _ _
    have hsn : 0 ≤ s := hd.trans hds
    have he : |Real.exp (ψ x - ψ y) - 1| ≤ L * s * Real.exp ((r / 4) * s) :=
      (coercive_exp_sub_one_abs _).trans (mul_le_mul
        ((hψ x y).trans (mul_le_mul_of_nonneg_left hds hL))
        (Real.exp_le_exp.mpr (ht.trans (mul_le_mul_of_nonneg_left hds (by positivity))))
        (Real.exp_pos _).le (mul_nonneg hL hsn))
    have hx : s ≤ (2 / r) * Real.exp ((r / 2) * s) := by
      have hh := Real.pow_div_factorial_le_exp (x := (r / 2) * s) (by positivity) 1
      norm_num at hh
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith only [hh]
    have hbound : |Real.exp (ψ x - ψ y) - 1| ≤
        (2 / r) * L * Real.exp (((r / 2) + (r / 4)) * s) := by
      refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hL)
        (Real.exp_pos _).le).trans_eq ?_)
      rw [add_mul, Real.exp_add]
      ring
    refine (mul_le_mul_of_nonneg_right hbound (mul_nonneg (hw z) (Real.exp_pos _).le)).trans_eq ?_
    change _ = (2 / r) * L * (w z * Real.exp (-(r / 4) * s))
    rw [show -(r / 4) * s = ((r / 2) + (r / 4)) * s + -r * s by ring, Real.exp_add]
    ring
  have hrewrite : capacityConjugated ψ D u v - u ⬝ᵥ (D *ᵥ v) =
      ∑ y, ∑ x, u x * D x y * v y * (Real.exp (ψ x - ψ y) - 1) := by
    simp only [capacityConjugated, dot_mulVec_eq_sum_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [show ψ x - ψ y = ψ x + -ψ y by ring, Real.exp_add]
    ring
  rw [hrewrite]
  calc
    _ ≤ ∑ y, ∑ x, |u x * D x y * v y * (Real.exp (ψ x - ψ y) - 1)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => abs_sum_le_sum_abs _ _)
    _ ≤ (A * ((2 / r) * L)) * ∑ y, ∑ x, |u x| * env (r / 4) w ![x, y] * |v y| := by
      simp only [mul_sum, abs_mul]
      refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
      calc
        _ = |u x| * |v y| * (|Real.exp (ψ x - ψ y) - 1| * |D x y|) := by ring
        _ ≤ |u x| * |v y| * (A * (|Real.exp (ψ x - ψ y) - 1| * env r w ![x, y])) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_left_comm A]
          exact mul_le_mul_of_nonneg_left (hD x y) (abs_nonneg _)
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcomb x y) hA)
            (by positivity)).trans_eq ?_
          ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (henv N w u v hw)
      (mul_nonneg hA (mul_nonneg (by positivity) hL))).trans_eq (by dsimp only [L]; ring)

end Phi44.Proofs
