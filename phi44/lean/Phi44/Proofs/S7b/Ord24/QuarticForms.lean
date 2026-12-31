module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7b.Ord24.QuarticEnvelope
import Phi44.Proofs.S7b.Adm.Calculus
import Mathlib.Tactic.Ring

/-!
# Entrywise and one-sided estimates of the quartic decomposition

At paper lines 1495–1505, the diagonal sign of the cubic pair is
used for the one-sided estimate. Its entrywise size is used in the
absolute estimate.
-/

open Matrix Finset

namespace Phi44.Proofs.Ord24

variable {N : ℕ} [NeZero N]

/-- Combine the transported quartic, cubic pair, and remainder bounds
without losing the sign in the diagonal estimate. -/
public theorem quarticForms {r A B E F : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (H : TorusField N → ℝ) (p : TorusField N)
    (S G : (Fin 4 → TorusSite N) → ℝ)
    (hS : ∀ ys, |S ys| ≤ A * env (4 * r) w ys)
    (hG : ∀ ys, |G ys| ≤ B * env (4 * r) w ys)
    (hErr : ∀ ys, |derivEntry 4 H p ys - derivEntry 4 H 0 ys - S ys + G ys| ≤ E * env (4 * r) w ys)
    (hSdiag : ∀ f : TorusField N, ∑ ys, S ys * ∏ i, f (ys i) ≤
      F * ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * f y ^ 4)
    (hGdiag : ∀ f : TorusField N, 0 ≤ ∑ ys, G ys * ∏ i, f (ys i)) :
    (∀ ys, |derivEntry 4 H p ys - derivEntry 4 H 0 ys| ≤ (A + B + E) * env (4 * r) w ys) ∧
    ∀ f : TorusField N,
      iteratedFDeriv ℝ 4 H p (fun _ => f) - iteratedFDeriv ℝ 4 H 0 (fun _ => f) ≤
        (F + E * (convexExpMass r) ^ 3) * ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * f y ^ 4 := by
  let P := fun ys => derivEntry 4 H p ys - derivEntry 4 H 0 ys
  let R := fun ys => P ys - S ys + G ys
  have he (ys : Fin 4 → TorusSite N) : P ys = S ys - G ys + R ys := by unfold R; ring
  constructor
  · intro ys
    change |P ys| ≤ _
    rw [he, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (hS ys) (hG ys))) (hErr ys))
  · intro f
    let W := ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * f y ^ 4
    have hR := quarticEnvelope hr hE hw R hErr f
    rw [adm_tensor_expand, adm_tensor_expand, ← sum_sub_distrib]
    have hsum : (∑ ys : Fin 4 → TorusSite N,
        ((∏ i, f (ys i)) * derivEntry 4 H p ys - (∏ i, f (ys i)) * derivEntry 4 H 0 ys)) =
        (∑ ys, S ys * ∏ i, f (ys i)) - (∑ ys, G ys * ∏ i, f (ys i)) + ∑ ys, R ys * ∏ i, f (ys i) := by
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ys _ => ?_
      unfold R P
      ring
    rw [hsum]
    change _ ≤ (F + E * (convexExpMass r) ^ 3) * W
    rw [add_mul]
    linarith only [hSdiag f, hGdiag f, (le_abs_self _).trans hR]

end Phi44.Proofs.Ord24
