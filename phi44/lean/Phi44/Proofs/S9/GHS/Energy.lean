module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Proofs.S9.GHS.Rotation
import Phi44.Proofs.S9.GHS.Signs
import Mathlib.Tactic.Ring

/-!
# Sign of the rotated torus Gibbs integral

The energy at paper lines 2700–2701 becomes a sign-invariant potential
plus ferromagnetic interactions after rotating four independent copies.
-/

open MeasureTheory Finset

namespace Phi44.Proofs.GHS

variable {N : ℕ} [NeZero N]

private abbrev Coordinates (N : ℕ) := Fin 4 × TorusSite N

private noncomputable def quarticEven (z : Coordinates N → ℝ) (x : TorusSite N) : ℝ :=
  (z (0, x) ^ 4 + z (1, x) ^ 4 + z (2, x) ^ 4 + z (3, x) ^ 4) / 4 +
  (3 / 2 : ℝ) *
    (z (0, x) ^ 2 * z (1, x) ^ 2 + z (0, x) ^ 2 * z (2, x) ^ 2 +
      z (0, x) ^ 2 * z (3, x) ^ 2 + z (1, x) ^ 2 * z (2, x) ^ 2 +
      z (1, x) ^ 2 * z (3, x) ^ 2 + z (2, x) ^ 2 * z (3, x) ^ 2)

private noncomputable def evenPart (mass g : ℝ) (z : Coordinates N → ℝ) : ℝ :=
  ∑ x : TorusSite N, (-(∑ k : Fin 4, ∑ i : Fin 4,
      (z (i, x + unitSite k) ^ 2 + z (i, x) ^ 2) / 2) -
    mass / 2 * (∑ i : Fin 4, z (i, x) ^ 2) - g / 4 * quarticEven z x)

private theorem evenPart_abs (mass g : ℝ) (z : Coordinates N → ℝ) :
    evenPart mass g z = evenPart mass g (fun i => |z i|) := by
  have fourth (a : ℝ) : |a| ^ 4 = a ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  simp only [evenPart, quarticEven, sq_abs, fourth]

private abbrev Interaction (N : ℕ) :=
  (TorusSite N × Fin 4 × Fin 4) ⊕ (TorusSite N ⊕ TorusSite N)

private def interactionIndices : Interaction N → List (Coordinates N) :=
  Sum.elim (fun (x, k, i) => [(i, x), (i, x + unitSite k)])
    (Sum.elim (fun x => [(0, x)]) (fun x => [(0, x), (1, x), (2, x), (3, x)]))

private noncomputable def coupling (g h : ℝ) : Interaction N → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2 * h) (fun _ => 6 * (g / 4)))

omit [NeZero N] in
private theorem coupling_nonneg (g h : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (j : Interaction N) : 0 ≤ coupling g h j := by
  rcases j with j | (j | j) <;> dsimp only [coupling, Sum.elim_inl, Sum.elim_inr] <;> positivity

omit [NeZero N] in
private theorem rotate_square (z : Coordinates N → ℝ) (x : TorusSite N) :
    (∑ i : Fin 4, rotate z (i, x) ^ 2) = ∑ i : Fin 4, z (i, x) ^ 2 := by
  simpa only [pow_two] using rotate_pair z x x

private theorem rotate_logWeight (mass g h : ℝ) (z : Coordinates N → ℝ) :
    (∑ i : Fin 4, -torusFieldEnergy N mass g h (fun x => rotate z (i, x))) =
      evenPart mass g z +
        ∑ j : Interaction N, coupling g h j * ((interactionIndices j).map z).prod := by
  simp only [← dataTorusEnergy_uniform, dataTorusEnergy, SiteData.uniform,
    ← sum_neg_distrib]
  rw [sum_comm]
  simp only [evenPart, Fintype.sum_sum_type, Fintype.sum_prod_type, coupling,
    interactionIndices, Sum.elim_inl, Sum.elim_inr, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, one_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hbond (k : Fin 4) :
      (∑ i : Fin 4, (rotate z (i, x + unitSite k) ^ 2 + rotate z (i, x) ^ 2) / 2) =
      ∑ i : Fin 4, (z (i, x + unitSite k) ^ 2 + z (i, x) ^ 2) / 2 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, rotate_square]
  have hquart :
      (∑ i : Fin 4, rotate z (i, x) ^ 4) =
        quarticEven z x - 6 * (z (0, x) * z (1, x) * z (2, x) * z (3, x)) :=
    rotate_quartic z x
  have hsquares : (∑ i : Fin 4, ∑ k : Fin 4,
      (rotate z (i, x + unitSite k) ^ 2 + rotate z (i, x) ^ 2) / 2) =
      ∑ k : Fin 4, ∑ i : Fin 4, (z (i, x + unitSite k) ^ 2 + z (i, x) ^ 2) / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => hbond k
  have hpairs : (∑ i : Fin 4, ∑ k : Fin 4, rotate z (i, x) * rotate z (i, x + unitSite k)) =
      ∑ k : Fin 4, ∑ i : Fin 4, z (i, x) * z (i, x + unitSite k) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => rotate_pair z x (x + unitSite k)
  simp only [sum_neg_distrib, sum_add_distrib, sum_sub_distrib]
  rw [hsquares, hpairs]
  simp only [← mul_sum, rotate_square, hquart, rotate_sum]
  ring

/-- The signed three-coordinate integral is nonnegative in the rotated law. -/
public theorem rotated_integral_nonneg (mass g h : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (x y w : TorusSite N)
    (hi : Integrable fun z : (Fin 4 × TorusSite N) → ℝ =>
      z (1, x) * z (2, y) * z (3, w) *
        Real.exp (∑ i : Fin 4, -torusFieldEnergy N mass g h (fun u => rotate z (i, u)))) :
    0 ≤ ∫ z : (Fin 4 × TorusSite N) → ℝ, z (1, x) * z (2, y) * z (3, w) *
      Real.exp (∑ i : Fin 4, -torusFieldEnergy N mass g h (fun u => rotate z (i, u))) := by
  simp only [rotate_logWeight] at hi ⊢
  have hs := integral_monomial_exp_nonneg univ interactionIndices (coupling g h)
    (fun j _ => coupling_nonneg g h hg hh j) [(1, x), (2, y), (3, w)]
    (evenPart mass g) (evenPart_abs mass g)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hs
  simpa only [mul_assoc] using hs (by simpa only [mul_assoc] using hi)

end Phi44.Proofs.GHS
