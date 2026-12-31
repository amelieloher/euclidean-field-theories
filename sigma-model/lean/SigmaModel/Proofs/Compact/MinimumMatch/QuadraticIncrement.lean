module

public import SigmaModel.Defs.Compact.Energy

/-! The scalar Hessian is detected by one-site increments at nearly constant
fields, P2:L1068. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

theorem spinQuadratic_shift {X : Type*} [Fintype X] {n : ℕ}
    (K : Matrix X X ℝ) (hs : K.transpose = K) (hr : ∀ x, ∑ y, K x y = 0)
    (q : Config X n) (e : Sph n) :
    spinQuadratic K q = (∑ x, ∑ y, K x y *
      inner ℝ ((q x : Amb n) - e) ((q y : Amb n) - e)) / 2 := by
  have hsym (x y : X) : K x y = K y x := by
    exact (congrFun (congrFun hs y) x)
  have hc (y : X) : ∑ x, K x y = 0 := by
    rw [sum_congr rfl (fun x _ => hsym x y)]
    exact hr y
  have h₁ : (∑ x, ∑ y, K x y * inner ℝ (q x : Amb n) (e : Amb n)) = 0 := by
    simp only [← Finset.sum_mul, hr, zero_mul, sum_const_zero]
  have h₂ : (∑ x, ∑ y, K x y * inner ℝ (e : Amb n) (q y : Amb n)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, zero_mul, sum_const_zero]
  have h₃ : (∑ x, ∑ y, K x y * inner ℝ (e : Amb n) (e : Amb n)) = 0 := by
    simp only [← Finset.sum_mul, hr, zero_mul, sum_const_zero]
  unfold spinQuadratic
  simp_rw [inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  linarith

theorem spinQuadratic_constant {X : Type*} [Fintype X] {n : ℕ}
    (K : Matrix X X ℝ) (hr : ∀ x, ∑ y, K x y = 0) (e : Sph n) :
    spinQuadratic (n := n) K (fun _ => e) = 0 := by
  simp [spinQuadratic, hr]

theorem spinQuadratic_site {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (K : Matrix X X ℝ) (hs : K.transpose = K) (hr : ∀ x, ∑ y, K x y = 0)
    (e q : Sph n) (x : X) :
    spinQuadratic K (Function.update (fun _ : X => e) x q) =
      K x x * ‖(q : Amb n) - e‖ ^ 2 / 2 := by
  rw [spinQuadratic_shift K hs hr _ e]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Function.update_of_ne hy]
    · simp
  · intro y _ hy
    simp [Function.update_of_ne hy]
  · simp

theorem spinQuadratic_pair {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (K : Matrix X X ℝ) (hs : K.transpose = K) (hr : ∀ x, ∑ y, K x y = 0)
    (e q : Sph n) (x y : X) (hxy : x ≠ y) :
    spinQuadratic K (Function.update (Function.update (fun _ : X => e) y q) x q) -
        spinQuadratic K (Function.update (fun _ : X => e) y q) -
      (spinQuadratic K (Function.update (fun _ : X => e) x q) -
        spinQuadratic K (fun _ : X => e)) = K x y * ‖(q : Amb n) - e‖ ^ 2 := by
  have hsym : K y x = K x y := congrFun (congrFun hs x) y
  let d := (q : Amb n) - e
  let r : Config X n := Function.update (Function.update (fun _ : X => e) y q) x q
  have h₁ : ∀ j : X, (r j : Amb n) - e =
      (Pi.single x d : X → Amb n) j + (Pi.single y d : X → Amb n) j := by
    intro j
    by_cases hx : j = x
    · subst j; simp [r, d, Pi.single_eq_of_ne hxy]
    by_cases hy : j = y
    · subst j; simp [r, d, Pi.single_eq_of_ne hx, Function.update_of_ne hx]
    · simp [r, d, hx, hy, Pi.single_eq_of_ne]
  have he : spinQuadratic K r =
      (K x x * ‖d‖ ^ 2 + K x y * ‖d‖ ^ 2 + K y x * ‖d‖ ^ 2 + K y y * ‖d‖ ^ 2) / 2 := by
    rw [spinQuadratic_shift K hs hr _ e]
    simp_rw [h₁, inner_add_left, inner_add_right, mul_add, sum_add_distrib]
    have h (a b : X) :
        ∑ i, ∑ j, K i j * inner ℝ ((Pi.single a d : X → Amb n) i) ((Pi.single b d : X → Amb n) j) =
          K a b * ‖d‖ ^ 2 := by
      rw [sum_eq_single a]
      · rw [sum_eq_single b]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    rw [h x x, h x y, h y x, h y y]
    ring
  change spinQuadratic K r - _ - _ = _
  rw [he, spinQuadratic_site K hs hr e q y, spinQuadratic_site K hs hr e q x,
    spinQuadratic_constant K hr e, hsym]
  dsimp [d]
  ring

end SigmaModel.CompactMinimumComparison

