module

public import Phi44.Defs.S7.Torus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-! The inverse-Laplacian bound for a shifted block row, by summation by parts
on the torus (paper line 4611). -/

open scoped Matrix

namespace Phi44.Proofs.Source

private theorem sum_translate {A : Type*} [Fintype A] [AddGroup A] (a : A) (f : A → ℝ) :
    ∑ x, f (x + a) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

private theorem laplacian_energy {N : ℕ} [NeZero N] (w : TorusField N) :
    w ⬝ᵥ ((-laplacian N) *ᵥ w) = ∑ k : Fin 4, ∑ x, (w (x + unitSite k) - w x) ^ 2 := by
  simp only [dotProduct, Matrix.neg_mulVec, Pi.neg_apply, ← Finset.sum_neg_distrib,
    laplacian_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hs := sum_translate (unitSite k) (fun x => w x ^ 2)
  have hc : ∑ x, w x * w (x - unitSite k) = ∑ x, w (x + unitSite k) * w x := by
    rw [← sum_translate (unitSite k) (fun x => w x * w (x - unitSite k))]
    simp only [add_sub_cancel_right]
  calc
    ∑ x, w x * -(w (x + unitSite k) + w (x - unitSite k) - 2 * w x) =
        2 * (∑ x, w x ^ 2) - (∑ x, w x * w (x + unitSite k)) -
          (∑ x, w x * w (x - unitSite k)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, (w (x + unitSite k) - w x) ^ 2 := by
      calc
        _ = (∑ x, w (x + unitSite k) ^ 2) + (∑ x, w x ^ 2) -
            (∑ x, w x * w (x + unitSite k)) - ∑ x, w (x + unitSite k) * w x := by
          rw [hs, hc]
          ring
        _ = _ := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring

private theorem axial_shift_sq {N : ℕ} [NeZero N] (w : TorusField N) (k : Fin 4) (m : ℕ) :
    ∑ x, (w (x + m • unitSite k) - w x) ^ 2 ≤
      (m : ℝ) ^ 2 * ∑ x, (w (x + unitSite k) - w x) ^ 2 := by
  have htel (x : TorusSite N) :
      ∑ t ∈ Finset.range m, (w (x + (t + 1) • unitSite k) - w (x + t • unitSite k)) =
        w (x + m • unitSite k) - w x := by
    calc
      _ = w (x + m • unitSite k) - w (x + 0 • unitSite k) :=
        Finset.sum_range_sub (fun t => w (x + t • unitSite k)) m
      _ = _ := by rw [zero_nsmul, add_zero]
  calc
    _ ≤ ∑ x, (m : ℝ) * ∑ t ∈ Finset.range m,
        (w (x + (t + 1) • unitSite k) - w (x + t • unitSite k)) ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [← htel x]
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, one_pow, mul_one, one_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ))
          (fun t => w (x + (t + 1) • unitSite k) - w (x + t • unitSite k))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hShift (t : ℕ) : ∑ x, (w (x + (t + 1) • unitSite k) - w (x + t • unitSite k)) ^ 2 =
          ∑ x, (w (x + unitSite k) - w x) ^ 2 := by
        simpa only [succ_nsmul, ← add_assoc] using
          sum_translate (t • unitSite k) (fun x => (w (x + unitSite k) - w x) ^ 2)
      simp_rw [hShift]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

private theorem axialDifference_pair {N : ℕ} [NeZero N] (r w : TorusField N)
    (a : TorusSite N) (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    let f : TorusField N := fun x => (r (x - a) - r x) / ℓ
    ℓ * (f ⬝ᵥ w) = ∑ x, r x * (w (x + a) - w x) := by
  intro f
  unfold dotProduct
  rw [Finset.mul_sum]
  change ∑ x, ℓ * (((r (x - a) - r x) / ℓ) * w x) = _
  simp only [← mul_assoc, mul_div_cancel₀ _ hℓ, mul_sub, sub_mul, Finset.sum_sub_distrib]
  apply congrArg (· - ∑ x, r x * w x)
  rw [← sum_translate a (fun x => r (x - a) * w x)]
  simp only [add_sub_cancel_right]

/-- The axial finite difference of a block row divided by ℓ has inverse
Laplacian energy at most (m/ℓ)² times its squared row norm. -/
public theorem axialDifference_inverseLaplacian {N : ℕ} [NeZero N] (r w : TorusField N)
    (k : Fin 4) (m : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    let f : TorusField N := fun x => (r (x - m • unitSite k) - r x) / ℓ
    (∑ x, f x = 0) ∧ ((-laplacian N) *ᵥ w = f →
      f ⬝ᵥ w ≤ ((m : ℝ) / ℓ) ^ 2 * ∑ x, r x ^ 2) := by
  intro f
  let a : TorusSite N := m • unitSite k
  constructor
  · change ∑ x, ((r (x - a) - r x) / ℓ) = 0
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp only [sub_eq_add_neg, sum_translate, add_neg_cancel, zero_mul]
  intro hw
  have he : f ⬝ᵥ w = ∑ l : Fin 4, ∑ x, (w (x + unitSite l) - w x) ^ 2 := by
    rw [dotProduct_comm, ← hw, laplacian_energy]
  have hPair := axialDifference_pair r w a ℓ hℓ.ne'
  have hE : 0 ≤ f ⬝ᵥ w := by rw [he]; positivity
  have hA := axial_shift_sq w k m
  have hK : ∑ x, (w (x + unitSite k) - w x) ^ 2 ≤ f ⬝ᵥ w := by
    rw [he]
    exact Finset.single_le_sum (f := fun l => ∑ x, (w (x + unitSite l) - w x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r (fun x => w (x + a) - w x)
  rw [← hPair] at hCS
  have h := hCS.trans (mul_le_mul_of_nonneg_left
    (hA.trans (mul_le_mul_of_nonneg_left hK (sq_nonneg (m : ℝ)))) (by positivity))
  by_cases h0 : f ⬝ᵥ w = 0
  · rw [h0]
    positivity
  have hPos : 0 < f ⬝ᵥ w := lt_of_le_of_ne hE (Ne.symm h0)
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hℓ)).mpr
  apply (mul_le_mul_iff_right₀ hPos).mp
  nlinarith only [h]

/-- The axial finite difference lies in the range of the negative torus Laplacian. -/
public theorem axialDifference_laplacian_solvable {N : ℕ} [NeZero N] (r : TorusField N)
    (k : Fin 4) (m : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ w : TorusField N, (-laplacian N) *ᵥ w =
      fun x => (r (x - m • unitSite k) - r x) / ℓ := by
  let L := -laplacian N
  let A := L.toEuclideanLin
  let f : TorusField N := fun x => (r (x - m • unitSite k) - r x) / ℓ
  let F : EuclideanSpace ℝ (TorusSite N) := WithLp.toLp 2 f
  have hSym : L.conjTranspose = L := by
    ext x y
    have h₁ (l : Fin 4) : (x = y + (unitSite l : TorusSite N)) ↔ y = x - unitSite l := by
      constructor
      · intro h
        rw [h, add_sub_cancel_right]
      · intro h
        rw [h, sub_add_cancel]
    have h₂ (l : Fin 4) : (x = y - (unitSite l : TorusSite N)) ↔ y = x + unitSite l := by
      constructor
      · intro h
        rw [h, sub_add_cancel]
      · intro h
        rw [h, add_sub_cancel_right]
    simp only [L, Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply, laplacian,
      Matrix.of_apply, h₁, h₂]
    simp only [eq_comm (a := x) (b := y)]
    rw [show (∑ l : Fin 4, ((if y = x - unitSite l then (1 : ℝ) else 0) +
        (if y = x + unitSite l then 1 else 0))) =
      ∑ l : Fin 4, ((if y = x + unitSite l then (1 : ℝ) else 0) +
        (if y = x - unitSite l then 1 else 0)) from Finset.sum_congr rfl fun _ _ => add_comm _ _]
  have hAdj : A.adjoint = A := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hSym]
  have hOrth : F ∈ A.kerᗮ := by
    apply (Submodule.mem_orthogonal A.ker F).2
    intro W hW
    let w : TorusField N := WithLp.ofLp W
    have hw : L *ᵥ w = 0 := by
      have hh := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hW)
      exact hh
    have hEnergy : ∑ l : Fin 4, ∑ x, (w (x + unitSite l) - w x) ^ 2 = 0 := by
      rw [← laplacian_energy, show (-laplacian N) *ᵥ w = 0 from hw, dotProduct_zero]
    have hk : ∑ x, (w (x + unitSite k) - w x) ^ 2 ≤ 0 := by
      rw [← hEnergy]
      exact Finset.single_le_sum (f := fun l => ∑ x, (w (x + unitSite l) - w x) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have hShift := (axial_shift_sq w k m).trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hk)
    have hZero : ∀ x, w (x + m • unitSite k) - w x = 0 := by
      intro x
      have hh := Finset.single_le_sum (f := fun y => (w (y + m • unitSite k) - w y) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      nlinarith only [hh.trans hShift]
    have hPair := axialDifference_pair r w (m • unitSite k) ℓ hℓ.ne'
    simp only [hZero, mul_zero, Finset.sum_const_zero] at hPair
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact (mul_eq_zero.mp hPair).resolve_left hℓ.ne'
  rw [LinearMap.orthogonal_ker, hAdj] at hOrth
  obtain ⟨W, hW⟩ := hOrth
  exact ⟨WithLp.ofLp W, congrArg WithLp.ofLp hW⟩

end Phi44.Proofs.Source
