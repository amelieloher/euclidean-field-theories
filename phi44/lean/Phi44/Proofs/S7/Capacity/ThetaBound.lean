module

public import Phi44.Proofs.S7.Capacity.WeightedTrial
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Coercive.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear bound for the conjugated reference precision

Paper lines 1174–1175. Use the row sum on the diagonal part. In
the difference part, the multiplier increments contribute one
inverse block side for each missing difference.
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem capacity_exp_cancel (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Difference formula for a symmetric kernel with a constant row sum. -/
public theorem capacity_conjugation_differences {X : Type} [Fintype X]
    (S : Matrix X X ℝ) (hS : S.IsSymm) (m : ℝ) (hm : ∀ x, ∑ y, S x y = m)
    (ψ u v : X → ℝ) :
    capacityConjugated ψ S u v = m * ∑ x, u x * v x -
      (1 / 2) * ∑ x, ∑ y, S x y *
        (u x - Real.exp (ψ y - ψ x) * u y) *
        (v x - Real.exp (ψ x - ψ y) * v y) := by
  let f (x : X) := Real.exp (ψ x) * u x
  let g (x : X) := Real.exp (-ψ x) * v x
  have he (x y : X) :
      (f x - f y) * (g x - g y) = (u x - Real.exp (ψ y - ψ x) * u y) *
        (v x - Real.exp (ψ x - ψ y) * v y) := by
    have hu : f x - f y = Real.exp (ψ x) * (u x - Real.exp (ψ y - ψ x) * u y) := by
      dsimp only [f]
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, show ψ x + (ψ y - ψ x) = ψ y by ring]
    have hv : g x - g y = Real.exp (-ψ x) * (v x - Real.exp (ψ x - ψ y) * v y) := by
      dsimp only [g]
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -ψ x + (ψ x - ψ y) = -ψ y by ring]
    rw [hu, hv, mul_mul_mul_comm, capacity_exp_cancel, one_mul]
  have hdiag (x : X) : f x * g x = u x * v x := by
    dsimp only [f, g]
    rw [mul_mul_mul_comm, capacity_exp_cancel, one_mul]
  have hs (x y : X) : S x y = S y x := congrFun (congrFun hS.eq y) x
  have hflip (H : X → X → ℝ) : (∑ x, ∑ y, S x y * H y x) = ∑ x, ∑ y, S x y * H x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs y x]
  have hm' : (∑ x, ∑ y, S x y * (f x * g x)) = m * ∑ x, u x * v x := by
    simp only [← sum_mul, hm, hdiag, mul_sum]
  have hbil : capacityConjugated ψ S u v = ∑ x, ∑ y, S x y * (f x * g y) := by
    simp only [capacityConjugated, dot_mulVec_eq_sum_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      change f x * S x y * g y = S x y * (f x * g y)
      ring
  have hf : (∑ x, ∑ y, S x y * (u x - Real.exp (ψ y - ψ x) * u y) *
      (v x - Real.exp (ψ x - ψ y) * v y)) =
      ∑ x, ∑ y, (S x y * f x * g x - S x y * f x * g y -
        S x y * f y * g x + S x y * f y * g y) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← he]
    ring
  rw [hf]
  simp only [sum_sub_distrib, sum_add_distrib]
  have hm₁ : ∑ x, ∑ y, S x y * f x * g x = m * ∑ x, u x * v x := by simpa only [mul_assoc] using hm'
  have hm₂ : ∑ x, ∑ y, S x y * f y * g y = m * ∑ x, u x * v x := by
    simpa only [mul_assoc, hm'] using hflip (fun x _ => f x * g x)
  have hc₁ : ∑ x, ∑ y, S x y * f x * g y = capacityConjugated ψ S u v := by
    simpa only [mul_assoc] using hbil.symm
  have hc₂ : ∑ x, ∑ y, S x y * f y * g x = capacityConjugated ψ S u v := by
    simpa only [mul_assoc, ← hbil] using hflip (fun x y => f x * g y)
  rw [hm₁, hm₂, hc₁, hc₂]
  ring

private theorem capacity_double_cauchy {X : Type} [Fintype X] (k A B : X → X → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) :
    ∑ x, ∑ y, k x y * |A x y| * |B x y| ≤
      Real.sqrt (∑ x, ∑ y, k x y * (A x y) ^ 2) *
        Real.sqrt (∑ x, ∑ y, k x y * (B x y) ^ 2) := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (X × X))
    (fun p => Real.sqrt (k p.1 p.2) * |A p.1 p.2|)
    (fun p => Real.sqrt (k p.1 p.2) * |B p.1 p.2|)
  have he (x y : X) : Real.sqrt (k x y) * |A x y| * (Real.sqrt (k x y) * |B x y|) =
      k x y * |A x y| * |B x y| := by
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (hk x y), mul_assoc]
  simp only [Fintype.sum_prod_type, mul_pow, sq_abs, Real.sq_sqrt (hk _ _), he] at hh
  exact hh

/-- A single exponential tail bounds the conjugated difference part
of the form by the screened energy in each slot. -/
public theorem capacity_exp_difference_bound_of (hΔ : BoundsAtEveryField.deltaw.Stmt) {r : ℝ}
    (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (η : ℝ),
      0 ≤ η → η ≤ 1 → η / (b : ℝ) ≤ r / 4 →
      ∀ ψ u v : TorusField N,
      (∀ x y, |ψ x - ψ y| ≤ (η / (b : ℝ)) * torusDist x y) →
      ∑ x, ∑ y, Real.exp (-r * torusDist x y) *
        |u x - Real.exp (ψ y - ψ x) * u y| *
        |v x - Real.exp (ψ x - ψ y) * v y| ≤
        B * (Real.sqrt (coerciveEnergy b u) * Real.sqrt (coerciveEnergy b v)) := by
  obtain ⟨C, hC, hc⟩ := hΔ r hr
  obtain ⟨M, hM, hm⟩ := capacity_exp_mass (show 0 < r / 4 by positivity)
  let D := 8 / (r / 2) ^ 2
  let B := 2 * C + 2 * D * M
  have hB : 0 < B := by dsimp only [B, D]; positivity
  refine ⟨B, hB, ?_⟩
  intro b N _ _ η hη hη₁ hηr ψ u v hψ
  let k (x y : TorusSite N) := Real.exp (-r * torusDist x y)
  have hnorm (p f : TorusField N) (hp : ∀ x y, |p x - p y| ≤ (η / (b : ℝ)) * torusDist x y) :
      ∑ x, ∑ y, k x y * (f x - Real.exp (p y - p x) * f y) ^ 2 ≤ B * coerciveEnergy b f := by
    have hpt (x y : TorusSite N) :
        k x y * (f x - Real.exp (p y - p x) * f y) ^ 2 ≤
        2 * (k x y * (f x - f y) ^ 2) +
          (2 * D * ((b : ℝ) ^ 2)⁻¹) * (Real.exp (-(r / 4) * torusDist x y) * f y ^ 2) := by
      let d := torusDist x y
      let q := p y - p x
      have hd : 0 ≤ d := coercive_dist_nonneg _ _
      have hq : |q| ≤ (η / (b : ℝ)) * d := by
        dsimp only [d, q]
        rw [coercive_dist_comm x y]
        exact hp y x
      have hqe : |q| ≤ r / 4 * d := hq.trans (mul_le_mul_of_nonneg_right hηr hd)
      have hqb : |q| ≤ d / (b : ℝ) :=
        hq.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη₁ (Nat.cast_nonneg _)) hd).trans_eq (by ring))
      have hinc : |Real.exp q - 1| ≤ d / (b : ℝ) * Real.exp (r / 4 * d) :=
        (coercive_exp_sub_one_abs q).trans
          (mul_le_mul hqb (Real.exp_le_exp.mpr hqe) (Real.exp_pos _).le (by positivity))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hinc 2
      rw [sq_abs, mul_pow, div_pow, ← Real.exp_nat_mul] at hsq
      have hpen : k x y * (Real.exp q - 1) ^ 2 ≤
          D * ((b : ℝ) ^ 2)⁻¹ * Real.exp (-(r / 4) * d) := by
        dsimp only [k]
        refine (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans ?_
        push_cast
        rw [show -(r / 4) * d = -(r / 2 / 2) * d by ring]
        have he : Real.exp (-r * d) * Real.exp (2 * (r / 4 * d)) = Real.exp (-(r / 2) * d) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          _ = ((b : ℝ) ^ 2)⁻¹ * (d ^ 2 * Real.exp (-(r / 2) * d)) := by rw [← he]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left (capacity_exp_absorb_sq (half_pos hr) hd) (by positivity)).trans_eq (by
            dsimp only [D]; ring)
      have hsplit : (f x - Real.exp q * f y) ^ 2 ≤
          2 * (f x - f y) ^ 2 + 2 * ((Real.exp q - 1) * f y) ^ 2 := by
        nlinarith only [sq_nonneg ((f x - f y) + (Real.exp q - 1) * f y)]
      nlinarith only [mul_le_mul_of_nonneg_left hsplit (Real.exp_pos (-r * d)).le,
        mul_le_mul_of_nonneg_right hpen (sq_nonneg (f y))]
    have hP : capacityP r 1 f ≤ C * coerciveQ (-laplacian N) f := by
      rw [capacity_P_eq]
      simpa only [coerciveQ, neg_mulVec, dotProduct_neg] using hc N 1 f (fun _ => ⟨zero_le_one, le_rfl⟩)
    have hK : ∑ x, ∑ y, k x y * (f x - f y) ^ 2 = capacityP r 1 f := by
      simp only [capacityP, Pi.one_apply, one_mul, k]
    have hmass : (∑ x, ∑ y, Real.exp (-(r / 4) * torusDist x y) * f y ^ 2) ≤ M * ∑ y, f y ^ 2 := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul]
      simp_rw [coercive_dist_comm _ y]
      exact mul_le_mul_of_nonneg_right (hm N y) (sq_nonneg _)
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y).trans ?_
    simp only [sum_add_distrib, ← mul_sum, hK]
    rw [coercive_energy_eq, coerciveMass]
    have h₁ := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 2)
    have h₂ := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2 * D * ((b : ℝ) ^ 2)⁻¹ by
      dsimp only [D]; positivity)
    dsimp only [B]
    have hn₁ : 0 ≤ D * M * coerciveQ (-laplacian N) f :=
      mul_nonneg (mul_nonneg (by dsimp only [D]; positivity) hM.le) (coercive_laplacian_nonneg f)
    have hn₂ : 0 ≤ C * (((b : ℝ) ^ 2)⁻¹ * ∑ y, f y ^ 2) :=
      mul_nonneg hC.le (coercive_mass_nonneg b f)
    linarith only [h₁, h₂, hn₁, hn₂]
  have hv := hnorm (-ψ) v (fun x y => by
    change |-ψ x - -ψ y| ≤ _
    rw [show -ψ x - -ψ y = ψ y - ψ x by ring, coercive_dist_comm x y]
    exact hψ y x)
  have hh := capacity_double_cauchy k (fun x y => u x - Real.exp (ψ y - ψ x) * u y)
    (fun x y => v x - Real.exp (ψ x - ψ y) * v y) (fun _ _ => (Real.exp_pos _).le)
  change ∑ x, ∑ y, k x y * |u x - Real.exp (ψ y - ψ x) * u y| *
    |v x - Real.exp (ψ x - ψ y) * v y| ≤ _
  have hv' : (∑ x, ∑ y, k x y * (v x - Real.exp (ψ x - ψ y) * v y) ^ 2) ≤
      B * coerciveEnergy b v := by
    simpa only [Pi.neg_apply, neg_sub_neg] using hv
  have hc' := mul_le_mul (Real.sqrt_le_sqrt (hnorm ψ u hψ)) (Real.sqrt_le_sqrt hv')
    (Real.sqrt_nonneg (∑ x, ∑ y, k x y * (v x - Real.exp (ψ x - ψ y) * v y) ^ 2))
    (Real.sqrt_nonneg (B * coerciveEnergy b u))
  refine hh.trans (hc'.trans_eq ?_)
  rw [Real.sqrt_mul hB.le, Real.sqrt_mul hB.le, mul_mul_mul_comm, ← pow_two, Real.sq_sqrt hB.le]

end Phi44.Proofs
