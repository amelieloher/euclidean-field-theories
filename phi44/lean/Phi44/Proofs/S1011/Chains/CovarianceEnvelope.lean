module

public import Phi44.Defs.S1011.Chains
public import Phi44.Proofs.S1011.Chains.Contraction
import Phi44.Proofs.S1011.Chains.Envelope
import Phi44.Proofs.S7b.Shift.CoarseMoment

/-! Summing the fine spatial kernels in the covariance estimate
and retaining a coarse weight (paper lines 3502–3504). -/

open Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem chains_covariance_kernel_mass {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (x : TorusSite (b * n)) :
    ∑ w : TorusSite (b * n), ∑ x', ∑ y,
      exp (-q * torusDist x x') * exp (-r * torusDist y x') * exp (-r * torusDist y w) ≤
      coerciveExpMass q * coerciveExpMass r ^ 2 := by
  rw [sum_comm]
  calc
    _ = ∑ x', exp (-q * torusDist x x') * ∑ y : TorusSite (b * n),
        exp (-r * torusDist y x') * ∑ w : TorusSite (b * n), exp (-r * torusDist y w) := by
      refine sum_congr rfl fun x' _ => ?_
      rw [sum_comm]
      simp only [Finset.mul_sum, ← mul_assoc]
    _ ≤ ∑ x', exp (-q * torusDist x x') * (coerciveExpMass r ^ 2) := by
      refine sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)
      calc
        _ ≤ ∑ y, exp (-r * torusDist y x') * coerciveExpMass r := by
          exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (coercive_sum_exp r hr y) (exp_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul, pow_two]
          have hh : ∑ y, exp (-r * torusDist y x') ≤ coerciveExpMass r := by
            simp_rw [torusDist_comm _ x']
            exact coercive_sum_exp r hr x'
          exact mul_le_mul_of_nonneg_right hh (coerciveExpMass_pos hr).le
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (coercive_sum_exp q hq x) (sq_nonneg _)

/-- The coefficient of the product of conditional second norms defines a
coarse envelope whose mass is uniform in the torus size. -/
public theorem chains_covariance_envelope {c r q K : ℝ} (hc : 0 < c) (hr : 0 < r) (hq : 0 < q)
    (f : TorusSite (b * n) → TorusSite (b * n) → ℝ) (hf : ∀ x z, 0 ≤ f x z) :
    ∃ g : TorusSite n → ℝ, (∀ u, 0 ≤ g u) ∧
      (∑ u, g u) ≤
        (2 * K ^ 2 * chainsCoarseMass c ^ 2 * (coerciveExpMass q * coerciveExpMass r ^ 2)) * starSum f ∧
      ∀ p : TorusField n,
        let U (z : TorusSite (b * n)) := K *
          ∑ u, exp (-c * torusDist z (scaleSite b u) / b) * exp |p u / 4|
        (∑ x, ∑ z, f x z * (U z * ∑ x', exp (-q * torusDist x x') *
          ∑ y, exp (-r * torusDist y x') * ∑ w, exp (-r * torusDist y w) * U w)) ≤
          ∑ u, g u * exp (4 * |p u|) := by
  classical
  let X := TorusSite (b * n)
  let Y := TorusSite n
  let Q (z : X) (u : Y) := exp (-c * torusDist z (scaleSite b u) / b)
  let R (x w : X) := ∑ x' : X, ∑ y : X,
    exp (-q * torusDist x x') * exp (-r * torusDist y x') * exp (-r * torusDist y w)
  let M := chainsCoarseMass c
  let L := coerciveExpMass q * coerciveExpMass r ^ 2
  have hQ (z u) : 0 ≤ Q z u := exp_nonneg _
  have hM : 0 < M := mul_pos (exp_pos _) (coerciveExpMass_pos (half_pos hc))
  have hQmass (z : X) : ∑ u, Q z u ≤ M := by
    refine le_trans ?_ (shift_coarse_mass (b := b) (n := n) hc z).2
    exact sum_le_sum fun u _ => le_of_eq (by unfold Q shiftKernel; congr 1; ring)
  have hR (x w) : 0 ≤ R x w := by unfold R; positivity
  have hRmass (x) : ∑ w, R x w ≤ L := chains_covariance_kernel_mass hr hq x
  have hpair (z w : X) :=
    chains_coarse_product (J := Fin 2) (by decide)
      (![Q z, Q w] : Fin 2 → Y → ℝ)
      (fun j u => by fin_cases j <;> first | exact hQ z u | exact hQ w u)
  choose A hA using hpair
  have hA₁ (z w : X) : ∑ u, A z w u ≤ 2 * M ^ 2 := by
    rw [(hA z w).2.1, Fin.prod_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hQmass z) (hQmass w)
      (sum_nonneg fun u _ => hQ w u) hM.le) two_pos.le
  let g (u : Y) := K ^ 2 * ∑ x : X, ∑ z : X, ∑ w : X, f x z * (R x w * A z w u)
  have hsum (E : Y → ℝ) :
      ∑ u, g u * E u = K ^ 2 * ∑ x : X, ∑ z : X, ∑ w : X,
        f x z * (R x w * ∑ u, A z w u * E u) := by
    simp only [g, Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => by ring
  refine ⟨g, fun u => mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ =>
    sum_nonneg fun z _ => sum_nonneg fun w _ => mul_nonneg (hf _ _) (
      mul_nonneg (hR _ _) ((hA _ _).1 u))), ?_, ?_⟩
  · have hh := hsum (fun _ => 1)
    simp only [mul_one] at hh
    rw [hh]
    calc
      _ ≤ K ^ 2 * ∑ x : X, ∑ z : X, f x z * (L * (2 * M ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun z _ => ?_) (sq_nonneg _)
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hf x z)
        refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hA₁ z w) (hR x w)).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hRmass x) (mul_nonneg two_pos.le (sq_nonneg _))
      _ = _ := by unfold starSum; simp only [← sum_mul]; dsimp [L, M]; ring
  · intro p U
    rw [hsum]
    have hpoint (z w : X) : U z * U w ≤ K ^ 2 * ∑ u, A z w u * exp (4 * |p u|) := by
      have hh := (hA z w).2.2 (fun u => p u / 4)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
      have hfactor (u : Y) : 4 * |p u / 4| = |p u| := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        ring
      dsimp only [U, Q] at hh ⊢
      rw [show (K * ∑ u, exp (-c * torusDist z (scaleSite b u) / b) * exp |p u / 4|) *
          (K * ∑ u, exp (-c * torusDist w (scaleSite b u) / b) * exp |p u / 4|) =
          K ^ 2 * ((∑ u, exp (-c * torusDist z (scaleSite b u) / b) * exp |p u / 4|) *
            ∑ u, exp (-c * torusDist w (scaleSite b u) / b) * exp |p u / 4|) by ring]
      refine mul_le_mul_of_nonneg_left (hh.trans (sum_le_sum fun u _ => ?_)) (sq_nonneg _)
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [abs_nonneg (p u)])) ((hA z w).1 u)
    simp only [Finset.mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
    calc
      _ = ∑ w : X, f x z * (R x w * (U z * U w)) := by
        simp only [R, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun x' _ => ?_
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun w _ => by ring
      _ ≤ _ := by
        refine sum_le_sum fun w _ => ?_
        calc
          _ ≤ f x z * (R x w * (K ^ 2 * ∑ u, A z w u * exp (4 * |p u|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpoint z w) (hR x w)) (hf x z)
          _ = _ := by simp only [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring

end Phi44.Proofs
