module

public import Phi44.Proofs.S8b.Fixed.Control
public import Phi44.Proofs.S7.Convex.Envelope
public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.Fit.Envelopes
import Phi44.Proofs.S8a.StepCCont.Quartic

/-! Summing the localized comparisons in the scalar projections of the
fixed-level fit (paper lines 2442–2444). -/

open Finset Matrix

namespace Phi44.Proofs.Fixed

variable {N : ℕ} [NeZero N] {ρ d B : ℝ}

public theorem pair_matrixTotal (hρ : 0 < ρ) (hB : 0 ≤ B) (hd : 0 ≤ d)
    {F G : Matrix (TorusSite N) (TorusSite N) ℝ}
    (h : ∀ x y, PairBound d (B * env ρ 1 ![x, y]) (F x y) (G x y)) :
    PairBound d (B * (convexExpMass (ρ / 2)) ^ 2) (matrixTotal F) (matrixTotal G) := by
  refine ⟨Fit.total_bound hρ hB (fun x y => (h x y).left),
    Fit.total_bound hρ hB (fun x y => (h x y).right), ?_⟩
  have hh := Fit.total_bound (F := G - F) hρ (mul_nonneg hB hd) fun x y => by
    change |G x y - F x y| ≤ _
    exact (h x y).diff.trans_eq (by ring)
  simpa only [matrixTotal, Matrix.sub_apply, sum_sub_distrib, mul_right_comm B d] using hh

public theorem pair_secondMoment (hρ : 0 < ρ) (hB : 0 ≤ B) (hd : 0 ≤ d)
    {F G : Matrix (TorusSite N) (TorusSite N) ℝ}
    (h : ∀ x y, PairBound d (B * env ρ 1 ![x, y]) (F x y) (G x y)) :
    PairBound d (B * (convexExpMass (ρ / 2) * ((4 / ρ) ^ 2 * convexExpMass (ρ / 4))))
      (secondMoment F) (secondMoment G) := by
  refine ⟨Fit.moment_bound hρ hB (fun x y => (h x y).left),
    Fit.moment_bound hρ hB (fun x y => (h x y).right), ?_⟩
  have hh := Fit.moment_bound (F := G - F) hρ (mul_nonneg hB hd) fun x y => by
    change |G x y - F x y| ≤ _
    exact (h x y).diff.trans_eq (by ring)
  simpa only [secondMoment, Matrix.sub_apply, mul_sub, sum_sub_distrib, mul_right_comm B d] using hh

public theorem pair_tensorTotal {k : ℕ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hd : 0 ≤ d)
    {F G : (Fin (k + 1) → TorusSite N) → ℝ}
    (h : ∀ xs, PairBound d (B * env ρ 1 xs) (F xs) (G xs)) :
    PairBound d (B * convexExpMass ρ ^ (k + 1)) (tensorTotal F) (tensorTotal G) := by
  refine ⟨stepCCont_tensorTotal_bound hρ hB F (fun xs => (h xs).left),
    stepCCont_tensorTotal_bound hρ hB G (fun xs => (h xs).right), ?_⟩
  have hh := stepCCont_tensorTotal_bound hρ (mul_nonneg hB hd) (fun xs => G xs - F xs)
    (fun xs => (h xs).diff.trans_eq (by ring))
  simpa only [tensorTotal, sum_sub_distrib, mul_right_comm B d] using hh

/-- Contract a fourth derivative against the first stiffness derivative
of the covariance, as in the derivative of the averaged Hessian. -/
@[expose] public noncomputable def hessianSlope {N : ℕ} [NeZero N]
    (C : Matrix (TorusSite N) (TorusSite N) ℝ) (F : (Fin 4 → TorusSite N) → ℝ) :
    Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => (1 / 2) * ∑ i, ∑ j, C i j * F (Fin.cons j (Fin.cons i ![x, y]))

public theorem pair_hessianSlope (hρ : 0 < ρ) (hd : 0 ≤ d) {A : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {C C' : Matrix (TorusSite N) (TorusSite N) ℝ}
    {F F' : (Fin 4 → TorusSite N) → ℝ}
    (hC : ∀ i j, PairBound d A (C i j) (C' i j))
    (hF : ∀ xs, PairBound d (B * env ρ 1 xs) (F xs) (F' xs))
    (x y : TorusSite N) :
    PairBound d ((A * B * convexExpMass ρ ^ 2) * env ρ 1 ![x, y])
      (hessianSlope C F x y) (hessianSlope C' F' x y) := by
  let ys (i j : TorusSite N) : Fin 4 → TorusSite N := Fin.cons j (Fin.cons i ![x, y])
  let D := A * B * convexExpMass ρ ^ 2 * env ρ 1 ![x, y]
  have hsum : (∑ i, ∑ j, A * B * env ρ 1 (ys i j)) ≤ D := by
    simp only [← mul_sum]
    simpa only [ys, D, mul_assoc] using
      mul_le_mul_of_nonneg_left (Fit.envelope_sum_two hρ ![x, y]) (mul_nonneg hA hB)
  have scalar (G G' : Matrix (TorusSite N) (TorusSite N) ℝ)
      (hG : ∀ i j, |G i j| ≤ 2 * (A * B) * env ρ 1 (ys i j) * d) (he : ∀ i j, G' i j = G i j) :
      |(1 / 2 : ℝ) * ∑ i, ∑ j, G' i j| ≤ D * d := by
    simp_rw [he]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb : |∑ i, ∑ j, G i j| ≤ ∑ i, ∑ j, 2 * (A * B) * env ρ 1 (ys i j) * d :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => hG i j))
    refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
    have hsum' := mul_le_mul_of_nonneg_right hsum hd
    simp only [← sum_mul, ← mul_sum] at hsum' ⊢
    convert hsum' using 1; ring
  have vals {M : Matrix (TorusSite N) (TorusSite N) ℝ} {K : (Fin 4 → TorusSite N) → ℝ}
      (hM : ∀ i j, |M i j| ≤ A) (hK : ∀ xs, |K xs| ≤ B * env ρ 1 xs) :
      |hessianSlope M K x y| ≤ D := by
    unfold hessianSlope
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb : |∑ i, ∑ j, M i j * K (ys i j)| ≤ ∑ i, ∑ j, A * B * env ρ 1 (ys i j) :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hM i j) (hK _) (abs_nonneg _) hA))
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
      (hb.trans hsum)
  refine ⟨vals (fun i j => (hC i j).left) (fun xs => (hF xs).left),
    vals (fun i j => (hC i j).right) (fun xs => (hF xs).right), ?_⟩
  unfold hessianSlope
  rw [← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  apply scalar _ _ ?_ (fun _ _ => rfl)
  intro i j
  exact ((hC i j).mul (hF (ys i j))).diff.trans_eq (by ring)

end Phi44.Proofs.Fixed
