module

public import Phi44.Proofs.S8a.JContract.Envelope
import Phi44.Proofs.S8a.JContract.Geometry
import Phi44.Proofs.S7.Capacity.Paths
import Phi44.Proofs.S7.Ref.TorusDistance

/-!
# The zero-total quartic contraction

The subtraction at the first tensor index in paper lines 1975–1981.
-/

open Matrix Finset

namespace Phi44.Proofs.JContract

variable {b N : ℕ} [NeZero b] [NeZero N]

@[expose] public noncomputable def quarticDifference
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (xs : Fin 4 → TorusSite (b * N)) (ys : Fin 4 → TorusSite N) : ℝ :=
  (∏ i, J (xs i) (ys i)) - ∏ i, J (xs 0) (ys i)

private theorem row_total_zero (F : (Fin 4 → TorusSite (b * N)) → ℝ)
    (hF : TensorTranslationInvariant F) (hzero : tensorTotal F = 0) (x : TorusSite (b * N)) :
    ∑ ys : Fin 3 → TorusSite (b * N), F (Fin.cons x ys) = 0 := by
  let e : (Fin 3 → TorusSite (b * N)) ≃ (Fin 3 → TorusSite (b * N)) :=
    Equiv.addRight (fun _ => x)
  rw [← e.sum_comp]
  calc
    _ = tensorTotal F := by
      unfold tensorTotal
      exact sum_congr rfl fun ys _ => by
        convert hF x (Fin.cons 0 ys) using 2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · rfl
    _ = _ := hzero

/-- Subtracting the product anchored at index zero preserves the contraction. -/
public theorem contractSubtract (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (F : (Fin 4 → TorusSite (b * N)) → ℝ)
    (hF : TensorTranslationInvariant F) (hzero : tensorTotal F = 0) (ys : Fin 4 → TorusSite N) :
    contract (fun _ => J) F ys = ∑ xs, F xs * quarticDifference J xs ys := by
  have hz : (∑ xs : Fin 4 → TorusSite (b * N), F xs * ∏ i, J (xs 0) (ys i)) = 0 := by
    rw [← (Fin.consEquiv (fun _ : Fin 4 => TorusSite (b * N))).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ← sum_mul]
    refine sum_eq_zero fun x _ => ?_
    have h : (∑ i, F ((Fin.consEquiv (fun _ : Fin 4 => TorusSite (b * N))) (x, i))) = 0 :=
      row_total_zero F hF hzero x
    rw [h, zero_mul]
  simp only [contract, quarticDifference, mul_sub, sum_sub_distrib, hz, sub_zero]

private theorem decay_shift (s : ℝ) (hs : 0 ≤ s)
    (x z y : TorusSite (b * N)) :
    decay s x y ≤ Real.exp (s * torusDist z x) * decay s z y := by
  simp only [decay, ← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (capacity_dist_triangle z x y) hs
  linarith only [h]

private theorem linkDifference (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {s H : ℝ} (hs : 0 ≤ s) (hH : 0 ≤ H)
    (hgrad : ∀ x y k, |J (x + unitSite k) y - J x y| ≤ H * decay s x (scaleSite b y))
    (x u : TorusSite (b * N)) (y : TorusSite N) :
    |J u y - J x y| ≤
      (2 * torusDist x u * H) * Real.exp (2 * s * torusDist x u) * decay s x (scaleSite b y) := by
  let E := Real.exp (2 * s * torusDist x u) * decay s x (scaleSite b y)
  have he : 0 ≤ E := (mul_pos (Real.exp_pos _) (decay_pos ..)).le
  have hstep (v) (hv : torusDist1 x v ≤ torusDist1 x u) (k) :
      |J (v + unitSite k) y - J v y| ≤ H * E := by
    refine (hgrad v y k).trans (mul_le_mul_of_nonneg_left
      ((decay_shift s hs v x (scaleSite b y)).trans ?_) hH)
    apply mul_le_mul_of_nonneg_right _ (decay_pos ..).le
    apply Real.exp_le_exp.mpr
    have hh : (torusDist1 x v : ℝ) ≤ torusDist1 x u := Nat.cast_le.mpr hv
    have hd := (torusDist_le_dist1 x v).trans (hh.trans (torusDist1_le_two_dist x u))
    nlinarith only [mul_le_mul_of_nonneg_left hd hs]
  have hp := capacity_abs_sub_torus_path (fun v => J v y) x u hstep
  exact (hp.trans (mul_le_mul_of_nonneg_right (torusDist1_le_two_dist x u)
    (mul_nonneg hH he))).trans_eq (by dsimp only [E]; ring)

private theorem productDifference₀ (a A B : Fin 4 → ℝ) (D : ℝ)
    (hA : ∀ i, 0 ≤ A i)
    (ha : ∀ i, |a i| ≤ A i) (hb : ∀ i, |B i| ≤ A i)
    (hD : 0 ≤ D)
    (hd : ∀ i, |a i - B i| ≤ D * A i)
    (h0 : a 0 = B 0) :
    |(∏ i, a i) - ∏ i, B i| ≤ (3 * D) * ∏ i, A i := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
  have he : a 0 * a 1 * a 2 * a 3 - B 0 * B 1 * B 2 * B 3 =
      a 0 * (a 1 - B 1) * a 2 * a 3 +
      a 0 * B 1 * (a 2 - B 2) * a 3 +
      a 0 * B 1 * B 2 * (a 3 - B 3) := by rw [← h0]; ring
  rw [he]
  have h₁ : |a 0 * (a 1 - B 1) * a 2 * a 3| ≤ D * (A 0 * A 1 * A 2 * A 3) := by
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (ha 0) (hd 1) (abs_nonneg _) (hA 0))
      (ha 2) (abs_nonneg _) (mul_nonneg (hA 0) (mul_nonneg hD (hA 1))))
      (ha 3) (abs_nonneg _) (mul_nonneg (mul_nonneg (hA 0) (mul_nonneg hD (hA 1))) (hA 2))).trans_eq (by ring)
  have h₂ : |a 0 * B 1 * (a 2 - B 2) * a 3| ≤ D * (A 0 * A 1 * A 2 * A 3) := by
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (ha 0) (hb 1) (abs_nonneg _) (hA 0))
      (hd 2) (abs_nonneg _) (mul_nonneg (hA 0) (hA 1)))
      (ha 3) (abs_nonneg _) (mul_nonneg (mul_nonneg (hA 0) (hA 1)) (mul_nonneg hD (hA 2)))).trans_eq (by ring)
  have h₃ : |a 0 * B 1 * B 2 * (a 3 - B 3)| ≤ D * (A 0 * A 1 * A 2 * A 3) := by
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (ha 0) (hb 1) (abs_nonneg _) (hA 0))
      (hb 2) (abs_nonneg _) (mul_nonneg (hA 0) (hA 1)))
      (hd 3) (abs_nonneg _) (mul_nonneg (mul_nonneg (hA 0) (hA 1)) (hA 2))).trans_eq (by ring)
  exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃)).trans_eq (by ring)

/-- Pointwise product difference, localized at any fine site. -/
public theorem quarticKernel
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hJ : ∀ x y, |J x y| ≤ M * decay s x (scaleSite b y))
    (hgrad : ∀ x y k, |J (x + unitSite k) y - J x y| ≤ (M / b) * decay s x (scaleSite b y))
    (xs : Fin 4 → TorusSite (b * N)) (ys : Fin 4 → TorusSite N) (z : TorusSite (b * N)) :
    let S := ∑ i, torusDist z (xs i)
    |quarticDifference J xs ys| ≤
      (12 * M ^ 4 / b) * (S * Real.exp (8 * s * S)) * ∏ i, decay s z (scaleSite b (ys i)) := by
  intro S
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hd (i) : torusDist z (xs i) ≤ S := single_le_sum (f := fun j => torusDist z (xs j))
    (fun _ _ => Real.sqrt_nonneg _) (mem_univ i)
  have hS : 0 ≤ S := (Real.sqrt_nonneg _ : 0 ≤ torusDist z (xs 0)).trans (hd 0)
  let A (i : Fin 4) := M * Real.exp (s * S) * decay s z (scaleSite b (ys i))
  have hentry (i j) : |J (xs j) (ys i)| ≤ A i := by
    refine (hJ _ _).trans ((mul_le_mul_of_nonneg_left (decay_shift s hs _ z _) hM).trans ?_)
    dsimp only [A]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd j) hs)) (decay_pos ..).le) hM
  let D := 4 * S / (b : ℝ) * Real.exp (4 * s * S)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hdiff (i) : |J (xs i) (ys i) - J (xs 0) (ys i)| ≤ D * A i := by
    have hdist : torusDist (xs 0) (xs i) ≤ 2 * S := by
      have hh := capacity_dist_triangle (xs 0) z (xs i)
      rw [torusDist_comm (xs 0) z] at hh
      linarith only [hh, hd 0, hd i]
    have hh := linkDifference J hs (div_nonneg hM hb.le) hgrad (xs 0) (xs i) (ys i)
    refine hh.trans ?_
    have hshift := decay_shift s hs (xs 0) z (scaleSite b (ys i))
    have hfac := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdist (show (0 : ℝ) ≤ 2 by norm_num)) (div_nonneg hM hb.le)
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hs))
    have hExp' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd 0) hs)
    have hfac₀ : 0 ≤ 2 * (2 * S) * (M / (b : ℝ)) := by positivity
    have hExp₀ : 0 ≤ Real.exp (2 * s * (2 * S)) := (Real.exp_pos _).le
    have hfinal := mul_le_mul
      (mul_le_mul hfac hExp (Real.exp_pos _).le hfac₀)
      (hshift.trans (mul_le_mul_of_nonneg_right hExp' (decay_pos ..).le))
      (decay_pos ..).le (mul_nonneg hfac₀ hExp₀)
    refine hfinal.trans_eq ?_
    dsimp only [D, A]
    ring_nf
  have h := productDifference₀ (fun i => J (xs i) (ys i)) A
    (fun i => J (xs 0) (ys i)) D
    (fun i => mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (decay_pos ..).le)
    (fun i => hentry i i) (fun i => hentry i 0) hD hdiff rfl
  refine h.trans_eq ?_
  dsimp only [A, D]
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hex : Real.exp (4 * s * S) * Real.exp ((4 : ℕ) * (s * S)) = Real.exp (8 * s * S) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
    ring
  linear_combination (12 * M ^ 4 / b * S * ∏ i, decay s z (scaleSite b (ys i))) * hex

end Phi44.Proofs.JContract
