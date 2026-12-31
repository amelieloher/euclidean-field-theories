module

public import Phi44.Proofs.S8a.Expand.Taylor
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Summing Taylor terms in the growing envelope at its original rate, lines 1842–1846. -/

open Finset MeasureTheory
open scoped ContDiff Interval

namespace Phi44.Proofs.Expand

variable {N : ℕ} {r : ℝ}

private noncomputable def kernel (r : ℝ) (x y : TorusSite N) : ℝ :=
  Real.exp (-r * torusDist x y)

private noncomputable def weight (r : ℝ) {k : ℕ} (xs : Fin k → TorusSite N) (x : TorusSite N) : ℝ :=
  Real.exp (-r * ∑ i, torusDist x (xs i))

private theorem weight_prepend {k j : ℕ} (xs : Fin k → TorusSite N) (ys : Fin j → TorusSite N)
    (x : TorusSite N) :
    weight r (segmentIndices xs ys) x = weight r xs x * ∏ i, kernel r x (ys i) := by
  unfold weight kernel
  rw [sum_segmentIndices, mul_add, Real.exp_add, ← Real.exp_sum]
  rw [← mul_sum]

private theorem envelope_eq [NeZero N] {k : ℕ} (xs : Fin k → TorusSite N) (φ : TorusField N) :
    envGrowth r 1 xs φ = ∑ x, weight r xs x * ∑ z, kernel r x z * Real.exp |φ z| := by
  simp only [envGrowth, Pi.one_apply, one_mul, Real.exp_add, weight, kernel]

private theorem sum_weight_exp {X : Type*} [Fintype X] (q p : X → ℝ) (j : ℕ) :
    (∑ ys : Fin (j + 1) → X, (∏ i, q (ys i)) * ∑ i, p (ys i)) =
      (j + 1 : ℝ) * (∑ z, q z) ^ j * ∑ z, q z * p z := by
  classical
  have hp (l : ℕ) : (∑ ys : Fin l → X, ∏ i, q (ys i)) = (∑ z, q z) ^ l := by
    rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  induction j with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => X)).sum_comp, Fintype.sum_prod_type]
    simp
  | succ j ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (j + 1 + 1) => X)).sum_comp, Fintype.sum_prod_type]
    have hsplit (z : X) (ys : Fin (j + 1) → X) :
        (∏ i, q (Fin.cons (α := fun _ => X) z ys i)) * ∑ i, p (Fin.cons (α := fun _ => X) z ys i) =
          q z * (∏ i, q (ys i)) * p z + q z * ((∏ i, q (ys i)) * ∑ i, p (ys i)) := by
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [Fin.consEquiv_apply, hsplit, sum_add_distrib, ← mul_sum, ← sum_mul, hp, ih,
      Nat.cast_succ, pow_succ]
    have he : (∑ x, q x * ((∑ z, q z) ^ j * ∑ z, q z) * p x) =
        (∑ z, q z) * (∑ z, q z) ^ j * ∑ x, q x * p x := by
      rw [mul_sum (a := (∑ z, q z) * (∑ z, q z) ^ j)]
      exact sum_congr rfl fun x _ => by ring
    rw [he]
    ring

private noncomputable def maxEntry (φ : TorusField N) {j : ℕ} (ys : Fin j → TorusSite N)
    (z : TorusSite N) : ℝ :=
  univ.sup' univ_nonempty (fun i => |φ (Fin.cons (α := fun _ => TorusSite N) z ys i)|)

private theorem abs_le_maxEntry_zero (φ : TorusField N) {j : ℕ} (ys : Fin j → TorusSite N)
    (z : TorusSite N) : |φ z| ≤ maxEntry φ ys z := by
  exact le_sup' (fun i => |φ (Fin.cons (α := fun _ => TorusSite N) z ys i)|) (mem_univ 0)

private theorem abs_le_maxEntry_succ (φ : TorusField N) {j : ℕ} (ys : Fin j → TorusSite N)
    (z : TorusSite N) (i : Fin j) : |φ (ys i)| ≤ maxEntry φ ys z := by
  exact le_sup' (fun i => |φ (Fin.cons (α := fun _ => TorusSite N) z ys i)|) (mem_univ i.succ)

private theorem exp_maxEntry_le (φ : TorusField N) {j : ℕ} (ys : Fin j → TorusSite N)
    (z : TorusSite N) : Real.exp (maxEntry φ ys z) ≤ Real.exp |φ z| + ∑ i, Real.exp |φ (ys i)| := by
  let f (i : Fin (j + 1)) := |φ (Fin.cons (α := fun _ => TorusSite N) z ys i)|
  obtain ⟨i, hi, hmax⟩ := exists_max_image univ f univ_nonempty
  have h : maxEntry φ ys z ≤ f i := sup'_le _ _ hmax
  refine (Real.exp_le_exp.mpr h).trans ?_
  have h' := single_le_sum (f := fun i => Real.exp (f i)) (fun _ _ => Real.exp_nonneg _) hi
  rwa [Fin.sum_univ_succ] at h'

private theorem polynomial_product {j : ℕ} (φ : TorusField N) (ys : Fin (j + 1) → TorusSite N) :
    (↑(j + 1).factorial : ℝ)⁻¹ * (∏ i, |φ (ys i)|) ≤ ∑ i, Real.exp |φ (ys i)| := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image univ (fun i => |φ (ys i)|) univ_nonempty
  calc
    _ ≤ (↑(j + 1).factorial : ℝ)⁻¹ * (∏ _ : Fin (j + 1), |φ (ys i)|) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax) (by positivity)
    _ = |φ (ys i)| ^ (j + 1) / (j + 1).factorial := by
      rw [prod_const, card_univ, Fintype.card_fin, div_eq_mul_inv, mul_comm]
    _ ≤ Real.exp |φ (ys i)| := Real.pow_div_factorial_le_exp _ (abs_nonneg _) _
    _ ≤ _ := single_le_sum (f := fun i => Real.exp |φ (ys i)|) (fun _ _ => Real.exp_nonneg _) hi

/-- A nonconstant Taylor coefficient bounded by the envelope at zero. -/
public theorem segment_coeff_bound [NeZero N] {H : TorusField N → ℝ} {k j : ℕ}
    (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ys : Fin (k + (j + 1)) → TorusSite N,
      |derivEntry (k + (j + 1)) H 0 ys| ≤ B * env r 1 ys)
    (xs : Fin k → TorusSite N) (φ : TorusField N) :
    |(↑(j + 1).factorial : ℝ)⁻¹ * segmentJet H xs φ (j + 1) 0| ≤
      B * ((j + 1 : ℝ) * convexExpMass r ^ j) * envGrowth r 1 xs φ := by
  let W := weight r xs
  let K := kernel (N := N) r
  let E (z : TorusSite N) := Real.exp |φ z|
  have hmass (x : TorusSite N) : ∑ y, K x y ≤ convexExpMass r := convex_sum_exp r hr x
  have henv (ys : Fin (j + 1) → TorusSite N) :
      env r 1 (segmentIndices xs ys) = ∑ x, W x * ∏ i, K x (ys i) := by
    unfold env
    simp only [Pi.one_apply, one_mul]
    change ∑ x, weight r (segmentIndices xs ys) x = _
    simp only [weight_prepend, W, K]
  unfold segmentJet
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ ys : Fin (j + 1) → TorusSite N, (B * ∑ x, W x * ∏ i, K x (ys i)) * ∑ i, E (ys i) := by
      refine sum_le_sum fun ys _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (↑(j + 1).factorial : ℝ)⁻¹),
        Finset.abs_prod, zero_smul, ← mul_assoc, mul_comm]
      apply mul_le_mul ((h _).trans_eq (congrArg (B * ·) (henv ys))) (polynomial_product φ ys)
      · positivity
      · exact mul_nonneg hB (sum_nonneg fun x _ => mul_nonneg (Real.exp_nonneg _)
            (prod_nonneg fun _ _ => Real.exp_nonneg _))
    _ = B * ∑ x, W x * ((j + 1 : ℝ) * (∑ y, K x y) ^ j * ∑ z, K x z * E z) := by
      calc
        _ = B * ∑ ys : Fin (j + 1) → TorusSite N, ∑ x, W x *
            ((∏ i, K x (ys i)) * ∑ i, E (ys i)) := by
          rw [mul_sum]
          refine sum_congr rfl fun ys _ => ?_
          rw [mul_assoc, sum_mul]
          apply congrArg (B * ·)
          exact sum_congr rfl fun x _ => by ring
        _ = _ := by
          rw [sum_comm]
          apply congrArg (B * ·)
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_weight_exp (K x) E j, mul_sum]
    _ ≤ _ := by
      rw [envelope_eq, mul_assoc, mul_sum (a := (j + 1 : ℝ) * convexExpMass r ^ j)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hB
      rw [show (j + 1 : ℝ) * convexExpMass r ^ j * (W x * ∑ z, K x z * E z) =
        W x * ((j + 1 : ℝ) * convexExpMass r ^ j * ∑ z, K x z * E z) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.exp_nonneg _)
          (hmass x) _) (by positivity)) (sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _)
          (Real.exp_nonneg _))) (Real.exp_nonneg _)

private theorem sum_remainder_weights [NeZero N] {k n : ℕ} (hr : 0 < r)
    (xs : Fin k → TorusSite N) (φ : TorusField N) :
    (∑ x, ∑ ys : Fin (n + 1) → TorusSite N, ∑ z,
      (weight r xs x * (∏ i, kernel r x (ys i)) * kernel r x z) *
        (Real.exp |φ z| + ∑ i, Real.exp |φ (ys i)|)) ≤
      (n + 2 : ℝ) * convexExpMass r ^ (n + 1) * envGrowth r 1 xs φ := by
  let W := weight r xs
  let K := kernel (N := N) r
  let E (z : TorusSite N) := Real.exp |φ z|
  have hmass (x : TorusSite N) : ∑ y, K x y ≤ convexExpMass r := convex_sum_exp r hr x
  have hp (x : TorusSite N) :
      (∑ ys : Fin (n + 1) → TorusSite N, ∏ i, K x (ys i)) = (∑ z, K x z) ^ (n + 1) := by
    rw [← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fin]
  rw [envelope_eq, mul_sum]
  refine sum_le_sum fun x _ => ?_
  change (∑ ys : Fin (n + 1) → TorusSite N, ∑ z,
      (W x * (∏ i, K x (ys i)) * K x z) * (E z + ∑ i, E (ys i))) ≤
    (n + 2 : ℝ) * convexExpMass r ^ (n + 1) * (W x * ∑ z, K x z * E z)
  have he (ys : Fin (n + 1) → TorusSite N) :
      (∑ z, (W x * (∏ i, K x (ys i)) * K x z) * (E z + ∑ i, E (ys i))) =
        (W x * (∏ i, K x (ys i))) * (∑ z, K x z * E z) +
          (W x * (∑ z, K x z)) * ((∏ i, K x (ys i)) * ∑ i, E (ys i)) := by
    rw [mul_sum, mul_sum (a := W x), sum_mul]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    ring
  simp only [he, sum_add_distrib, ← sum_mul, ← mul_sum, hp, sum_weight_exp (K x) E n]
  rw [show (W x * (∑ z, K x z) ^ (n + 1)) * (∑ z, K x z * E z) +
      (W x * ∑ z, K x z) * ((n + 1 : ℝ) * (∑ z, K x z) ^ n * ∑ z, K x z * E z) =
        (n + 2 : ℝ) * (∑ z, K x z) ^ (n + 1) * (W x * ∑ z, K x z * E z) by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.exp_nonneg _) (hmass x) _)
      (by positivity)) (mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ =>
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))

/-- The order-eight remainder estimate of line 1846 before the Taylor coefficients are added. -/
public theorem segment_remainder_bound [NeZero N] {H : TorusField N → ℝ} {a k n : ℕ}
    (hH : ContDiff ℝ a H) (hn : k + (n + 1) ≤ a) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (h : DerivBound r (k + (n + 1)) H B)
    (xs : Fin k → TorusSite N) (φ : TorusField N) :
    |∫ s in (0 : ℝ)..1, (1 - s) ^ n / n.factorial * segmentJet H xs φ (n + 1) s| ≤
      B * ((n + 2 : ℝ) * convexExpMass r ^ (n + 1)) * envGrowth r 1 xs φ := by
  let W := weight r xs
  let K := kernel (N := N) r
  let U (ys : Fin (n + 1) → TorusSite N) (z : TorusSite N) := maxEntry φ ys z
  let Q (s : ℝ) := (1 - s) ^ n / n.factorial
  let P (x : TorusSite N) (ys : Fin (n + 1) → TorusSite N) (z : TorusSite N) :=
    W x * (∏ i, K x (ys i)) * K x z
  let major (x : TorusSite N) (ys : Fin (n + 1) → TorusSite N) (z : TorusSite N) (s : ℝ) :=
    P x ys z * (Q s * (U ys z ^ (n + 1) * Real.exp (U ys z * s)))
  have hp (x ys z) : 0 ≤ P x ys z :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun _ _ => Real.exp_nonneg _))
      (Real.exp_nonneg _)
  have hu (ys z) : 0 ≤ U ys z := (abs_nonneg _).trans (abs_le_maxEntry_zero φ ys z)
  have hc (x ys z) : Continuous (major x ys z) := by unfold major Q; fun_prop
  have hz (x ys) : Continuous (fun s => ∑ z, major x ys z s) := continuous_finsetSum _ fun z _ => hc x ys z
  have hy (x) : Continuous (fun s => ∑ ys, ∑ z, major x ys z s) :=
    continuous_finsetSum _ fun ys _ => hz x ys
  have hmajor : Continuous (fun s => B * ∑ x, ∑ ys, ∑ z, major x ys z s) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ => hy x)
  have hleft : Continuous (fun s => |Q s * segmentJet H xs φ (n + 1) s|) := by
    exact Continuous.abs ((by unfold Q; fun_prop : Continuous Q).mul (segmentJet_continuous hH hn xs φ))
  have hbound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      |Q s * segmentJet H xs φ (n + 1) s| ≤ B * ∑ x, ∑ ys, ∑ z, major x ys z s := by
    have hQ : 0 ≤ Q s := div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (Nat.cast_nonneg _)
    have hprod (ys z) : ∏ i, |φ (ys i)| ≤ U ys z ^ (n + 1) := by
      have hh := prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset (Fin (n + 1)))) => abs_nonneg (φ (ys i)))
        (fun i _ => abs_le_maxEntry_succ φ ys z i)
      simpa only [prod_const, card_univ, Fintype.card_fin] using hh
    unfold segmentJet
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ ys : Fin (n + 1) → TorusSite N, Q s * (∏ i, |φ (ys i)|) *
          (B * envGrowth r 1 (segmentIndices xs ys) (s • φ)) := by
        refine sum_le_sum fun ys _ => ?_
        rw [abs_mul, abs_mul, Finset.abs_prod, abs_of_nonneg hQ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg hQ (prod_nonneg fun _ _ => abs_nonneg _))
      _ = B * ∑ x, ∑ ys : Fin (n + 1) → TorusSite N, ∑ z,
          P x ys z * (Q s * ((∏ i, |φ (ys i)|) * Real.exp (|φ z| * s))) := by
        let T (ys : Fin (n + 1) → TorusSite N) := ∏ i, |φ (ys i)|
        let F (x : TorusSite N) (ys : Fin (n + 1) → TorusSite N) :=
          W x * ∏ i, K x (ys i)
        let G (x z : TorusSite N) := K x z * Real.exp (s * |φ z|)
        have he (ys : Fin (n + 1) → TorusSite N) :
            envGrowth r 1 (segmentIndices xs ys) (s • φ) = ∑ x, F x ys * ∑ z, G x z := by
          simp only [envelope_eq, weight_prepend, Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg hs.1, F, G, W, K]
        simp only [he]
        change (∑ ys, Q s * T ys * (B * ∑ x, F x ys * ∑ z, G x z)) = _
        calc
          _ = B * ∑ ys, ∑ x, ∑ z, Q s * T ys * (F x ys * G x z) := by
            rw [mul_sum]
            refine sum_congr rfl fun ys _ => ?_
            rw [mul_left_comm, mul_sum]
            apply congrArg (B * ·)
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum, mul_sum]
          _ = _ := by
            rw [sum_comm]
            apply congrArg (B * ·)
            refine sum_congr rfl fun x _ => sum_congr rfl fun ys _ => sum_congr rfl fun z _ => ?_
            dsimp only [T, F, G, P]
            rw [mul_comm s |φ z|]
            ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun ys _ =>
          sum_le_sum fun z _ => ?_) hB
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hQ) (hp x ys z)
        exact mul_le_mul (hprod ys z) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (abs_le_maxEntry_zero φ ys z) hs.1)) (Real.exp_nonneg _)
          (pow_nonneg (hu ys z) _)
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, |Q s * segmentJet H xs φ (n + 1) s| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, B * ∑ x, ∑ ys, ∑ z, major x ys z s :=
      intervalIntegral.integral_mono_on zero_le_one (hleft.intervalIntegrable 0 1) (hmajor.intervalIntegrable 0 1) hbound
    _ = B * ∑ x, ∑ ys, ∑ z, P x ys z *
        (∫ s in (0 : ℝ)..1, Q s * (U ys z ^ (n + 1) * Real.exp (U ys z * s))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun x _ => ((hy x).intervalIntegrable 0 1))]
      apply congrArg (B * ·)
      refine sum_congr rfl fun x _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun ys _ => ((hz x ys).intervalIntegrable 0 1))]
      refine sum_congr rfl fun ys _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun z _ => ((hc x ys z).intervalIntegrable 0 1))]
      exact sum_congr rfl fun z _ => intervalIntegral.integral_const_mul _ _
    _ ≤ B * ∑ x, ∑ ys, ∑ z, P x ys z * (Real.exp |φ z| + ∑ i, Real.exp |φ (ys i)|) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun ys _ =>
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hp x ys z)) hB
      exact (exp_taylor_remainder_le n (hu ys z)).trans (exp_maxEntry_le φ ys z)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_remainder_weights hr xs φ) hB

end Phi44.Proofs.Expand
