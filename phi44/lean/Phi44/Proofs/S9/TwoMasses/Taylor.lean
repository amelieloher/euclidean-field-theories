module

public import Phi44.Proofs.S9.TwoMasses.Score
public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-! Directional Taylor estimates for the curvature in Step 3 of Proposition 9.3. -/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

private theorem derivative_basis_sum {k : ℕ} (z : TorusField N) (v : Fin k → TorusField N) :
    iteratedFDeriv ℝ k H z v =
      ∑ xs : Fin k → TorusSite N, (∏ i, v i (xs i)) * derivEntry k H z xs := by
  let T := iteratedFDeriv ℝ k H z
  have he : v = fun i => ∑ x, v i x • Pi.single x 1 := funext fun i => pi_eq_sum_univ' (v i)
  calc
    _ = T (fun i => ∑ x, v i x • Pi.single x 1) := congrArg T he
    _ = _ := by
      change T.toMultilinearMap (fun i => ∑ x, v i x • Pi.single x 1) = _
      rw [MultilinearMap.map_sum]
      simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
      rfl

private theorem envelope_contract {k : ℕ} (z : TorusField N) (v : Fin k → TorusField N)
    (r E : ℝ) (hd : ∀ xs, |derivEntry k H z xs| ≤ E * env r 1 xs) :
    |iteratedFDeriv ℝ k H z v| ≤
      E * ∑ a : TorusSite N, ∏ i, ∑ x : TorusSite N, Real.exp (-r * torusDist a x) * |v i x| := by
  classical
  rw [derivative_basis_sum]
  calc
    _ ≤ ∑ xs : Fin k → TorusSite N, |(∏ i, v i (xs i)) * derivEntry k H z xs| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ xs : Fin k → TorusSite N, (∏ i, |v i (xs i)|) * (E * env r 1 xs) := by
      apply sum_le_sum
      intro xs _
      rw [abs_mul, abs_prod]
      exact mul_le_mul_of_nonneg_left (hd xs) (prod_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by
      simp only [env, Pi.one_apply, one_mul, mul_left_comm _ E, ← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro xs _
      rw [Real.exp_sum, ← prod_mul_distrib]
      simp only [mul_comm (|v _ _|)]

private theorem envelope_row_sq (r : ℝ) (hr : 0 < r) (a : TorusSite N) (v : TorusField N) :
    (∑ x, Real.exp (-r * torusDist a x) * |v x|) ^ 2 ≤
      convexExpMass r * ∑ x, Real.exp (-r * torusDist a x) * v x ^ 2 := by
  let w (x : TorusSite N) := Real.exp (-r * torusDist a x)
  have he (x : TorusSite N) : Real.sqrt (w x) * (Real.sqrt (w x) * |v x|) = w x * |v x| := by
    rw [← mul_assoc, Real.mul_self_sqrt (Real.exp_pos _).le]
  have hsq (x : TorusSite N) : (Real.sqrt (w x) * |v x|) ^ 2 = w x * v x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le, sq_abs]
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * |v x|)
  have hw (x : TorusSite N) : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt (Real.exp_pos _).le
  simp_rw [he, hw, hsq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (convex_sum_exp r hr a) (by positivity))

private theorem sum_const_exp {r : ℝ} (a : TorusSite N) :
    (∑ x : TorusSite N, Real.exp (-r * torusDist a x) * |(1 : TorusField N) x|) =
      ∑ x, Real.exp (-r * torusDist a x) := by
  simp only [Pi.one_apply, abs_one, mul_one]

/-- The third derivative evaluated on constant fields has an extensive bound. -/
public theorem twoMasses_third_constant {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E) (z : TorusField N)
    (hd : ∀ xs, |derivEntry 3 H z xs| ≤ E * env r 1 xs) :
    |iteratedFDeriv ℝ 3 H z (fun _ => 1)| ≤ E * (convexExpMass r) ^ 3 * (N : ℝ) ^ 4 := by
  refine (envelope_contract z (fun _ => 1) r E hd).trans ?_
  simp only [prod_const, card_univ, Fintype.card_fin, sum_const_exp]
  have hb (a : TorusSite N) :
      (∑ x, Real.exp (-r * torusDist a x)) ^ 3 ≤ (convexExpMass r) ^ 3 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.exp_nonneg _) (convex_sum_exp r hr a) 3
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hb a) hE).trans_eq (by
    simp only [sum_const, card_univ, TorusSite, Fintype.card_pi, ZMod.card, prod_const,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    ring)

/-- Two arbitrary directions in the quartic derivative cost their square
sum, rather than their maximum squared times the volume. -/
public theorem twoMasses_fourth_two_directions {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (z v : TorusField N) (hd : ∀ xs, |derivEntry 4 H z xs| ≤ E * env r 1 xs) :
    |iteratedFDeriv ℝ 4 H z ![v, v, 1, 1]| ≤
      E * (convexExpMass r) ^ 4 * ∑ x, v x ^ 2 := by
  let K := convexExpMass r
  let A (a : TorusSite N) := ∑ x : TorusSite N, Real.exp (-r * torusDist a x)
  let B (a : TorusSite N) := ∑ x : TorusSite N, Real.exp (-r * torusDist a x) * |v x|
  let S (a : TorusSite N) := ∑ x : TorusSite N, Real.exp (-r * torusDist a x) * v x ^ 2
  have hK := convexExpMass_pos hr
  have hprod (a : TorusSite N) : B a ^ 2 * A a ^ 2 ≤ K ^ 3 * S a := by
    have hB := envelope_row_sq r hr a v
    have hA := pow_le_pow_left₀ (show 0 ≤ A a by positivity) (convex_sum_exp r hr a) 2
    exact (mul_le_mul hB hA (sq_nonneg _) (by positivity)).trans_eq (by ring)
  refine (envelope_contract z ![v, v, 1, 1] r E hd).trans ?_
  have hterm (a : TorusSite N) :
      (∏ i : Fin 4, ∑ x, Real.exp (-r * torusDist a x) * |(![v, v, 1, 1] i : TorusField N) x|) =
        B a ^ 2 * A a ^ 2 := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sum_const_exp, A, B]
    ring
  simp_rw [hterm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hprod a) hE).trans ?_
  rw [← mul_sum]
  have hS : ∑ a, S a ≤ K * ∑ x, v x ^ 2 := by
    unfold S
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro x _
    rw [← sum_mul]
    simp_rw [torusDist_comm _ x]
    exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr x) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity)) hE).trans_eq (by ring)

private theorem iterated_path_deriv {k : ℕ} (hH : ContDiff ℝ ∞ H)
    (base v : TorusField N) (w : Fin k → TorusField N) (t : ℝ) :
    HasDerivAt (fun u : ℝ => iteratedFDeriv ℝ k H (base + u • v) w)
      (iteratedFDeriv ℝ (k + 1) H (base + t • v) (Fin.cons v w)) t := by
  let F (z : TorusField N) := iteratedFDeriv ℝ k H z w
  have hd := hH.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast WithTop.coe_lt_top k)
    (base + t • v)
  have hF : DifferentiableAt ℝ F (base + t • v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ w).differentiableAt.comp _ hd
  have hpath : HasDerivAt (fun u : ℝ => base + u • v) v t := by
    let A : ℝ →L[ℝ] TorusField N := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hh := A.hasFDerivAt.hasDerivAt (x := t)
    have h1 : A 1 = v := one_smul ℝ v
    rw [h1] at hh
    exact hh.const_add base
  have he := hF.hasFDerivAt.comp_hasDerivAt t hpath
  change HasDerivAt _ (fderiv ℝ F (base + t • v) v) t at he
  rw [hd.iteratedFDeriv_succ_apply_left']
  exact he

private theorem abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ C) :
    |f 1 - f 0| ≤ C := by
  simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => by simpa only [Real.norm_eq_abs] using hC t ⟨ht.1, ht.2.le⟩)

private theorem abs_sub_le_of_hasDerivAt₂ {f f' f'' : ℝ → ℝ} {C : ℝ} (hC₀ : 0 ≤ C)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hzero : f' 0 = 0) (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ C) :
    |f 1 - f 0| ≤ C := by
  apply abs_sub_le_of_hasDerivAt hf
  intro t ht
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (hf' u).hasDerivWithinAt (s := Set.Icc 0 1))
    (fun u hu => by simpa only [Real.norm_eq_abs] using hC u ⟨hu.1, hu.2.le⟩) t ht
  rw [hzero, sub_zero, Real.norm_eq_abs, sub_zero] at hb
  exact hb.trans (mul_le_of_le_one_right hC₀ ht.2)

/-- The quadratic variation of the constant-direction curvature when its
linear contribution in the displacement vanishes. -/
public theorem twoMasses_curvature_quadratic {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (hH : ContDiff ℝ ∞ H) (base v : TorusField N)
    (hzero : iteratedFDeriv ℝ 3 H base ![v, 1, 1] = 0)
    (hb : ∀ z xs, |derivEntry 4 H z xs| ≤ E * env r 1 xs) :
    |twoMassesCurvature H 1 (base + v) - twoMassesCurvature H 1 base| ≤
      E * convexExpMass r ^ 4 * ∑ x, v x ^ 2 := by
  let F (t : ℝ) := twoMassesCurvature H 1 (base + t • v)
  let F' (t : ℝ) := iteratedFDeriv ℝ 3 H (base + t • v) ![v, 1, 1]
  let F'' (t : ℝ) := iteratedFDeriv ℝ 4 H (base + t • v) ![v, v, 1, 1]
  have hF (t : ℝ) : HasDerivAt F (F' t) t := iterated_path_deriv hH base v ![1, 1] t
  have hF' (t : ℝ) : HasDerivAt F' (F'' t) t := iterated_path_deriv hH base v ![v, 1, 1] t
  have h0 : F' 0 = 0 := by simpa only [F', zero_smul, add_zero] using hzero
  have hC (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) :
      |F'' t| ≤ E * convexExpMass r ^ 4 * ∑ x, v x ^ 2 :=
    twoMasses_fourth_two_directions hr hE _ v (hb _)
  have he := abs_sub_le_of_hasDerivAt₂ (by positivity) hF hF' h0 hC
  simpa only [F, one_smul, zero_smul, add_zero] using he

/-- Variation of the curvature along an increment of the constant field. -/
public theorem twoMasses_curvature_constant {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (hH : ContDiff ℝ ∞ H) (a : ℝ)
    (hb : ∀ z xs, |derivEntry 3 H z xs| ≤ E * env r 1 xs) :
    |twoMassesCurvature H 1 (fun _ => a) - twoMassesCurvature H 1 0| ≤
      E * convexExpMass r ^ 3 * (N : ℝ) ^ 4 * |a| := by
  let v : TorusField N := a • (1 : TorusField N)
  let F (t : ℝ) := twoMassesCurvature H 1 (0 + t • v)
  let F' (t : ℝ) := iteratedFDeriv ℝ 3 H (0 + t • v) ![v, 1, 1]
  have hF (t : ℝ) : HasDerivAt F (F' t) t := iterated_path_deriv hH 0 v ![1, 1] t
  have hC (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) :
      |F' t| ≤ E * convexExpMass r ^ 3 * (N : ℝ) ^ 4 * |a| := by
    let T := iteratedFDeriv ℝ 3 H (0 + t • v)
    have he : ![v, (1 : TorusField N), 1] = Function.update (fun _ : Fin 3 => (1 : TorusField N)) 0 v := by
      funext i
      fin_cases i <;> rfl
    change |T ![v, 1, 1]| ≤ _
    rw [he, show v = a • (1 : TorusField N) from rfl, T.map_update_smul,
      Function.update_eq_self, smul_eq_mul, abs_mul, mul_comm |a|]
    exact mul_le_mul_of_nonneg_right (twoMasses_third_constant hr hE _ (hb _)) (abs_nonneg _)
  have he := abs_sub_le_of_hasDerivAt hF hC
  have hv : v = fun _ => a := by
    funext x
    exact mul_one a
  simpa only [F, one_smul, zero_smul, zero_add, hv] using he

/-- Translation invariance kills the linear term in any zero-sum direction
at a constant base field. -/
public theorem twoMasses_third_zeroSum (hH : ContDiff ℝ ∞ H)
    (hs : IsLatticeSymmetric H) (a : ℝ) (v : TorusField N) (hv : ∑ x, v x = 0) :
    iteratedFDeriv ℝ 3 H (fun _ => a) ![v, 1, 1] = 0 := by
  let L (y : TorusSite N) : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + y)
  let z : TorusField N := fun _ => a
  let T := iteratedFDeriv ℝ 3 H z
  let w : Fin 3 → TorusField N := fun _ => 1
  have he (u : TorusField N) : ![u, (1 : TorusField N), 1] = Function.update w 0 u := by
    funext i
    fin_cases i <;> rfl
  have hsym (y : TorusSite N) : T ![L y v, 1, 1] = T ![v, 1, 1] := by
    have hh := (L y).iteratedFDeriv_comp_right hH (x := z) (i := 3) (by norm_num)
    have hcomp : H ∘ L y = H := funext (hs.1 y)
    rw [hcomp] at hh
    have hz : L y z = z := rfl
    have h1 : L y 1 = 1 := rfl
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def,
      hz, T, show (fun i => L y (![v, 1, 1] i)) = ![L y v, 1, 1] by
        funext i; fin_cases i <;> exact rfl] using (congrArg (fun P : TorusField N [×3]→L[ℝ] ℝ => P ![v, 1, 1]) hh).symm
  have hsum : ∑ y, L y v = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.zero_apply]
    change (∑ y, v (x + y)) = 0
    rw [← hv]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have he' : (∑ _y : TorusSite N, T ![v, 1, 1]) = 0 := calc
    _ = ∑ y, T ![L y v, 1, 1] := sum_congr rfl fun y _ => (hsym y).symm
    _ = T (Function.update w 0 (∑ y, L y v)) := by
      simp only [he]
      exact (T.toMultilinearMap.map_update_sum univ 0 (fun y => L y v) w).symm
    _ = 0 := by rw [hsum]; exact T.map_coord_zero 0 (Function.update_self _ _ _)
  have hn : Fintype.card (TorusSite N) ≠ 0 := Fintype.card_ne_zero
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero, hn, false_or] using he'

/-- The linear term in the Gaussian comparison vanishes by evenness. -/
public theorem twoMasses_third_at_zero (hH : ContDiff ℝ ∞ H)
    (he : ∀ z, H (-z) = H z) (v : TorusField N) :
    iteratedFDeriv ℝ 3 H 0 ![v, 1, 1] = 0 := by
  let L : TorusField N →L[ℝ] TorusField N := -ContinuousLinearMap.id ℝ _
  let T := iteratedFDeriv ℝ 3 H (0 : TorusField N)
  have hh := L.iteratedFDeriv_comp_right hH (x := (0 : TorusField N)) (i := 3) (by norm_num)
  rw [show H ∘ L = H by exact funext he, map_zero] at hh
  have ha := congrArg (fun P : TorusField N [×3]→L[ℝ] ℝ => P ![v, 1, 1]) hh
  change T ![v, 1, 1] = T (fun i => L (![v, 1, 1] i)) at ha
  have hv : (fun i => L (![v, 1, 1] i)) = fun i => (-1 : ℝ) • (![v, 1, 1] i) := by
    funext i
    simp only [L, neg_apply, ContinuousLinearMap.id_apply, neg_one_smul]
  rw [hv, T.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ha
  norm_num at ha
  linarith only [ha]

end Phi44.Proofs
