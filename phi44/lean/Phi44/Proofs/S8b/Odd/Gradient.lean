module

public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S7.Coercive.Geometry
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.Fresh.Observable
import Phi44.Proofs.S7b.HsBl.ExpGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Taylor bound for a zero-linear odd observable

The Taylor argument in the proof of the gradient estimate at paper
lines 2516–2525, for the first and second derivatives.
-/

open scoped ContDiff

namespace Phi44.Proofs.Odd

variable {N : ℕ} [NeZero N] {H : TorusField N → ℂ} {k : ℕ}

/-- The next derivative supplies the derivative of an entry along an affine
field path. The path direction is expanded in the site basis. -/
private theorem odd_hasDerivAt_field_entry (hH : ContDiff ℝ (k + 1 : ℕ) H)
    (φ v : TorusField N) (xs : Fin k → TorusSite N) (s : ℝ) :
    HasDerivAt (fun u : ℝ => derivEntryC k H (φ + u • v) xs)
      (∑ y, v y • derivEntryC (k + 1) H (φ + s • v) (Fin.cons y xs)) s := by
  let V := fun _ : Fin k => TorusField N
  let w : (i : Fin k) → V i := fun i => Pi.single (xs i) 1
  let ev : ContinuousMultilinearMap ℝ V ℂ →L[ℝ] ℂ :=
    (show ContinuousMultilinearMap ℝ V ℂ →ₗ[ℝ] ℂ from
      { toFun := fun A => A w
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).mkContinuous (∏ i, ‖w i‖)
      (fun A => by
        change ‖A w‖ ≤ _
        rw [mul_comm]
        exact A.le_opNorm w)
  have he (A : ContinuousMultilinearMap ℝ V ℂ) : ev A = A w := rfl
  have hc : Differentiable ℝ (iteratedFDeriv ℝ k H) :=
    hH.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hp : HasDerivAt (fun u : ℝ => φ + u • v) v s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const v).const_add φ
  have hd := ev.hasFDerivAt.comp_hasDerivAt s
    ((hc (φ + s • v)).hasFDerivAt.comp_hasDerivAt s hp)
  change HasDerivAt (fun u => derivEntryC k H (φ + u • v) xs)
    (ev (fderiv ℝ (iteratedFDeriv ℝ k H) (φ + s • v) v)) s at hd
  rw [he, fderiv_iteratedFDeriv] at hd
  let A := iteratedFDeriv ℝ (k + 1) H (φ + s • v)
  change HasDerivAt (fun u => derivEntryC k H (φ + u • v) xs) (A (Fin.cons v w)) s at hd
  have hb : (∑ y : TorusSite N, v y • Pi.single y (1 : ℝ)) = v := by
    classical
    funext y
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hlin : A.curryLeft v =
      ∑ y : TorusSite N, v y • A.curryLeft (Pi.single y 1) := by
    simp_rw [← map_smul]
    rw [← map_sum]
    rw [hb]
  have heq : A (Fin.cons v w) =
      ∑ y, v y • derivEntryC (k + 1) H (φ + s • v) (Fin.cons y xs) := by
    change A.curryLeft v w = _
    rw [hlin]
    simp only [sum_apply, smul_apply]
    rfl
  rwa [← heq]


private theorem odd_odd_second_zero {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ) (xs : Fin 2 → TorusSite N) :
    derivEntryC 2 F 0 xs = 0 := by
  let L := -(ContinuousLinearMap.id ℝ (TorusField N))
  have hL (φ : TorusField N) : L φ = -φ := rfl
  have he : F ∘ L = -F := funext ho
  have h₂ : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hc := L.iteratedFDeriv_comp_right h₂ (0 : TorusField N) le_rfl
  rw [he, iteratedFDeriv_neg, map_zero] at hc
  let v : Fin 2 → TorusField N := fun i => Pi.single (xs i) 1
  have hc' := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TorusField N) ℂ => A v) hc
  change -derivEntryC 2 F 0 xs = iteratedFDeriv ℝ 2 F 0 (fun i => L (v i)) at hc'
  have hv : (fun i => L (v i)) = fun i => (-1 : ℝ) • v i := by
    funext i
    rw [hL, neg_one_smul]
  rw [hv, ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_two] at hc'
  change -derivEntryC 2 F 0 xs = ((-1 : ℝ) * -1) • derivEntryC 2 F 0 xs at hc'
  norm_num at hc'
  exact neg_eq_self.mp hc'

/-- Integrating twice along the field segment bounds a coordinate
gradient by the weighted sum of the third derivative bounds. -/
private theorem odd_odd_gradient_pointwise {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ) (h₁ : fderiv ℝ F 0 = 0)
    (φ : TorusField N) (x : TorusSite N) (B : TorusSite N → TorusSite N → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖derivEntryC 3 F (t • φ) (Fin.cons z (Fin.cons y ![x]))‖ ≤ B y z) :
    ‖partialAt F x φ‖ ≤ ∑ y, ∑ z, |φ y| * |φ z| * B y z := by
  let xs : Fin 1 → TorusSite N := ![x]
  have hdiff {k : ℕ} (vs : Fin k → TorusSite N) (t : ℝ) :
      HasDerivAt (fun u : ℝ => derivEntryC k F (u • φ) vs)
        (∑ z, φ z • derivEntryC (k + 1) F (t • φ) (Fin.cons z vs)) t := by
    simpa only [zero_add] using odd_hasDerivAt_field_entry (hF.of_le (by simp)) 0 φ vs t
  have hbound (y : TorusSite N) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖derivEntryC 2 F (t • φ) (Fin.cons y xs)‖ ≤ ∑ z, |φ z| * B y z := by
    have hG := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ => (hdiff (Fin.cons y xs) u).hasDerivWithinAt)
      (fun u hu => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB u ⟨hu.1, hu.2.le⟩ y z) (abs_nonneg _))) t ht
    rw [zero_smul, odd_odd_second_zero hF ho, sub_zero, sub_zero] at hG
    refine hG.trans (mul_le_of_le_one_right ?_ ht.2)
    exact Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans
      (hB 0 ⟨le_rfl, zero_le_one⟩ y z))
  have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := ∑ y, ∑ z, |φ y| * |φ z| * B y z)
    (fun u _ => (hdiff xs u).hasDerivWithinAt)
    (fun u hu => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
      simp only [norm_smul, Real.norm_eq_abs, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hbound y u ⟨hu.1, hu.2.le⟩) (abs_nonneg _)))
  simpa only [one_smul, zero_smul, derivEntryC, iteratedFDeriv_one_apply,
    xs, Matrix.cons_val_zero, h₁, zero_apply, sub_zero, partialAt] using hn

private theorem odd_env_nonneg {r : ℝ} (xs : Fin k → TorusSite N) (φ : TorusField N) :
    0 ≤ envGrowth r 1 xs φ := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

private theorem odd_env_segment {r a : ℝ} (ha : 0 ≤ a)
    (xs : Fin k → TorusSite N) (φ : TorusField N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    envGrowth r 1 xs (a • (t • φ)) ≤ envGrowth r 1 xs (a • φ) := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg ha]
  gcongr
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

private theorem odd_odd_hessian_pointwise {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ)
    (φ : TorusField N) (xs : Fin 2 → TorusSite N) (B : TorusSite N → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖derivEntryC 3 F (t • φ) (Fin.cons z xs)‖ ≤ B z) :
    ‖derivEntryC 2 F φ xs‖ ≤ ∑ z, |φ z| * B z := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => derivEntryC 2 F (u • φ) xs)
      (∑ z, φ z • derivEntryC 3 F (t • φ) (Fin.cons z xs)) t := by
    simpa only [zero_add] using odd_hasDerivAt_field_entry (hF.of_le (by simp)) 0 φ xs t
  have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := ∑ z, |φ z| * B z) (fun u _ => (hd u).hasDerivWithinAt)
    (fun u hu => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB u ⟨hu.1, hu.2.le⟩ z) (abs_nonneg _)))
  simpa only [one_smul, zero_smul, odd_odd_second_zero hF ho, sub_zero] using hn

private theorem odd_env_cons_sum {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (xs : Fin k → TorusSite N) (φ : TorusField N) :
    (∑ y, |φ y| * envGrowth r 1 (Fin.cons y xs) (a • φ)) ≤
      (2 * coerciveExpMass (r / 2)) * envGrowth (r / 2) 1 xs ((a + 1) • φ) := by
  let w (z y : TorusSite N) := Real.exp (-(r / 2) * torusDist z y)
  let A (z : TorusSite N) := Real.exp (-(r / 2) * ∑ i, torusDist z (xs i))
  let E (y : TorusSite N) := Real.exp ((a + 1) * |φ y|)
  let D := coerciveExpMass (r / 2)
  have hw (z y : TorusSite N) : 0 ≤ w z y := Real.exp_nonneg _
  have hA (z : TorusSite N) : 0 ≤ A z := Real.exp_nonneg _
  have hE (y : TorusSite N) : 0 ≤ E y := Real.exp_nonneg _
  have hd (z : TorusSite N) : (∑ y, w z y) ≤ D := coercive_sum_exp _ (by positivity) z
  have hprod (y u : TorusSite N) : |φ y| * Real.exp (a * |φ u|) ≤ E y + E u := by
    have hex : |φ y| ≤ Real.exp |φ y| :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (|φ y| + a * |φ u|) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right hex (Real.exp_nonneg _)
      _ ≤ E y + E u := by
        rcases le_total |φ y| |φ u| with h | h
        · exact (Real.exp_le_exp.mpr (by nlinarith only [h] :
            |φ y| + a * |φ u| ≤ (a + 1) * |φ u|)).trans (le_add_of_nonneg_left (hE y))
        · exact (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h ha] :
            |φ y| + a * |φ u| ≤ (a + 1) * |φ y|)).trans (le_add_of_nonneg_right (hE u))
  have hsplit (y z u : TorusSite N) :
      |φ y| *
        (Real.exp (-r * (torusDist z y + ∑ i, torusDist z (xs i))) *
          Real.exp (-r * torusDist z u + a * |φ u|)) ≤
        A z * (w z y * w z u * (E y + E u)) := by
    rw [show -r * (torusDist z y + ∑ i, torusDist z (xs i)) =
        -r * ∑ i, torusDist z (xs i) + (-r * torusDist z y) by ring,
      Real.exp_add, Real.exp_add]
    calc
      _ = Real.exp (-r * ∑ i, torusDist z (xs i)) * Real.exp (-r * torusDist z y) *
          Real.exp (-r * torusDist z u) * (|φ y| * Real.exp (a * |φ u|)) := by ring
      _ ≤ (A z * w z y * w z u) * (E y + E u) := by
        have hdist (x : TorusSite N) : 0 ≤ torusDist z x := Real.sqrt_nonneg _
        have hle (d : ℝ) (hd : 0 ≤ d) : Real.exp (-r * d) ≤ Real.exp (-(r / 2) * d) :=
          Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hr.le hd])
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hle _ (Finset.sum_nonneg fun _ _ => hdist _))
            (hle _ (hdist y)) (Real.exp_nonneg _) (hA z))
            (hle _ (hdist u)) (Real.exp_nonneg _) (mul_nonneg (hA z) (hw z y)))
          (hprod y u) (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          (mul_nonneg (mul_nonneg (hA z) (hw z y)) (hw z u))
      _ = _ := by ring
  have hsum (z : TorusSite N) :
      (∑ y, ∑ u, w z y * w z u * (E y + E u)) ≤ (2 * D) * ∑ u, w z u * E u := by
    have h₁ : (∑ y, ∑ u, w z y * w z u * E y) = (∑ y, w z y * E y) * ∑ u, w z u := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => by ring
    have h₂ : (∑ y, ∑ u, w z y * w z u * E u) = (∑ y, w z y) * ∑ u, w z u * E u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
    simp only [mul_add, Finset.sum_add_distrib, h₁, h₂]
    rw [mul_comm (∑ y, w z y * E y), ← add_mul, two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add (hd z) (hd z))
      (Finset.sum_nonneg fun u _ => mul_nonneg (hw z u) (hE u))
  calc
    _ ≤ ∑ y, ∑ z, ∑ u, A z * (w z y * w z u * (E y + E u)) := by
      simp only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun u _ =>
        by rw [← mul_assoc, mul_assoc]; exact hsplit y z u
    _ ≤ ∑ z, A z * ((2 * D) * ∑ u, w z u * E u) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hsum z) (hA z)
    _ = _ := by
      simp only [envGrowth, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ a + 1 by linarith), Real.exp_add, Finset.mul_sum, w, A, E, D]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring

/-- The first and second derivative estimates of (e.oddgrad).
Each Taylor site costs one unit of growth and may halve the decay rate. -/
private theorem odd_lower_entries {r a ε : ℝ} (hr : 0 < r) (ha : 1 ≤ a) (hε : 0 ≤ ε)
    {F : TorusField N → ℂ} (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ)
    (hzero : fderiv ℝ F 0 = 0)
    (h3 : ∀ φ (xs : Fin 3 → TorusSite N),
      ‖derivEntryC 3 F φ xs‖ ≤ ε * envGrowth r 1 xs (a • φ)) :
    let C := (2 * coerciveExpMass (r / 2)) * (1 + 2 * coerciveExpMass (r / 2 / 2))
    (∀ φ (xs : Fin 1 → TorusSite N),
      ‖derivEntryC 1 F φ xs‖ ≤ (C * ε) * envGrowth (r / 4) 1 xs ((a + 2) • φ)) ∧
    (∀ φ (xs : Fin 2 → TorusSite N),
      ‖derivEntryC 2 F φ xs‖ ≤ (C * ε) * envGrowth (r / 4) 1 xs ((a + 2) • φ)) := by
  intro C
  let D := 2 * coerciveExpMass (r / 2)
  let D' := 2 * coerciveExpMass (r / 2 / 2)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (coerciveExpMass_pos (by positivity)).le
  have hD' : 0 ≤ D' := mul_nonneg (by norm_num) (coerciveExpMass_pos (by positivity)).le
  have he {k : ℕ} (φ : TorusField N) (xs : Fin k → TorusSite N) :
      envGrowth (r / 2) 1 xs ((a + 1) • φ) ≤ envGrowth (r / 4) 1 xs ((a + 2) • φ) := by
    refine (envGrowth_antitone_rate (show r / 4 ≤ r / 2 by linarith)
      (w := 1) (fun _ => zero_le_one) xs _).trans ?_
    simp only [envGrowth, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ a + 1 by linarith), abs_of_nonneg (show 0 ≤ a + 2 by linarith)]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    linarith only [abs_nonneg (φ u)]
  have hs (φ : TorusField N) (xs : Fin 3 → TorusSite N) (t : ℝ)
      (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖derivEntryC 3 F (t • φ) xs‖ ≤ ε * envGrowth r 1 xs (a • φ) :=
    (h3 _ _).trans (mul_le_mul_of_nonneg_left
      (odd_env_segment (by linarith) xs φ ht) hε)
  constructor
  · intro φ xs
    have hx : ![xs 0] = xs := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have h := odd_odd_gradient_pointwise hF ho hzero φ (xs 0)
      (fun y z => ε * envGrowth r 1 (Fin.cons z (Fin.cons y ![xs 0])) (a • φ))
      (fun t ht y z => hs φ _ t ht)
    rw [hx] at h
    have hh : partialAt F (xs 0) φ = derivEntryC 1 F φ xs := by
      rw [derivEntryC, iteratedFDeriv_one_apply]
      rfl
    rw [hh] at h
    refine h.trans ?_
    calc
      _ = ε * ∑ y, |φ y| * ∑ z, |φ z| * envGrowth r 1 (Fin.cons z (Fin.cons y xs)) (a • φ) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ε * ∑ y, |φ y| * (D * envGrowth (r / 2) 1 (Fin.cons y xs) ((a + 1) • φ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (odd_env_cons_sum hr (by linarith) (Fin.cons y xs) φ)
            (abs_nonneg _)) hε
      _ = (ε * D) * ∑ y, |φ y| * envGrowth (r / 2) 1 (Fin.cons y xs) ((a + 1) • φ) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (ε * D) * (D' * envGrowth (r / 2 / 2) 1 xs ((a + 1 + 1) • φ)) :=
        mul_le_mul_of_nonneg_left (odd_env_cons_sum (by positivity) (by linarith) xs φ)
          (mul_nonneg hε hD)
      _ ≤ _ := by
        rw [show r / 2 / 2 = r / 4 by ring, show a + 1 + 1 = a + 2 by ring]
        have hnn := odd_env_nonneg (r := r / 4) xs ((a + 2) • φ)
        change (ε * D) * (D' * _) ≤ (D * (1 + D') * ε) * _
        nlinarith only [mul_nonneg (mul_nonneg hε hD) hnn]
  · intro φ xs
    have h := odd_odd_hessian_pointwise hF ho φ xs
      (fun z => ε * envGrowth r 1 (Fin.cons z xs) (a • φ)) (fun t ht z => hs φ _ t ht)
    refine h.trans ?_
    calc
      _ = ε * ∑ z, |φ z| * envGrowth r 1 (Fin.cons z xs) (a • φ) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ε * (D * envGrowth (r / 2) 1 xs ((a + 1) • φ)) :=
        mul_le_mul_of_nonneg_left (odd_env_cons_sum hr (by linarith) xs φ) hε
      _ ≤ ε * (D * envGrowth (r / 4) 1 xs ((a + 2) • φ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he φ xs) hD) hε
      _ ≤ _ := by
        have hnn := odd_env_nonneg (r := r / 4) xs ((a + 2) • φ)
        change ε * (D * _) ≤ (D * (1 + D') * ε) * _
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hε hD) hD') hnn]

open MeasureTheory
open scoped ENNReal NNReal ContDiff

private theorem weighted_lp_two {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (F : I → X → ℝ)
    (hF : ∀ i, MemLp (F i) 2 μ) {K : ℝ} (hK : ∀ i, lpNorm (F i) 2 μ ≤ K) :
    MemLp (fun q => ∑ i, w i * F i q) 2 μ ∧
      lpNorm (fun q => ∑ i, w i * F i q) 2 μ ≤ (∑ i, w i) * K := by
  let G : I → X → ℝ := fun i => w i • F i
  have hG (i : I) : MemLp (G i) 2 μ := (hF i).const_smul _
  have he : (fun q => ∑ i, w i * F i q) = ∑ i, G i := by
    funext q
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine ⟨memLp_finsetSum' _ fun i _ => hG i, (lpNorm_sum_le (fun i _ => hG i) (by norm_num)).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  change lpNorm (w i • F i) 2 μ ≤ w i * K
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hK i) (hw i)

/-- The uniform site exponential moment bound gives the squared gradient
estimate after summing the pointwise Taylor bound over the torus. -/
public theorem gradient_norm {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {r a K E : ℝ} (hr : 0 < r) (ha : 1 ≤ a) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hsite : ∀ x : TorusSite N, MemLp (fun φ => Real.exp ((a + 2) * |φ x|)) 2 μ ∧
      lpNorm (fun φ => Real.exp ((a + 2) * |φ x|)) 2 μ ≤ E)
    {F : TorusField N → ℂ} {j : TorusSite N} (hF : IsOddObservable j r a K F)
    (h₁ : fderiv ℝ F 0 = 0) :
    let T := 2 * coerciveExpMass (r / 2) * (1 + 2 * coerciveExpMass (r / 2 / 2))
    (∀ x, MemLp (partialAt F x) 2 μ) ∧
      sqNormField μ (classicalGrad F) ≤ ENNReal.ofReal ((K * (T * (coerciveExpMass (r / 4) ^ 2 * E))) ^ 2) := by
  intro T
  let w (a y : TorusSite N) := Real.exp (-(r / 4) * torusDist a y)
  let d := ((N : ℝ) ^ 2)⁻¹
  let D := coerciveExpMass (r / 4)
  let f (y : TorusSite N) (φ : TorusField N) := Real.exp ((a + 2) * |φ y|)
  let Z (v : TorusSite N) (φ : TorusField N) := ∑ u, w v u * f u φ
  let B (x : TorusSite N) (φ : TorusField N) := ∑ v, w v x * Z v φ
  have hw (v y : TorusSite N) : 0 ≤ w v y := Real.exp_nonneg _
  have hD : 0 ≤ D := (coerciveExpMass_pos (by positivity)).le
  have hT : 0 ≤ T := by
    have := coerciveExpMass_pos (show 0 < r / 2 by positivity)
    have := coerciveExpMass_pos (show 0 < r / 2 / 2 by positivity)
    dsimp [T]
    positivity
  have hrow (v : TorusSite N) : (∑ y, w v y) ≤ D := coercive_sum_exp _ (by positivity) v
  have hcol (x : TorusSite N) : (∑ v, w v x) ≤ D := by
    simpa only [w, coercive_dist_comm x] using hrow x
  have hZ (v : TorusSite N) : MemLp (Z v) 2 μ ∧ lpNorm (Z v) 2 μ ≤ D * E := by
    obtain ⟨h, hb⟩ := weighted_lp_two (w v) (hw v) f (fun u => (hsite u).1)
      (fun u => (hsite u).2)
    exact ⟨h, hb.trans (mul_le_mul_of_nonneg_right (hrow v) hE)⟩
  have hB (x : TorusSite N) : MemLp (B x) 2 μ ∧ lpNorm (B x) 2 μ ≤ D ^ 2 * E := by
    obtain ⟨h, h'⟩ := weighted_lp_two (fun v => w v x) (fun v => hw v x) Z
      (fun v => (hZ v).1) (fun v => (hZ v).2)
    refine ⟨h, h'.trans ((mul_le_mul_of_nonneg_right (hcol x) (by positivity)).trans_eq ?_)⟩
    ring
  have hP (x : TorusSite N) (φ : TorusField N) : ‖partialAt F x φ‖ ≤ (T * (K * d)) * B x φ := by
    have hh := (odd_lower_entries hr ha (show 0 ≤ K * d by positivity) hF.1 hF.2.1 h₁
      hF.2.2.2).1 φ (fun _ : Fin 1 => x)
    rw [derivEntryC, iteratedFDeriv_one_apply] at hh
    change ‖partialAt F x φ‖ ≤ (T * (K * d)) * _ at hh
    simpa only [B, Z, f, w, envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul, abs_mul, abs_of_nonneg (show 0 ≤ a + 2 by linarith), Real.exp_add] using hh
  have hL (x : TorusSite N) : MemLp (partialAt F x) 2 μ ∧
      lpNorm (partialAt F x) 2 μ ≤ (T * (K * d)) * (D ^ 2 * E) := by
    have hF₂ : ContDiff ℝ 2 F := hF.1.of_le (by simp)
    have hc : Continuous (partialAt F x) :=
      (hF₂.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const
    have hi := (hB x).1.const_smul (T * (K * d))
    have hdom : ∀ᵐ φ ∂μ, ‖partialAt F x φ‖ ≤ ‖((T * (K * d)) • B x) φ‖ :=
      ae_of_all _ fun φ => (hP x φ).trans (le_abs_self _)
    refine ⟨hi.mono hc.aestronglyMeasurable hdom, ?_⟩
    refine (lpNorm_mono_real hi (hP x)).trans ?_
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ T * (K * d))]
    exact mul_le_mul_of_nonneg_left (hB x).2 (by positivity)
  refine ⟨fun x => (hL x).1, ?_⟩
  have hm (x : TorusSite N) :
      (∫⁻ φ, ‖partialAt F x φ‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (((T * (K * d)) * (D ^ 2 * E)) ^ 2) := by
    have he : eLpNorm (partialAt F x) 2 μ = (∫⁻ φ, ‖partialAt F x φ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hL x).1.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
    have hh := ENNReal.ofReal_le_ofReal (hL x).2
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal (hL x).1.eLpNorm_ne_top, he] at hh
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (T * (K * d)) * (D ^ 2 * E))]
    simpa only [ENNReal.rpow_ofNat] using
      (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).mp (by simpa only [one_div] using hh)
  unfold sqNormField classicalGrad
  rw [lintegral_finsetSum' _ (fun x _ => ((hL x).1.aestronglyMeasurable.aemeasurable.enorm).pow_const (2 : ℕ))]
  refine (Finset.sum_le_sum fun x _ => hm x).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Finset.card_univ, show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite], Nat.cast_pow]
  congr 1
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  dsimp only [d, D]
  field_simp [hN]

public theorem site_exp_from_moments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {G : X → ℝ} (hG : Measurable G) {C l : ℝ} (hC : 0 < C)
    (hm : ∀ s : ℝ, 2 ≤ s →
      (∫⁻ x, ‖G x‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s)) :
    let d := (4 * C ^ 2 * Real.exp 1)⁻¹
    let E := Real.sqrt (2 * Real.exp (l ^ 2 / d))
    MemLp (fun x => Real.exp (l * |G x|)) 2 μ ∧
      lpNorm (fun x => Real.exp (l * |G x|)) 2 μ ≤ E := by
  intro d E
  have hd : 0 < d := by dsimp [d]; positivity
  have hM (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal ((G x ^ 2) ^ n) ∂μ ≤ ENNReal.ofReal ((2 * C ^ 2 * n) ^ n) := by
    cases n with
    | zero => simp
    | succ n =>
      let k : ℕ := n + 1
      have hk : (0 : ℝ) < k := by dsimp [k]; positivity
      have h := (ENNReal.rpow_inv_le_iff (show 0 < (2 * k : ℝ) by positivity)).mp
        (by simpa only [one_div] using hm (2 * k) (by exact_mod_cast (show 2 ≤ 2 * k by omega)))
      have he : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [he] at h
      simp only [ENNReal.rpow_natCast] at h
      rw [← ENNReal.ofReal_pow (by positivity), pow_mul, mul_pow, Real.sq_sqrt (by positivity)] at h
      have hh (x : X) : ‖G x‖ₑ ^ (2 * k) = ENNReal.ofReal ((G x ^ 2) ^ k) := by
        rw [pow_mul, ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs, ← ENNReal.ofReal_pow (sq_nonneg _)]
      simp only [hh] at h
      simpa only [mul_comm (C ^ 2) _, mul_assoc, ← he] using h
  let term (n : ℕ) (x : X) := ENNReal.ofReal (d ^ n / n.factorial) * ENNReal.ofReal ((G x ^ 2) ^ n)
  have ht (n : ℕ) : Measurable (term n) := by
    unfold term
    fun_prop
  have htInt (n : ℕ) : ∫⁻ x, term n x ∂μ ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
    rw [show (fun x => term n x) = fun x =>
        ENNReal.ofReal (d ^ n / n.factorial) * ENNReal.ofReal ((G x ^ 2) ^ n) from rfl,
      lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (hM n) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
      ← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
    have hd' : d * (2 * C ^ 2) = (2 * Real.exp 1)⁻¹ := by
      dsimp [d]
      field_simp [hC.ne', (Real.exp_pos (1 : ℝ)).ne']
      ring
    calc
      _ = (d * (2 * C ^ 2)) ^ n * ((n : ℝ) ^ n / n.factorial) := by
        simp only [mul_pow]
        ring
      _ ≤ (d * (2 * C ^ 2)) ^ n * Real.exp n := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by
        have hex : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
          simpa only [mul_one] using Real.exp_nat_mul 1 n
        rw [hd', hex, ← mul_pow, ← div_eq_inv_mul]
        congr 1
        field_simp
  have hsq : ∫⁻ x, ENNReal.ofReal (Real.exp (d * G x ^ 2)) ∂μ ≤ 2 := by
    have hs (x : X) : ENNReal.ofReal (Real.exp (d * G x ^ 2)) = ∑' n, term n x := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (NormedSpace.expSeries_div_summable _)]
      exact tsum_congr fun n => by
        dsimp only [term]
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, div_mul_eq_mul_div]
    simp_rw [hs]
    rw [lintegral_tsum (fun n => (ht n).aemeasurable)]
    exact (ENNReal.tsum_le_tsum htInt).trans_eq ENNReal.tsum_geometric_two
  let U (x : X) := Real.exp (l * |G x|)
  have hU : Measurable U := by unfold U; fun_prop
  have htwo : ∫⁻ x, ‖U x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (E ^ 2) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (l ^ 2 / d)) *
          ENNReal.ofReal (Real.exp (d * G x ^ 2)) ∂μ := by
        apply lintegral_mono
        intro x
        change ‖Real.exp (l * |G x|)‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (l ^ 2 / d)) *
          ENNReal.ofReal (Real.exp (d * G x ^ 2))
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
          ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        have hy : 2 * l * |G x| - d * G x ^ 2 ≤ l ^ 2 / d := by
          apply (le_div_iff₀ hd).mpr
          have hsq' := sq_nonneg (d * |G x| - l)
          rw [sub_sq, mul_pow, sq_abs] at hsq'
          nlinarith only [hsq']
        linarith only [hy]
      _ ≤ _ := by
        rw [lintegral_const_mul _ (by fun_prop), Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num)]
        exact (mul_le_mul_right hsq _).trans_eq (by norm_num [mul_comm])
  have heLp : eLpNorm U 2 μ = (∫⁻ x, ‖U x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hU.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
  have hLp : eLpNorm U 2 μ ≤ ENNReal.ofReal E := by
    rw [heLp, one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (by dsimp [E]; positivity)]
    exact htwo
  have hmLp : MemLp U 2 μ := hLp.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmLp, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ E by dsimp [E]; positivity), ofReal_lpNorm hmLp]
  exact hLp

/-- The nonnegative prefactor in the third derivative bound. -/
public theorem coefficient_nonneg {r a K : ℝ} {j : TorusSite N} {F : TorusField N → ℂ}
    (hF : IsOddObservable j r a K F) : 0 ≤ K := by
  have he : 0 < envGrowth r 1 (fun _ : Fin 3 => (0 : TorusSite N)) (a • (0 : TorusField N)) := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    exact Finset.sum_pos (fun _ _ => mul_pos (Real.exp_pos _) (Finset.sum_pos
      (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)) Finset.univ_nonempty
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hd : 0 < ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hh := (norm_nonneg _).trans (hF.2.2.2 0 (fun _ => 0))
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hh he) hd

public theorem component_expGradient {r a K : ℝ} {j : TorusSite N} {F : TorusField N → ℂ}
    (hr : 0 < r) (ha : 1 ≤ a) (hF : IsOddObservable j r a K F)
    (h₁ : fderiv ℝ F 0 = 0) (L : ℂ →L[ℝ] ℝ) : HasExpGradient (L ∘ F) := by
  let d := ((N : ℝ) ^ 2)⁻¹
  let T := 2 * coerciveExpMass (r / 2) * (1 + 2 * coerciveExpMass (r / 2 / 2))
  let D := (Fintype.card (TorusSite N) : ℝ)
  let A := T * (K * d)
  have hK := coefficient_nonneg hF
  have hA : 0 ≤ A := by
    have := (coerciveExpMass_pos (show 0 < r / 2 by positivity)).le
    have := (coerciveExpMass_pos (show 0 < r / 2 / 2 by positivity)).le
    dsimp [A, T, d]
    positivity
  have hDiff := hF.1.differentiable (by simp)
  apply Phi44.Proofs.Fresh.expGradient_of_site (L.differentiable.comp hDiff)
    (C := ‖L‖ * (A * D ^ 2)) (a := a + 2) (by positivity)
  intro φ x
  have he : envGrowth (r / 4) 1 (fun _ : Fin 1 => x) ((a + 2) • φ) ≤
      D ^ 2 * Real.exp ((a + 2) * ‖φ‖) := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    calc
      _ ≤ ∑ _ : TorusSite N, 1 * ∑ _ : TorusSite N, Real.exp ((a + 2) * ‖φ‖) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul ?_ ?_ (by positivity) zero_le_one
        · apply Real.exp_le_one_iff.mpr
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        · refine Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (show 0 ≤ a + 2 by linarith)]
          exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (Real.sqrt_nonneg _))).trans (mul_le_mul_of_nonneg_left
              (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm φ u) (by linarith))
      _ = _ := by simp only [D, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, one_mul, pow_two, mul_assoc]
  have hbound := (odd_lower_entries hr ha (show 0 ≤ K * d by positivity) hF.1 hF.2.1 h₁ hF.2.2.2).1
    φ (fun _ => x)
  rw [derivEntryC, iteratedFDeriv_one_apply] at hbound
  rw [sitePartial, (L.hasFDerivAt.comp φ (hDiff φ).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ← Real.norm_eq_abs]
  exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hbound.trans (mul_le_mul_of_nonneg_left he hA)) (norm_nonneg _))).trans_eq (by ring)

/-- Finite-dimensional field norms have exponential moments whenever each site does. -/
public theorem exp_norm_integrable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 < C)
    (hm : ∀ s : ℝ, 2 ≤ s → ∀ x : TorusSite N,
      (∫⁻ φ, ‖φ x‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s)) (a : ℝ) :
    Integrable (fun φ => Real.exp (a * ‖φ‖)) μ := by
  let B (φ : TorusField N) := ∑ x, Real.exp (max a 0 * |φ x|)
  have hB : Integrable B μ := integrable_finsetSum _ fun x _ =>
    (site_exp_from_moments (measurable_pi_apply x) hC (fun s hs => hm s hs x)).1.integrable (by norm_num)
  refine hB.mono' (by fun_prop) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he : ∃ x : TorusSite N, ‖φ‖ = |φ x| := by
    obtain ⟨x, _, hx⟩ := Finset.sup_mem_of_nonempty (f := fun x => ‖φ x‖₊) Finset.univ_nonempty
    exact ⟨x, by simpa only [Pi.norm_def, coe_nnnorm, Real.norm_eq_abs] using
      (congrArg (fun y : ℝ≥0 => (y : ℝ)) hx.symm)⟩
  obtain ⟨x, hx⟩ := he
  rw [hx]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))).trans
    (Finset.single_le_sum (fun y _ => Real.exp_nonneg (max a 0 * |φ y|)) (Finset.mem_univ x))

/-- The centered observable lies in L² under the finite-dimensional level law. -/
public theorem memLp_centered_observable {μ : Measure (TorusField N)}
    (hexp : ∀ a : ℝ, Integrable (fun φ => Real.exp (a * ‖φ‖)) μ)
    {r a K : ℝ} {j : TorusSite N} {F : TorusField N → ℂ}
    (hr : 0 < r) (ha : 1 ≤ a) (hF : IsOddObservable j r a K F)
    (h₁ : fderiv ℝ F 0 = 0) : MemLp F 2 μ := by
  apply memLp_re_im_iff.mp
  exact ⟨(Phi44.Proofs.HsBl.expGradient_memLp hexp (component_expGradient hr ha hF h₁ Complex.reCLM)).1,
    (Phi44.Proofs.HsBl.expGradient_memLp hexp (component_expGradient hr ha hF h₁ Complex.imCLM)).1⟩

end Phi44.Proofs.Odd
