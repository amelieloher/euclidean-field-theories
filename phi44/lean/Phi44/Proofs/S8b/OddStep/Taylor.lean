module

public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Taylor bound for a zero-linear odd observable

The Taylor argument in the proof of the gradient estimate at paper
lines 2516–2525, for the first and second derivatives.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℂ} {k : ℕ}

/-- The next derivative supplies the derivative of an entry along an affine
field path. The path direction is expanded in the site basis. -/
private theorem oddStep_hasDerivAt_field_entry (hH : ContDiff ℝ (k + 1 : ℕ) H)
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


private theorem oddStep_odd_second_zero {F : TorusField N → ℂ}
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
private theorem oddStep_odd_gradient_pointwise {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ) (h₁ : fderiv ℝ F 0 = 0)
    (φ : TorusField N) (x : TorusSite N) (B : TorusSite N → TorusSite N → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖derivEntryC 3 F (t • φ) (Fin.cons z (Fin.cons y ![x]))‖ ≤ B y z) :
    ‖partialAt F x φ‖ ≤ ∑ y, ∑ z, |φ y| * |φ z| * B y z := by
  let xs : Fin 1 → TorusSite N := ![x]
  have hdiff {k : ℕ} (vs : Fin k → TorusSite N) (t : ℝ) :
      HasDerivAt (fun u : ℝ => derivEntryC k F (u • φ) vs)
        (∑ z, φ z • derivEntryC (k + 1) F (t • φ) (Fin.cons z vs)) t := by
    simpa only [zero_add] using oddStep_hasDerivAt_field_entry (hF.of_le (by simp)) 0 φ vs t
  have hbound (y : TorusSite N) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖derivEntryC 2 F (t • φ) (Fin.cons y xs)‖ ≤ ∑ z, |φ z| * B y z := by
    have hG := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ => (hdiff (Fin.cons y xs) u).hasDerivWithinAt)
      (fun u hu => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB u ⟨hu.1, hu.2.le⟩ y z) (abs_nonneg _))) t ht
    rw [zero_smul, oddStep_odd_second_zero hF ho, sub_zero, sub_zero] at hG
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

private theorem oddStep_env_nonneg {r : ℝ} (xs : Fin k → TorusSite N) (φ : TorusField N) :
    0 ≤ envGrowth r 1 xs φ := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

private theorem oddStep_env_segment {r a : ℝ} (ha : 0 ≤ a)
    (xs : Fin k → TorusSite N) (φ : TorusField N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    envGrowth r 1 xs (a • (t • φ)) ≤ envGrowth r 1 xs (a • φ) := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg ha]
  gcongr
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

private theorem oddStep_odd_hessian_pointwise {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ)
    (φ : TorusField N) (xs : Fin 2 → TorusSite N) (B : TorusSite N → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖derivEntryC 3 F (t • φ) (Fin.cons z xs)‖ ≤ B z) :
    ‖derivEntryC 2 F φ xs‖ ≤ ∑ z, |φ z| * B z := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => derivEntryC 2 F (u • φ) xs)
      (∑ z, φ z • derivEntryC 3 F (t • φ) (Fin.cons z xs)) t := by
    simpa only [zero_add] using oddStep_hasDerivAt_field_entry (hF.of_le (by simp)) 0 φ xs t
  have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := ∑ z, |φ z| * B z) (fun u _ => (hd u).hasDerivWithinAt)
    (fun u hu => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB u ⟨hu.1, hu.2.le⟩ z) (abs_nonneg _)))
  simpa only [one_smul, zero_smul, oddStep_odd_second_zero hF ho, sub_zero] using hn

private theorem oddStep_env_cons_sum {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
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
public theorem oddStep_lower_entries {r a ε : ℝ} (hr : 0 < r) (ha : 1 ≤ a) (hε : 0 ≤ ε)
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
      (oddStep_env_segment (by linarith) xs φ ht) hε)
  constructor
  · intro φ xs
    have hx : ![xs 0] = xs := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have h := oddStep_odd_gradient_pointwise hF ho hzero φ (xs 0)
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
          mul_le_mul_of_nonneg_left (oddStep_env_cons_sum hr (by linarith) (Fin.cons y xs) φ)
            (abs_nonneg _)) hε
      _ = (ε * D) * ∑ y, |φ y| * envGrowth (r / 2) 1 (Fin.cons y xs) ((a + 1) • φ) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (ε * D) * (D' * envGrowth (r / 2 / 2) 1 xs ((a + 1 + 1) • φ)) :=
        mul_le_mul_of_nonneg_left (oddStep_env_cons_sum (by positivity) (by linarith) xs φ)
          (mul_nonneg hε hD)
      _ ≤ _ := by
        rw [show r / 2 / 2 = r / 4 by ring, show a + 1 + 1 = a + 2 by ring]
        have hnn := oddStep_env_nonneg (r := r / 4) xs ((a + 2) • φ)
        change (ε * D) * (D' * _) ≤ (D * (1 + D') * ε) * _
        nlinarith only [mul_nonneg (mul_nonneg hε hD) hnn]
  · intro φ xs
    have h := oddStep_odd_hessian_pointwise hF ho φ xs
      (fun z => ε * envGrowth r 1 (Fin.cons z xs) (a • φ)) (fun t ht z => hs φ _ t ht)
    refine h.trans ?_
    calc
      _ = ε * ∑ z, |φ z| * envGrowth r 1 (Fin.cons z xs) (a • φ) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ε * (D * envGrowth (r / 2) 1 xs ((a + 1) • φ)) :=
        mul_le_mul_of_nonneg_left (oddStep_env_cons_sum hr (by linarith) xs φ) hε
      _ ≤ ε * (D * envGrowth (r / 4) 1 xs ((a + 2) • φ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he φ xs) hD) hε
      _ ≤ _ := by
        have hnn := oddStep_env_nonneg (r := r / 4) xs ((a + 2) • φ)
        change ε * (D * _) ≤ (D * (1 + D') * ε) * _
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hε hD) hD') hnn]

end Phi44.Proofs
