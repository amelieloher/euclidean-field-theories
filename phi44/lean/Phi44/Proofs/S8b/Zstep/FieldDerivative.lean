module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S8b.Zstep.Remainder
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Field line integrals of tensor entries (paper lines 2221 and 2241) -/

open MeasureTheory
open scoped Interval

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {k : ℕ}

/-- The next derivative supplies the derivative of an entry along an affine
field path. The path direction is expanded in the site basis. -/
public theorem zstep_hasDerivAt_field_entry (hH : ContDiff ℝ (k + 1 : ℕ) H)
    (φ v : TorusField N) (xs : Fin k → TorusSite N) (s : ℝ) :
    HasDerivAt (fun u : ℝ => derivEntry k H (φ + u • v) xs)
      (∑ y, v y * derivEntry (k + 1) H (φ + s • v) (Fin.cons y xs)) s := by
  let V := fun _ : Fin k => TorusField N
  let w : (i : Fin k) → V i := fun i => Pi.single (xs i) 1
  let ev : ContinuousMultilinearMap ℝ V ℝ →L[ℝ] ℝ :=
    (show ContinuousMultilinearMap ℝ V ℝ →ₗ[ℝ] ℝ from
      { toFun := fun A => A w
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).mkContinuous (∏ i, ‖w i‖)
      (fun A => by
        change ‖A w‖ ≤ _
        rw [mul_comm]
        exact A.le_opNorm w)
  have he (A : ContinuousMultilinearMap ℝ V ℝ) : ev A = A w := rfl
  have hc : Differentiable ℝ (iteratedFDeriv ℝ k H) :=
    hH.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hp : HasDerivAt (fun u : ℝ => φ + u • v) v s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const v).const_add φ
  have hd := ev.hasFDerivAt.comp_hasDerivAt s
    ((hc (φ + s • v)).hasFDerivAt.comp_hasDerivAt s hp)
  change HasDerivAt (fun u => derivEntry k H (φ + u • v) xs)
    (ev (fderiv ℝ (iteratedFDeriv ℝ k H) (φ + s • v) v)) s at hd
  rw [he, fderiv_iteratedFDeriv] at hd
  let A := iteratedFDeriv ℝ (k + 1) H (φ + s • v)
  change HasDerivAt (fun u => derivEntry k H (φ + u • v) xs) (A (Fin.cons v w)) s at hd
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
      ∑ y, v y * derivEntry (k + 1) H (φ + s • v) (Fin.cons y xs) := by
    change A.curryLeft v w = _
    rw [hlin]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro y _
    congr 1
  rwa [← heq]

/-- Integrating the directional derivative gives the difference of the two
tensor entries. -/
public theorem zstep_field_entry_sub (hH : ContDiff ℝ (k + 1 : ℕ) H)
    (φ v : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k H (φ + v) xs - derivEntry k H φ xs =
      ∫ s in (0 : ℝ)..1, ∑ y, v y * derivEntry (k + 1) H (φ + s • v) (Fin.cons y xs) := by
  let F (u : ℝ) := derivEntry k H (φ + u • v) xs
  have hd u := zstep_hasDerivAt_field_entry hH φ v xs u
  have hc (y : TorusSite N) :
      Continuous (fun u : ℝ => derivEntry (k + 1) H (φ + u • v) (Fin.cons y xs)) := by
    have hu : Continuous (fun u : ℝ => φ + u • v) := by fun_prop
    have he : Continuous (fun u : ℝ => iteratedFDeriv ℝ (k + 1) H (φ + u • v)) :=
      (hH.continuous_iteratedFDeriv (m := k + 1) (by rfl)).comp hu
    unfold derivEntry
    fun_prop
  have hi : Continuous (fun u : ℝ => ∑ y, v y * derivEntry (k + 1) H (φ + u • v) (Fin.cons y xs)) :=
    continuous_finsetSum _ (fun y _ => continuous_const.mul (hc y))
  have h := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1) F (funext fun u => (hd u).deriv)
    (fun u _ => (hd u).differentiableAt) hi.continuousOn
  simpa only [F, one_smul, zero_smul, add_zero] using h.symm

private theorem zstep_radial_factor {a c : ℝ} (ha : 0 ≤ a) :
    (∫ s in (0 : ℝ)..1, a * Real.exp (s * c)) ≤ Real.exp a + Real.exp c := by
  let M := max a c
  have hh (s : ℝ) :
      HasDerivAt (fun u : ℝ => Real.exp (u * M)) (M * Real.exp (s * M)) s := by
    simpa only [one_mul, id_eq, mul_comm (Real.exp (s * M)) M] using ((hasDerivAt_id s).mul_const M).exp
  have he : (∫ s in (0 : ℝ)..1, M * Real.exp (s * M)) = Real.exp M - 1 := by
    have hh' := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1)
      (fun u : ℝ => Real.exp (u * M)) (funext fun s => (hh s).deriv)
      (fun s _ => (hh s).differentiableAt) (by fun_prop)
    simpa only [zero_mul, one_mul, Real.exp_zero] using hh'
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, M * Real.exp (s * M) := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact (show Continuous (fun s : ℝ => a * Real.exp (s * c)) by fun_prop).intervalIntegrable _ _
      · exact (show Continuous (fun s : ℝ => M * Real.exp (s * M)) by fun_prop).intervalIntegrable _ _
      · intro s hs
        exact mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1))
          (Real.exp_nonneg _) (ha.trans (le_max_left _ _))
    _ ≤ _ := by
      rw [he]
      rcases le_total a c with h | h
      · rw [show M = c from max_eq_right h]
        linarith [Real.exp_pos a]
      · rw [show M = a from max_eq_left h]
        linarith [Real.exp_pos c]

/-- Integrating from zero preserves the spatial rate and the single growing
factor. The bound is uniform in the side of the torus. -/
public theorem zstep_field_entry_from_zero_le (hH : ContDiff ℝ (k + 1 : ℕ) H)
    {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E) (hd : DerivBound r (k + 1) H E)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    |derivEntry k H φ xs - derivEntry k H 0 xs| ≤
      2 * (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4 * E * envGrowth r 1 xs φ := by
  let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
  let a (z : TorusSite N) := Real.exp (-r * ∑ i, torusDist z (xs i))
  let w (z y : TorusSite N) := Real.exp (-r * torusDist z y)
  let rad (y u : TorusSite N) (s : ℝ) := |φ y| * Real.exp (s * |φ u|)
  let P (z y u : TorusSite N) := E * a z * w z y * w z u
  let D (s : ℝ) := ∑ y, φ y * derivEntry (k + 1) H (s • φ) (Fin.cons y xs)
  let B (s : ℝ) := ∑ z, ∑ y, ∑ u, P z y u * rad y u s
  have hp z y u : 0 ≤ P z y u := by dsimp [P, a, w]; positivity
  have hD : Continuous D := by
    dsimp [D]
    apply continuous_finsetSum
    intro y _
    have hc : Continuous (fun s : ℝ => iteratedFDeriv ℝ (k + 1) H (s • φ)) :=
      (hH.continuous_iteratedFDeriv (m := k + 1) (by rfl)).comp (by fun_prop)
    unfold derivEntry
    fun_prop
  have hB : Continuous B := by dsimp [B, rad]; fun_prop
  have hpoint (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |D s| ≤ B s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₁ : ∑ y, |φ y * derivEntry (k + 1) H (s • φ) (Fin.cons y xs)| ≤
        ∑ y, |φ y| * (E * envGrowth r 1 (Fin.cons y xs) (s • φ)) := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hd _ _) (abs_nonneg _)
    refine h₁.trans ?_
    dsimp only [B, P, w, a, rad, envGrowth]
    simp only [Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs.1, mul_add, neg_mul,
      Real.exp_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hfrom := zstep_field_entry_sub hH 0 φ xs
  simp only [zero_add] at hfrom
  change _ = (∫ s in (0 : ℝ)..1, D s) at hfrom
  rw [hfrom]
  refine ((intervalIntegral.abs_integral_le_integral_abs (f := D) zero_le_one)).trans ?_
  have hdom := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hD.abs.intervalIntegrable 0 1) (hB.intervalIntegrable 0 1) hpoint
  refine hdom.trans ?_
  have heq : (∫ s in (0 : ℝ)..1, B s) = ∑ z, ∑ y, ∑ u,
      P z y u * ∫ s in (0 : ℝ)..1, rad y u s := by
    dsimp only [B]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro z _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro y _
        rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun u _ => intervalIntegral.integral_const_mul _ _
        · intro u _
          exact (show Continuous (fun s => P z y u * rad y u s) by dsimp [rad]; fun_prop).intervalIntegrable _ _
      · intro y _
        exact (show Continuous (fun s => ∑ u, P z y u * rad y u s) by dsimp [rad]; fun_prop).intervalIntegrable _ _
    · intro z _
      exact (show Continuous (fun s => ∑ y, ∑ u, P z y u * rad y u s) by dsimp [rad]; fun_prop).intervalIntegrable _ _
  rw [heq]
  calc
    _ ≤ ∑ z, ∑ y, ∑ u, P z y u * (Real.exp |φ y| + Real.exp |φ u|) := by
      exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (zstep_radial_factor (abs_nonneg _)) (hp z y u)
    _ = ∑ z, (2 * E * a z * ∑ y, w z y * Real.exp |φ y|) * ∑ u, w z u := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [P, mul_add, Finset.sum_add_distrib]
      have hswap : ∑ y, ∑ u, E * a z * w z y * w z u * Real.exp |φ u| =
          ∑ y, ∑ u, E * a z * w z y * w z u * Real.exp |φ y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => by ring
      have hterm (y u : TorusSite N) : E * a z * w z y * w z u * Real.exp |φ y| =
          (E * a z * (w z y * Real.exp |φ y|)) * w z u := by ring
      rw [hswap]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum : ∑ y, E * a z * (w z y * Real.exp |φ y|) =
          E * a z * ∑ y, w z y * Real.exp |φ y| := by rw [Finset.mul_sum]
      rw [hsum]
      ring
    _ ≤ ∑ z, (2 * E * a z * ∑ y, w z y * Real.exp |φ y|) * W := by
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (zstep_sum_exp_dist_le hr z)
        (by dsimp [a, w]; positivity)
    _ = _ := by
      have henv : envGrowth r 1 xs φ = ∑ z, a z * ∑ y, w z y * Real.exp |φ y| := by
        simp only [envGrowth, a, w, Pi.one_apply, one_mul, Real.exp_add]
      rw [henv, ← Finset.sum_mul]
      simp_rw [mul_assoc (2 * E), ← Finset.mul_sum]
      dsimp [W]
      ring

private theorem zstep_even_first_entry_zero (hH : Differentiable ℝ H)
    (he : ∀ φ, H (-φ) = H φ) (xs : Fin 1 → TorusSite N) :
    derivEntry 1 H 0 xs = 0 := by
  let v : TorusField N := Pi.single (xs 0) 1
  let D := fderiv ℝ H 0 v
  have hp : HasDerivAt (fun u : ℝ => u • v) v 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hh : HasDerivAt (fun u : ℝ => H (u • v)) D 0 := by
    have hc : HasFDerivAt H (fderiv ℝ H 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (hH 0).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hp
  have hneg : HasDerivAt (fun u : ℝ => H (u • v)) (-D) 0 := by
    have hc : HasDerivAt (fun u : ℝ => H ((-u) • v)) (D * -1) 0 :=
      hh.comp_of_eq 0 (hasDerivAt_neg 0) (neg_zero.symm)
    have hfun : (fun u : ℝ => H ((-u) • v)) = (fun u : ℝ => H (u • v)) := by
      funext u
      rw [neg_smul, he]
    rwa [hfun, mul_neg_one] at hc
  change iteratedFDeriv ℝ 1 H 0 (fun i => Pi.single (xs i) 1) = _
  rw [iteratedFDeriv_one_apply]
  have hD := hh.unique hneg
  exact eq_zero_of_neg_eq (by simpa only [D] using hD.symm)

/-- The two lower jets required for the cumulant bound follow from the
averaged Hessian, the third jet, and the one-site exponential moments. -/
public theorem zstep_lower_jets
    (hH : ContDiff ℝ 3 H) (he : ∀ φ, H (-φ) = H φ)
    {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    {r E M : ℝ} (hr : 0 < r) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hexp : ∀ y, Integrable (fun φ => Real.exp |φ y|) μ ∧
      (∫ φ, Real.exp |φ y| ∂μ) ≤ M)
    (hhess : ∀ x y, Integrable (fun φ => hessian H φ x y) μ ∧
      |∫ φ, hessian H φ x y ∂μ| ≤ E * Real.exp (-r * torusDist x y))
    (h3 : DerivBound r 3 H E) :
    let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
    let C := (1 + 2 * W * (1 + W * M))
    DerivBound r 1 H (2 * W * C * E) ∧ DerivBound r 2 H (C * E) := by
  dsimp only
  let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
  let C := 1 + 2 * W * (1 + W * M)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have henv (k : ℕ) (xs : Fin k → TorusSite N) (φ : TorusField N) :
      env r 1 xs ≤ envGrowth r 1 xs φ := by
    unfold env envGrowth
    apply Finset.sum_le_sum
    intro z _
    simp only [Pi.one_apply, one_mul]
    conv_lhs => rw [← mul_one (Real.exp (-r * ∑ i, torusDist z (xs i)))]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    have hd : torusDist z z = 0 := by
      simp [torusDist, cdist]
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => Real.exp (-r * torusDist z y + |φ y|))
      (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ z))
    rw [hd, mul_zero, zero_add]
    exact Real.one_le_exp (abs_nonneg _)
  have havg (k : ℕ) (xs : Fin k → TorusSite N) :
      Integrable (envGrowth r 1 xs) μ ∧
      (∫ φ, envGrowth r 1 xs φ ∂μ) ≤ W * M * env r 1 xs := by
    let a (z : TorusSite N) := Real.exp (-r * ∑ i, torusDist z (xs i))
    let w (z y : TorusSite N) := Real.exp (-r * torusDist z y)
    have hi z y : Integrable (fun φ => w z y * Real.exp |φ y|) μ := (hexp y).1.const_mul _
    have hj z : Integrable (fun φ => a z * ∑ y, w z y * Real.exp |φ y|) μ :=
      (integrable_finsetSum _ (fun y _ => hi z y)).const_mul _
    have heq : envGrowth r 1 xs = (fun φ => ∑ z, a z * ∑ y, w z y * Real.exp |φ y|) := by
      funext φ
      simp only [envGrowth, a, w, Pi.one_apply, one_mul, Real.exp_add]
    rw [heq]
    refine ⟨integrable_finsetSum _ (fun z _ => hj z), ?_⟩
    rw [integral_finsetSum _ (fun z _ => hj z), env, Finset.mul_sum]
    simp only [Pi.one_apply, one_mul]
    apply Finset.sum_le_sum
    intro z _
    rw [integral_const_mul, integral_finsetSum _ (fun y _ => hi z y), mul_comm (W * M)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ y, w z y * M :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hexp y).2 (Real.exp_nonneg _)
      _ ≤ W * M := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (zstep_sum_exp_dist_le hr z) hM
  have h2 : DerivBound r 2 H (C * E) := by
    intro φ xs
    let x := xs 0
    let y := xs 1
    have hxs : (![x, y] : Fin 2 → TorusSite N) = xs := by
      funext i
      fin_cases i <;> rfl
    have hdiff (ψ : TorusField N) :=
      zstep_field_entry_from_zero_le (k := 2) hH hr hE h3 ψ xs
    have hHess ψ : hessian H ψ x y = derivEntry 2 H ψ xs := by
      change derivEntry 2 H ψ ![x, y] = _
      rw [hxs]
    have hloc : Real.exp (-r * torusDist x y) ≤ env r 1 xs := by
      have hh : torusDist x x = 0 := by simp [torusDist, cdist]
      rw [← hxs, env]
      simp only [Pi.one_apply, one_mul]
      refine le_trans ?_ (Finset.single_le_sum (f := fun z =>
        Real.exp (-r * ∑ i, torusDist z (![x, y] i)))
        (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ x))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hh, zero_add, le_rfl]
    have hi : Integrable (fun ψ => derivEntry 2 H ψ xs) μ := by
      simp_rw [← hHess]
      exact (hhess x y).1
    have hzero :
        |(∫ ψ, derivEntry 2 H ψ xs ∂μ) - derivEntry 2 H 0 xs| ≤
          2 * W * E * (W * M * env r 1 xs) := by
      have heq : (∫ _ : TorusField N, derivEntry 2 H 0 xs ∂μ) = derivEntry 2 H 0 xs := by simp
      rw [← heq]
      rw [← integral_sub hi (integrable_const _)]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono ((hi.sub (integrable_const _)).abs) ((havg 2 xs).1.const_mul _)
        hdiff).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (havg 2 xs).2 (by positivity)
    have ht : |∫ ψ, derivEntry 2 H ψ xs ∂μ| ≤ E * env r 1 xs := by
      simp_rw [← hHess]
      exact (hhess x y).2.trans (mul_le_mul_of_nonneg_left hloc hE)
    calc
      _ ≤ |derivEntry 2 H φ xs - derivEntry 2 H 0 xs| + |derivEntry 2 H 0 xs| := by
        simpa only [sub_add_cancel] using abs_add_le (derivEntry 2 H φ xs - derivEntry 2 H 0 xs)
          (derivEntry 2 H 0 xs)
      _ ≤ 2 * W * E * envGrowth r 1 xs φ +
          (2 * W * E * (W * M * env r 1 xs) + E * env r 1 xs) := by
        apply add_le_add (hdiff φ)
        have htmp := abs_sub_le (derivEntry 2 H 0 xs) (∫ ψ, derivEntry 2 H ψ xs ∂μ) (0 : ℝ)
        rw [sub_zero, sub_zero, abs_sub_comm (derivEntry 2 H 0 xs)] at htmp
        exact htmp.trans (add_le_add hzero ht)
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left (henv 2 xs φ) (show 0 ≤ 2 * W * E * (W * M) by positivity)
        have h₂ := mul_le_mul_of_nonneg_left (henv 2 xs φ) hE
        dsimp [C]
        linarith only [h₁, h₂]
  refine ⟨?_, h2⟩
  intro φ xs
  have hh := zstep_field_entry_from_zero_le (k := 1) (hH.of_le (by norm_num)) hr
    (mul_nonneg hC hE) h2 φ xs
  rw [zstep_even_first_entry_zero (hH.differentiable (by norm_num)) he, sub_zero, ← mul_assoc] at hh
  exact hh

end Phi44.Proofs
