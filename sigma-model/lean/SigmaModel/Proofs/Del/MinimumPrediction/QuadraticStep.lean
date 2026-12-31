module

public import SigmaModel.Proofs.Compact.Quartic.Quadratic
public import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# Two general facts about quadratic forms (used near P2:L3762–3765)

They serve the counterexample to the first form of `DelMinimumPrediction.Stmt`. The scalar
Hessian of a spin quadratic form with symmetric kernel and vanishing row sums is the kernel
(P2:L2313–2338), and a positive definite quadratic form in finitely many variables is coercive.

The Hessian computation follows `Proofs/Stiff/RegularChartIdentity/Energy.lean` of this
development, which states it for the nearest-neighbour Laplacian.
-/

public section

open scoped Matrix

namespace SigmaModel.DelMinimumPrediction

open Compact

/-- The scalar Hessian of `spinQuadratic K` is `K`. -/
theorem isScalarHessian_spinQuadratic {R n : ℕ} [NeZero R]
    (K : Matrix (Site R R) (Site R R) ℝ) (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ x, ∑ y, K x y = 0) : IsScalarHessian (n := n) (spinQuadratic K) K := by
  intro e i j v w
  rw [CompactQuartic.quadratic_jet_sum]
  have spin_ne : (e : Amb n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  let a : Site R R → Amb n := Pi.single i (v : Amb n)
  let b : Site R R → Amb n := Pi.single j (w : Amb n)
  have he (x y : Site R R) :
      iteratedFDeriv ℝ 2 CompactQuartic.pairFunction ((e : Amb n), (e : Amb n))
        (fun k => CompactQuartic.pairProjection x y
          (Pi.single (![i, j] k) (![↑v, ↑w] k : Amb n))) =
        -inner ℝ (a x - a y) (b x - b y) := by
    have h := CompactQuartic.pair_hessian (e := e) x y a b
    rw [DriftWard.iterated_linear_precomp (CompactQuartic.pairProjection x y)
      (f := CompactQuartic.pairFunction) (x := CompactQuartic.aligned e)
      ((CompactQuartic.pair_smooth spin_ne spin_ne).of_le (by simp)),
      ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
    have ha (x : Site R R) : CompactQuartic.tangentProjection e (a x) = a x := by
      by_cases hx : x = i <;> simp [a, hx, CompactQuartic.tangentProjection_tangent]
    have hb (x : Site R R) : CompactQuartic.tangentProjection e (b x) = b x := by
      by_cases hx : x = j <;> simp [b, hx, CompactQuartic.tangentProjection_tangent]
    rw [map_sub, map_sub, ha, ha, hb, hb] at h
    have hargs : (fun k => CompactQuartic.pairProjection x y (![a, b] k)) =
        fun k => CompactQuartic.pairProjection x y
          (Pi.single (![i, j] k) (![↑v, ↑w] k : Amb n)) := by
      funext k
      fin_cases k <;> rfl
    rw [hargs] at h
    exact h
  simp only [he]
  have hterm (x y : Site R R) :
      -inner ℝ (a x - a y) (b x - b y) =
        inner ℝ (v : Amb n) (w : Amb n) *
          ((if x = i ∧ y = j then 1 else 0) + (if x = j ∧ y = i then 1 else 0) -
            (if x = i ∧ x = j then 1 else 0) - (if y = i ∧ y = j then 1 else 0)) := by
    have ha (x : Site R R) : a x = (if x = i then (1 : ℝ) else 0) • (v : Amb n) := by
      by_cases hx : x = i <;> simp [a, hx]
    have hb (x : Site R R) : b x = (if x = j then (1 : ℝ) else 0) • (w : Amb n) := by
      by_cases hx : x = j <;> simp [b, hx]
    rw [ha, ha, hb, hb, ← sub_smul, ← sub_smul, real_inner_smul_left, real_inner_smul_right]
    simp only [ite_and]
    split_ifs <;> ring
  have h1 : ∑ x, ∑ y, K x y / 2 * (if x = i ∧ y = j then (1 : ℝ) else 0) =
      K i j / 2 := by simp [ite_and]
  have h2 : ∑ x, ∑ y, K x y / 2 * (if x = j ∧ y = i then (1 : ℝ) else 0) =
      K i j / 2 := by simp [ite_and, hsym j i]
  have h3 : ∑ x, ∑ y, K x y / 2 * (if x = i ∧ x = j then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_div, hrow, zero_div, zero_mul]
  have h4 : ∑ x, ∑ y, K x y / 2 * (if y = i ∧ y = j then (1 : ℝ) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have h : ∑ x, K x y = 0 := by
      simp only [hsym _ y]
      exact hrow y
    rw [h, zero_div, zero_mul]
  have hsum (x y : Site R R) : K x y / 2 * -inner ℝ (a x - a y) (b x - b y) =
      inner ℝ (v : Amb n) (w : Amb n) *
        (K x y / 2 * (if x = i ∧ y = j then 1 else 0) +
          K x y / 2 * (if x = j ∧ y = i then 1 else 0) -
          K x y / 2 * (if x = i ∧ x = j then 1 else 0) -
          K x y / 2 * (if y = i ∧ y = j then 1 else 0)) := by
    rw [hterm]
    ring
  simp only [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- A positive definite quadratic form in finitely many variables is coercive. -/
theorem exists_coercive {X : Type*} [Fintype X] (A : Matrix X X ℝ)
    (hpos : ∀ f : X → ℝ, f ≠ 0 → 0 < quadratic A f) :
    ∃ m : ℝ, 0 < m ∧ ∀ f : X → ℝ, m * ∑ x, f x ^ 2 ≤ quadratic A f := by
  have hq (t : ℝ) (f : X → ℝ) : quadratic A (t • f) = t ^ 2 * quadratic A f := by
    simp only [quadratic, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h0 : quadratic A 0 = 0 := by simp [quadratic]
  let S : Set (X → ℝ) := {f | ∑ x, f x ^ 2 = 1}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : X → ℝ)) (r := 1)).subset fun f hf => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have h := Finset.single_le_sum (fun y _ => sq_nonneg (f y)) (Finset.mem_univ x)
    rw [show ∑ y, f y ^ 2 = 1 from hf] at h
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).mp h
  have hsum0 (f : X → ℝ) : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero (f : X → ℝ) (hf : ∑ x, f x ^ 2 = 0) : f = 0 := by
    funext x
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (f y)).mp hf x
      (Finset.mem_univ x)
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  have hscale (f : X → ℝ) (hf : f ≠ 0) : (Real.sqrt (∑ x, f x ^ 2))⁻¹ • f ∈ S := by
    have hs : 0 < ∑ x, f x ^ 2 :=
      lt_of_le_of_ne (hsum0 f) fun h => hf (hzero f h.symm)
    change ∑ x, ((Real.sqrt (∑ x, f x ^ 2))⁻¹ * f x) ^ 2 = 1
    simp only [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hs.le]
    exact inv_mul_cancel₀ hs.ne'
  rcases S.eq_empty_or_nonempty with hem | hne
  · refine ⟨1, one_pos, fun f => ?_⟩
    have hf : f = 0 := by
      by_contra hf
      have h := hscale f hf
      rw [hem] at h
      exact h
    simp [hf, h0]
  have hcont : Continuous (quadratic A) := by
    unfold quadratic
    fun_prop
  obtain ⟨f₀, hf₀, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hne0 : f₀ ≠ 0 := by
    intro h
    have h1 : ∑ x, f₀ x ^ 2 = 1 := hf₀
    simp [h] at h1
  refine ⟨quadratic A f₀, hpos f₀ hne0, fun f => ?_⟩
  by_cases hf : f = 0
  · simp [hf, h0]
  have hs : 0 < ∑ x, f x ^ 2 := lt_of_le_of_ne (hsum0 f) fun h => hf (hzero f h.symm)
  have h : quadratic A f₀ ≤ quadratic A ((Real.sqrt (∑ x, f x ^ 2))⁻¹ • f) :=
    hmin (hscale f hf)
  rw [hq, inv_pow, Real.sq_sqrt hs.le, inv_mul_eq_div, le_div_iff₀ hs] at h
  exact h

end SigmaModel.DelMinimumPrediction
