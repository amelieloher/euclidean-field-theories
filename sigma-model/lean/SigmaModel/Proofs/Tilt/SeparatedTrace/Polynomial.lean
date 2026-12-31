module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Proofs.Tilt.SeparatedTrace.CoeffNorm
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Moment polynomials and their traces, for `TiltSeparatedTrace` (P2:L5400–5405)

`momentPolynomial P T f m` is the difference of the two expectations of the `m`-th power of a
random linear form. Its evaluations are differences of power moments, and its trace in one vector
argument carries the squared length of that vector.
-/

public section

open MeasureTheory MvPolynomial SigmaModel.Tilt

namespace SigmaModel.TiltSeparatedTrace

/-- The power of a linear form, expanded into words. -/
theorem linearForm_pow {D : Type*} [Fintype D] [DecidableEq D] (v : D → ℝ) (m : ℕ) :
    (∑ d, C (v d) * X d : MvPolynomial D ℝ) ^ m =
      ∑ c : Fin m → D, C (∏ i, v (c i)) * ∏ i, X (c i) := by
  rw [Fintype.sum_pow]
  exact Finset.sum_congr rfl fun c _ => by rw [Finset.prod_mul_distrib, map_prod]

/-- The trace of the Hessian of a power of a linear form, in one vector argument. -/
theorem profileLaplacian_linearForm_pow {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (a : A) (v : A × Fin n → ℝ) (m : ℕ) :
    profileLaplacian a ((∑ d, C (v d) * X d : MvPolynomial (A × Fin n) ℝ) ^ m) =
      C (((m * (m - 1) : ℕ) : ℝ) * ∑ h, v (a, h) ^ 2) *
        (∑ d, C (v d) * X d : MvPolynomial (A × Fin n) ℝ) ^ (m - 2) := by
  classical
  set L : MvPolynomial (A × Fin n) ℝ := ∑ d, C (v d) * X d with hL
  have hd : ∀ d, pderiv d L = C (v d) := by
    intro d
    simp only [hL, map_sum, pderiv_C_mul, pderiv_X]
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he
      rw [Pi.single_eq_of_ne he, mul_zero]
    · simp
  have h2 : ∀ d, pderiv d (pderiv d (L ^ m)) =
      C (((m * (m - 1) : ℕ) : ℝ) * v d ^ 2) * L ^ (m - 2) := by
    intro d
    have hm : pderiv d (L ^ m) = C ((m : ℝ) * v d) * L ^ (m - 1) := by
      rw [pderiv_pow, hd, map_mul, map_natCast]
      ring
    rw [hm, pderiv_C_mul, pderiv_pow, hd, Nat.sub_sub]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul]
    ring
  unfold profileLaplacian
  rw [Finset.sum_congr rfl fun h _ => h2 (a, h), ← Finset.sum_mul, ← map_sum, Finset.mul_sum]

section Moment

variable {Ω D : Type*} [MeasurableSpace Ω] [Fintype D]

/-- The difference of the two expectations. -/
@[expose] noncomputable def gap (P T : Measure Ω) (g : Ω → ℝ) : ℝ :=
  (∫ z, g z ∂T) - ∫ z, g z ∂P

variable {P T : Measure Ω}

theorem gap_sum {ι : Type*} (I : Finset ι) (k : ι → ℝ) (g : ι → Ω → ℝ)
    (hP : ∀ i ∈ I, Integrable (g i) P) (hT : ∀ i ∈ I, Integrable (g i) T) :
    gap P T (fun z => ∑ i ∈ I, k i * g i z) = ∑ i ∈ I, k i * gap P T (g i) := by
  unfold gap
  rw [integral_finsetSum _ fun i hi => (hT i hi).const_mul (k i),
    integral_finsetSum _ fun i hi => (hP i hi).const_mul (k i), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_const_mul, mul_sub]

theorem gap_const_mul (k : ℝ) (g : Ω → ℝ) :
    gap P T (fun z => k * g z) = k * gap P T g := by
  unfold gap
  rw [integral_const_mul, integral_const_mul, mul_sub]

theorem momentPolynomial_eq (f : Ω → EuclideanSpace ℝ D) (m : ℕ) :
    momentPolynomial P T f m =
      ∑ c : Fin m → D, C (gap P T fun z => ∏ i, f z (c i)) * ∏ i, X (c i) := rfl

theorem momentPolynomial_isHomogeneous (f : Ω → EuclideanSpace ℝ D) (m : ℕ) :
    (momentPolynomial P T f m).IsHomogeneous m := by
  refine IsHomogeneous.sum _ _ _ fun c _ => IsHomogeneous.C_mul ?_ _
  have h := IsHomogeneous.prod Finset.univ (fun i => (X (c i) : MvPolynomial D ℝ))
    (fun _ => 1) fun i _ => isHomogeneous_X ℝ (c i)
  simpa using h

/-- An evaluation of the moment polynomial is a difference of power moments. -/
theorem eval_momentPolynomial (f : Ω → EuclideanSpace ℝ D) (m : ℕ)
    (hP : ∀ c : Fin m → D, Integrable (fun z => ∏ i, f z (c i)) P)
    (hT : ∀ c : Fin m → D, Integrable (fun z => ∏ i, f z (c i)) T) (u : D → ℝ) :
    eval u (momentPolynomial P T f m) = gap P T fun z => (∑ d, u d * f z d) ^ m := by
  classical
  have h : (fun z => (∑ d, u d * f z d) ^ m) =
      fun z => ∑ c : Fin m → D, (∏ i, u (c i)) * ∏ i, f z (c i) := by
    funext z
    rw [Fintype.sum_pow]
    exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib
  rw [h, gap_sum _ _ _ (fun c _ => hP c) (fun c _ => hT c), momentPolynomial_eq, map_sum]
  exact Finset.sum_congr rfl fun c _ => by
    simp only [map_mul, eval_C, map_prod, eval_X, mul_comm]

/-- The trace of the moment polynomial in one vector argument: the squared length of that vector
appears, and the degree drops by two. -/
theorem profileLaplacian_momentPolynomial {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (f : Ω → EuclideanSpace ℝ (A × Fin n)) (a : A) (m : ℕ)
    (hP : ∀ c : Fin m → A × Fin n, Integrable (fun z => ∏ i, f z (c i)) P)
    (hT : ∀ c : Fin m → A × Fin n, Integrable (fun z => ∏ i, f z (c i)) T)
    (hP' : ∀ c : Fin (m - 2) → A × Fin n,
      Integrable (fun z => (∑ h, f z (a, h) ^ 2) * ∏ i, f z (c i)) P)
    (hT' : ∀ c : Fin (m - 2) → A × Fin n,
      Integrable (fun z => (∑ h, f z (a, h) ^ 2) * ∏ i, f z (c i)) T) :
    profileLaplacian a (momentPolynomial P T f m) =
      C ((m * (m - 1) : ℕ) : ℝ) *
        ∑ c : Fin (m - 2) → A × Fin n,
          C (gap P T fun z => (∑ h, f z (a, h) ^ 2) * ∏ i, f z (c i)) * ∏ i, X (c i) := by
  classical
  -- the trace as a linear map
  let Δ : MvPolynomial (A × Fin n) ℝ →ₗ[ℝ] MvPolynomial (A × Fin n) ℝ :=
    ∑ h : Fin n, (pderiv (a, h)).toLinearMap.comp (pderiv (a, h)).toLinearMap
  have hΔ : ∀ p, profileLaplacian a p = Δ p := fun p => by
    simp [Δ, profileLaplacian, LinearMap.sum_apply]
  have hΔC : ∀ (t : ℝ) p, Δ (C t * p) = C t * Δ p := fun t p => by
    rw [C_mul', C_mul', map_smul]
  set N : ℝ := ((m * (m - 1) : ℕ) : ℝ)
  -- the identity for every outcome
  have hpoint : ∀ z, ∑ c : Fin m → A × Fin n,
      C (∏ i, f z (c i)) * Δ (∏ i, X (c i)) =
        C (N * ∑ h, f z (a, h) ^ 2) *
          ∑ c : Fin (m - 2) → A × Fin n, C (∏ i, f z (c i)) * ∏ i, X (c i) := by
    intro z
    rw [← linearForm_pow (fun d => f z d), ← profileLaplacian_linearForm_pow, hΔ,
      linearForm_pow, map_sum]
    exact Finset.sum_congr rfl fun c _ => (hΔC _ _).symm
  ext e
  rw [hΔ, momentPolynomial_eq, map_sum, coeff_sum, coeff_C_mul, coeff_sum]
  simp only [hΔC, coeff_C_mul]
  have hleft : (∑ c : Fin m → A × Fin n,
      (gap P T fun z => ∏ i, f z (c i)) * (Δ (∏ i, X (c i))).coeff e) =
        gap P T fun z => ∑ c : Fin m → A × Fin n,
          (Δ (∏ i, X (c i))).coeff e * ∏ i, f z (c i) := by
    rw [gap_sum _ _ _ (fun c _ => hP c) (fun c _ => hT c)]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hfun : (fun z => ∑ c : Fin m → A × Fin n,
      (Δ (∏ i, X (c i))).coeff e * ∏ i, f z (c i)) =
        fun z => ∑ c : Fin (m - 2) → A × Fin n,
          (N * (∏ i, X (c i) : MvPolynomial (A × Fin n) ℝ).coeff e) *
            ((∑ h, f z (a, h) ^ 2) * ∏ i, f z (c i)) := by
    funext z
    have h := congrArg (fun p : MvPolynomial (A × Fin n) ℝ => p.coeff e) (hpoint z)
    simp only [coeff_sum, coeff_C_mul] at h
    rw [Finset.sum_congr rfl fun c _ => mul_comm _ _, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hleft, hfun, gap_sum _ _ _ (fun c _ => hP' c) (fun c _ => hT' c), Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- At order one the moment polynomial is linear, so its traces vanish. -/
theorem profileLaplacian_momentPolynomial_one {A : Type*} [Fintype A] {n : ℕ}
    (f : Ω → EuclideanSpace ℝ (A × Fin n)) (a : A) :
    profileLaplacian a (momentPolynomial P T f 1) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have hQ : (momentPolynomial P T f 1).IsHomogeneous 1 := momentPolynomial_isHomogeneous f 1
  have h : (pderiv (a, k) (momentPolynomial P T f 1)).IsHomogeneous 0 := hQ.pderiv
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h.totalDegree_le), pderiv_C]

end Moment

end SigmaModel.TiltSeparatedTrace
