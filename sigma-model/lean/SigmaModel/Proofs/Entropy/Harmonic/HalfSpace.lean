module

public import SigmaModel.Proofs.Entropy.Harmonic.Orthogonality
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Harmonic polynomials bounded above on coordinate half-spaces (P2:L5386–5396).
Two distinct half-spaces suffice: odd leading terms vanish on a mixed orthant by
parity, and even leading terms vanish by their spherical mean.
-/

public section

open MeasureTheory MvPolynomial Finset Set
open scoped Topology

namespace SigmaModel.EntropyHarmonic

private theorem component_harmonic {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (d : ℕ) (h : (∑ i, pderiv i (pderiv i P)) = 0) :
    (∑ i, pderiv i (pderiv i (homogeneousComponent d P))) = 0 := by
  classical
  ext s
  simp only [coeff_sum, coeff_pderiv, coeff_homogeneousComponent, map_add,
    Finsupp.degree_single]
  by_cases hs : s.degree + 1 + 1 = d
  · simpa [hs, coeff_sum, coeff_pderiv] using congrArg (fun R : MvPolynomial ι ℝ => R.coeff s) h
  · simp [hs]

private theorem even_sign {ι : Type*} {P : MvPolynomial ι ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (hd : Even d) (i : ι)
    (h : ∀ x : ι → ℝ, 0 < x i → eval x P ≤ 0) :
    ∀ x, eval x P ≤ 0 := by
  classical
  intro x
  by_cases hx : 0 < x i
  · exact h x hx
  by_cases hx' : x i < 0
  · have hn := h (fun j => -x j) (by simpa using hx')
    rwa [show (fun j => -x j) = (fun j => (-1 : ℝ) * x j) by ext; ring,
      eval_scale hP, hd.neg_one_pow, one_mul] at hn
  · have hz : x i = 0 := by linarith
    let f (t : ℝ) := eval (Function.update x i t) P
    have hf : Continuous f := P.continuous_eval.comp (continuous_pi fun j => by
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using (show Continuous (fun t : ℝ => t) by fun_prop)
      · simpa [Function.update_of_ne hj] using continuous_const)
    have hclosed : IsClosed {t : ℝ | f t ≤ 0} := isClosed_le hf continuous_const
    have hs : Ioi (0 : ℝ) ⊆ {t : ℝ | f t ≤ 0} := fun t ht =>
      h _ (by simpa using ht)
    have h0 := hclosed.closure_subset_iff.mpr hs
      (show (0 : ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact le_rfl)
    simpa [f, ← hz] using h0

private theorem odd_sign_zero {ι : Type*} {P : MvPolynomial ι ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (hd : Odd d) {i j : ι} (hij : i ≠ j)
    (hi : ∀ x : ι → ℝ, 0 < x i → eval x P ≤ 0)
    (hj : ∀ x : ι → ℝ, 0 < x j → eval x P ≤ 0) : P = 0 := by
  classical
  let s (k : ι) : Set ℝ := if k = j then Iio 0 else Ioi 0
  apply MvPolynomial.funext_set s
  · intro k
    by_cases hk : k = j
    · simp [s, hk, Set.Iio_infinite]
    · simp [s, hk, Set.Ioi_infinite]
  · intro x hx
    have hxi : 0 < x i := by simpa [s, hij] using hx i (mem_univ i)
    have hxj : x j < 0 := by simpa [s] using hx j (mem_univ j)
    have hn := hj (fun k => -x k) (by simpa using hxj)
    rw [show (fun k => -x k) = (fun k => (-1 : ℝ) * x k) by ext; ring,
      eval_scale hP, hd.neg_one_pow, neg_one_mul] at hn
    simp only [map_zero]
    linarith [hi x hxi]

private theorem sphere_eval_zero {n d : ℕ} (hn : 3 ≤ n) (hd : 0 < d)
    {P : MvPolynomial (Fin n) ℝ} (hP : P.IsHomogeneous d)
    (hΔ : (∑ i, pderiv i (pderiv i P)) = 0)
    (h : ∀ x, eval x P ≤ 0) : P = 0 := by
  let f (q : Sph n) := -eval (fun i => (q : Amb n) i) P
  have hf : Continuous f := (P.continuous_eval.comp (by fun_prop)).neg
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : (sphUnif n).IsOpenPosMeasure := by
    refine ⟨fun U hU hne => ?_⟩
    obtain ⟨q, hq⟩ := hne
    have hsup := (Bg.SphereUniformSupport.proof.{0} n (by omega)).1
    have hmem : q ∈ (sphUnif n).support := by simp [hsup]
    exact (Measure.mem_support_iff_forall q |>.mp hmem U (hU.mem_nhds hq)).ne'
  have hI := EntropyHarmonicOrthogonality.proof n d 0 hn hd.ne' P 1 hP
    (isHomogeneous_one _ _) hΔ (by simp)
  have hz : (∫ q, f q ∂sphUnif n) = 0 := by simpa [f, integral_neg] using congrArg Neg.neg hI
  have ha := (integral_eq_zero_iff_of_nonneg (fun q => neg_nonneg.mpr (h _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))).mp hz
  have hq : f = 0 := Measure.eq_of_ae_eq ha hf continuous_const
  apply MvPolynomial.funext
  intro x
  let v : Amb n := WithLp.toLp 2 x
  by_cases hv : v = 0
  · have hx : x = 0 := by exact congrArg WithLp.ofLp hv
    have he := eval_scale hP 0 x
    simpa [hx, zero_pow hd.ne'] using he
  · let q : Sph n := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    have he := eval_scale hP ‖v‖ (fun i => (q : Amb n) i)
    have hx : (fun i => ‖v‖ * (q : Amb n) i) = x := by
      ext i
      change ‖v‖ * (‖v‖⁻¹ * x i) = x i
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
    have hq' := congrFun hq q
    change -eval (fun i => (q : Amb n) i) P = 0 at hq'
    rw [hx, neg_eq_zero.mp hq', mul_zero] at he
    simpa using he

/-- A harmonic polynomial nonpositive on two distinct coordinate half-spaces is constant. -/
theorem constant_of_two_halfSpaces {n : ℕ} (hn : 3 ≤ n)
    (P : MvPolynomial (Fin n) ℝ) (hΔ : (∑ i, pderiv i (pderiv i P)) = 0)
    {i j : Fin n} (hij : i ≠ j)
    (hi : ∀ x : Fin n → ℝ, 0 < x i → eval x P ≤ 0)
    (hj : ∀ x : Fin n → ℝ, 0 < x j → eval x P ≤ 0) : P = C (P.coeff 0) := by
  rw [← totalDegree_eq_zero_iff_eq_C]
  by_contra hd
  let H := homogeneousComponent P.totalDegree P
  have hH : H.IsHomogeneous P.totalDegree := homogeneousComponent_isHomogeneous _ _
  have hHi : ∀ x : Fin n → ℝ, 0 < x i → eval x H ≤ 0 :=
    fun x hx => leading_nonpos P x fun t ht => hi _ (mul_pos ht hx)
  have hHj : ∀ x : Fin n → ℝ, 0 < x j → eval x H ≤ 0 :=
    fun x hx => leading_nonpos P x fun t ht => hj _ (mul_pos ht hx)
  have hz : H = 0 := by
    rcases Nat.even_or_odd P.totalDegree with he | ho
    · exact sphere_eval_zero hn (Nat.pos_of_ne_zero hd) hH (component_harmonic P _ hΔ)
        (even_sign hH he i hHi)
    · exact odd_sign_zero hH ho hij hHi hHj
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hzero : P = 0 := by simpa using he
    simp [hzero] at hd
  obtain ⟨s, hs, hsd⟩ := Finset.exists_mem_eq_sup P.support hne (fun s => s.sum fun _ e => e)
  have hcoeff : H.coeff s = P.coeff s := by
    have hs' : s.degree = P.totalDegree := hsd.symm
    simp [H, coeff_homogeneousComponent, hs']
  simp [hz] at hcoeff
  exact (mem_support_iff.mp hs) hcoeff.symm

end SigmaModel.EntropyHarmonic
