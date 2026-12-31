module

public import Phi44.Proofs.S8a.Wick.Product
public import Phi44.Proofs.S8a.Wick.Polynomial
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring

/-! Conditional covariance polynomials and their translated averages. -/

open MeasureTheory ProbabilityTheory Finset MvPolynomial
open scoped ENNReal

namespace Phi44.Proofs.StepWick

/-- The covariance polynomial in line 1918. The coefficients are differences
of powers of the two cross covariances. -/
@[expose] public noncomputable def drop {R : Type*} [CommRing R]
    (n m : ℕ) (a b c d x y : R) : R :=
  ∑ j ∈ range 5, (n.choose j : R) * (m.choose j : R) * (j.factorial : R) *
    (c ^ j - d ^ j) * hermite a (n - j) x * hermite b (m - j) y

public theorem drop_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n m : ℕ) (a b c d x y : R) :
    f (drop n m a b c d x y) = drop n m (f a) (f b) (f c) (f d) (f x) (f y) := by
  simp only [drop, map_sum, map_mul, map_natCast, map_sub, map_pow, hermite_map]

public theorem drop_as_sub (n m : ℕ) (a b c d x y : ℝ) :
    drop n m a b c d x y = contracted n m a b c x y - contracted n m a b d x y := by
  simp only [drop, contracted, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

public theorem contracted_zero (n m : ℕ) (a b x y : ℝ) :
    contracted n m a b 0 x y = hermite a n x * hermite b m y := by
  rw [contracted, sum_eq_single_of_mem 0 (by decide)]
  · simp
  · intro j _ hj
    rw [zero_pow hj, mul_zero, zero_mul, zero_mul]

public theorem drop44 (a b c d x y : ℝ) :
    drop 4 4 a b c d x y =
      16 * (c - d) * hermite a 3 x * hermite b 3 y +
      72 * (c ^ 2 - d ^ 2) * hermite a 2 x * hermite b 2 y +
      96 * (c ^ 3 - d ^ 3) * x * y + 24 * (c ^ 4 - d ^ 4) := by
  norm_num [drop, sum_range_succ, Nat.choose, Nat.factorial, hermite]

public theorem drop24 (a b c d x y : ℝ) :
    drop 2 4 a b c d x y =
      8 * (c - d) * x * hermite b 3 y + 12 * (c ^ 2 - d ^ 2) * hermite b 2 y := by
  norm_num [drop, sum_range_succ, Nat.choose, Nat.factorial, hermite]

section Degree

variable {I : Type*} [Fintype I]

public theorem degree_drop44 (a b c d : ℝ) (u v : I → ℝ) :
    (drop 4 4 (C a) (C b) (C c) (C d) (linearPoly u) (linearPoly v)).totalDegree ≤ 6 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro j hj
  by_cases h : j = 0
  · subst j
    simp
  · have h₁ := degree_hermite (C a) (linearPoly u) (by simp) (degree_linearPoly u) (4 - j)
    have h₂ := degree_hermite (C b) (linearPoly v) (by simp) (degree_linearPoly v) (4 - j)
    have hc : (((4 : ℕ).choose j : MvPolynomial I ℝ) * ((4 : ℕ).choose j : MvPolynomial I ℝ) *
        (j.factorial : MvPolynomial I ℝ) * ((C c : MvPolynomial I ℝ) ^ j - (C d) ^ j)).totalDegree = 0 := by
      simp only [← map_natCast C, ← map_mul, ← map_pow, ← map_sub, totalDegree_C]
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add_right (totalDegree_mul _ _) _).trans (by omega))

end Degree

variable {I : Type*} [Fintype I] [DecidableEq I]

public theorem shifted_hermite_memLp (G : Matrix I I ℝ) (u : I → ℝ)
    (a x : ℝ) (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z => hermite a n (x + row u z)) p (centered G) :=
  hermite_memLp (fun q hq => (memLp_const x).add (IsGaussian.memLp_dual _ (row u) q hq)) a n p hp

/-- Subtracting the product of means removes the zero-line term. -/
public theorem covariance_shifted_hermite (G : Matrix I I ℝ) (hG : G.PosDef)
    (u v : I → ℝ) (n m : ℕ) (hn : n ≤ 4) (hm : m ≤ 4) (a b x y : ℝ) :
    covariance
      (fun z => hermite (a + pairing G u u) n (x + row u z))
      (fun z => hermite (b + pairing G v v) m (y + row v z)) (centered G) =
        drop n m a b (pairing G u v) 0 x y := by
  rw [covariance_eq_sub (shifted_hermite_memLp G u _ _ _ _ (by simp))
      (shifted_hermite_memLp G v _ _ _ _ (by simp))]
  simp only [Pi.mul_apply]
  rw [integral_hermite_shift_mul G hG u v n m hn hm,
    integral_hermite_shift G hG u n hn, integral_hermite_shift G hG v m hm,
    drop_as_sub, contracted_zero]

/-- A further centered Gaussian average adds its cross covariance to each
of the cross covariances in the polynomial. Only degrees (4,4) and (2,4)
are needed in Lemma 8.7. -/
public theorem average_drop (G : Matrix I I ℝ) (hG : G.PosDef) (u v : I → ℝ)
    (c d x y : ℝ) (n : ℕ) (hn : n = 2 ∨ n = 4) :
    (∫ z, drop n 4 (pairing G u u) (pairing G v v) c d (x + row u z) (y + row v z) ∂centered G) =
      drop n 4 0 0 (c + pairing G u v) (d + pairing G u v) x y := by
  let μ := centered G
  let a := pairing G u u
  let b := pairing G v v
  let e := pairing G u v
  have hi (j : ℕ) : Integrable (fun z => ((n.choose j : ℝ) * ((4 : ℕ).choose j : ℝ) *
      (j.factorial : ℝ) * (c ^ j - d ^ j)) *
      (hermite a (n - j) (x + row u z) * hermite b (4 - j) (y + row v z))) μ :=
    ((shifted_hermite_memLp G u a x (n - j) 2 (by simp)).integrable_mul
      (shifted_hermite_memLp G v b y (4 - j) 2 (by simp))).const_mul _
  have hs (z : I → ℝ) : drop n 4 a b c d (x + row u z) (y + row v z) =
      ∑ j ∈ range 5, ((n.choose j : ℝ) * ((4 : ℕ).choose j : ℝ) * (j.factorial : ℝ) *
        (c ^ j - d ^ j)) * (hermite a (n - j) (x + row u z) * hermite b (4 - j) (y + row v z)) := by
    unfold drop
    exact sum_congr rfl fun _ _ => by ring
  have hh (j : ℕ) :
      (∫ z, hermite a (n - j) (x + row u z) * hermite b (4 - j) (y + row v z) ∂μ) =
      contracted (n - j) (4 - j) 0 0 e x y := by
    have hn' : n - j ≤ 4 := by rcases hn with rfl | rfl <;> omega
    simpa only [zero_add] using integral_hermite_shift_mul G hG u v _ _ hn' (by omega) 0 0 x y
  change (∫ z, drop n 4 a b c d (x + row u z) (y + row v z) ∂μ) = drop n 4 0 0 (c + e) (d + e) x y
  simp only [hs]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul, hh]
  rcases hn with rfl | rfl <;>
    norm_num [contracted, drop, sum_range_succ, Nat.choose, Nat.factorial, hermite] <;> ring

end Phi44.Proofs.StepWick
