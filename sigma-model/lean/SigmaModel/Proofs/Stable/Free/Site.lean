module

public import SigmaModel.Proofs.Stable.Free.Moments
import SigmaModel.Proofs.Bg.Sphere.Moments.Transform
public import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The single-site coefficient formula of `RotorFreeCoefficients`, L6395–L6397 and L6493. -/

@[expose] public section

open Filter Finset MeasureTheory MvPolynomial
open scoped Topology

namespace SigmaModel.RotorFree

noncomputable section

/-- The falling factorial ratio of L6396, including at cutoff zero. -/
def cutoff (N k : ℕ) : ℝ := (N.descFactorial k : ℝ) / (N : ℝ) ^ k

theorem cutoff_nonneg (N k : ℕ) : 0 ≤ cutoff N k := by
  unfold cutoff
  positivity

theorem cutoff_le_one (N k : ℕ) : cutoff N k ≤ 1 := by
  unfold cutoff
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow N k

theorem tendsto_cutoff (k : ℕ) : Tendsto (fun N => cutoff N k) atTop (𝓝 1) := by
  have hz : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ k ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr hN))
  exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial k)

/-- A signed coordinate monomial at one site. -/
def spinPower {n : ℕ} (a : Fin n →₀ ℕ) (q : Sph n) : ℂ :=
  a.prod fun j m => signedCoordinate q j ^ m

private theorem continuous_spinPower {n : ℕ} (a : Fin n →₀ ℕ) :
    Continuous (spinPower a) :=
  continuous_finsetProd _ fun j _ => (continuous_signedCoordinate j).pow _

private theorem integrable_spinPower {n : ℕ} (hn : 0 < n) (a : Fin n →₀ ℕ) :
    Integrable (spinPower a) (sphUnif n) := by
  have := isProbabilityMeasure_sphUnif hn
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (continuous_spinPower a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def powerMoment (n m : ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ a ∈ (univ : Finset (Fin n)).finsuppAntidiag m,
    monomial a ((∫ q, spinPower a q ∂sphUnif n) / (factorialWeight a : ℂ))

private theorem coeff_powerMoment (n m : ℕ) (a : Fin n →₀ ℕ) :
    (powerMoment n m).coeff a =
      if a.degree = m then (∫ q, spinPower a q ∂sphUnif n) / (factorialWeight a : ℂ)
      else 0 := by
  classical
  simp only [powerMoment, coeff_sum, coeff_monomial, sum_ite_eq', mem_finsuppAntidiag',
    subset_univ, and_true]
  rfl

theorem factorialWeight_mul_multinomial {σ : Type*} (a : σ →₀ ℕ) :
    (factorialWeight a : ℂ) * (a.multinomial : ℂ) = (a.degree.factorial : ℂ) := by
  have hm : a.multinomial = Nat.multinomial a.support a := rfl
  have hd : a.degree = ∑ i ∈ a.support, a i := rfl
  rw [hm, hd, factorialWeight, Finsupp.prod, Complex.ofReal_prod]
  push_cast
  exact_mod_cast Nat.multinomial_spec a.support a

private theorem sourcePower_expansion {n : ℕ} (q : Sph n) (m : ℕ) :
    ((∑ j, signedCoordinate q j • X j : MvPolynomial (Fin n) ℂ) ^ m) =
      ∑ a ∈ (univ : Finset (Fin n)).finsuppAntidiag m,
        monomial a ((a.multinomial : ℂ) * spinPower a q) := by
  classical
  ext a
  rw [coeff_linearCombination_X_pow_of_fintype]
  simp only [coeff_sum, coeff_monomial, sum_ite_eq', mem_finsuppAntidiag',
    subset_univ, and_true, spinPower]

private theorem eval_powerMoment {n : ℕ} (hn : 0 < n) (m : ℕ) (z : Fin n → ℂ) :
    eval z (powerMoment n m) =
      ∫ q : Sph n, (∑ j, z j * signedCoordinate q j) ^ m / (m.factorial : ℂ)
        ∂sphUnif n := by
  classical
  have hpoint (q : Sph n) :
      (∑ j, z j * signedCoordinate q j) ^ m / (m.factorial : ℂ) =
        ∑ a ∈ (univ : Finset (Fin n)).finsuppAntidiag m,
          (spinPower a q / (factorialWeight a : ℂ)) * a.prod (fun j k => z j ^ k) := by
    have h := congrArg (eval z) (sourcePower_expansion q m)
    simp only [map_pow, map_sum, smul_eq_C_mul, map_mul, eval_C, eval_X, eval_monomial] at h
    simp_rw [mul_comm (z _), h, sum_div]
    refine sum_congr rfl fun a ha => ?_
    have hd : a.degree = m := (mem_finsuppAntidiag'.mp ha).1
    rw [← hd, ← factorialWeight_mul_multinomial]
    have hf : (factorialWeight a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (factorialWeight_pos a).ne'
    have hm : (a.multinomial : ℂ) ≠ 0 := by
      intro hm
      have hh := factorialWeight_mul_multinomial a
      rw [hm, mul_zero] at hh
      exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hh.symm
    field_simp
  simp_rw [hpoint, powerMoment, map_sum, eval_monomial]
  rw [integral_finsetSum _]
  · simp only [integral_mul_const, integral_div]
  · exact fun a _ => ((integrable_spinPower hn a).div_const _).mul_const _

private theorem oddFactor_mul_factorial (k : ℕ) :
    (Bg.SphereMomentProof.oddFactor k : ℂ) * (2 : ℂ) ^ k * (k.factorial : ℂ) =
      ((2 * k).factorial : ℂ) := by
  induction k with
  | zero => simp [Bg.SphereMomentProof.oddFactor]
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
    push_cast
    rw [← ih]
    have ho : Bg.SphereMomentProof.oddFactor (k + 1) =
        Bg.SphereMomentProof.oddFactor k * (2 * (k : ℝ) + 1) := prod_range_succ _ _
    rw [ho, Nat.factorial_succ k, pow_succ]
    push_cast
    ring

private def radialFactor (d k : ℕ) : ℝ :=
  ∏ j ∈ range k, (((d + 1 : ℕ) : ℝ) / 2 + (j : ℝ))

private theorem momentDenom_eq (d k : ℕ) :
    Bg.sphereMomentDenom (d + 1) k = 2 ^ k * radialFactor d k := by
  unfold Bg.sphereMomentDenom radialFactor
  calc
    _ = ∏ j ∈ range k, (2 : ℝ) * (((d + 1 : ℕ) : ℝ) / 2 + (j : ℝ)) :=
      prod_congr rfl fun _ _ => by ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

private theorem signedSquare (d : ℕ) (z : Fin (d + 1) → ℂ) :
    (∑ j, ((if j.val = 0 then Complex.I else 1) * z j) ^ 2) = -lorentzSquare z := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero,
    ite_false, mul_pow, Complex.I_sq]
  simp [lorentzSquare, lorentzPair, pow_two, sub_eq_add_neg, add_comm]

private theorem integral_const_one_sphere (d : ℕ) :
    (∫ _ : Sph (d + 1), (1 : ℂ) ∂sphUnif (d + 1)) = 1 := by
  have h := (Bg.SphereFreeTransform.proof (d + 1) (Nat.zero_lt_succ d) 0).2.2
  change (∫ q : Sph (d + 1), Complex.exp (∑ j, (0 : ℂ) * ((q : Amb (d + 1)) j : ℂ))
    ∂sphUnif (d + 1)) = ∑' k : ℕ, (∑ _ : Fin (d + 1), (0 : ℂ) ^ 2) ^ k /
      (2 ^ k * (k.factorial : ℂ) * (Bg.sphereMomentDenom (d + 1) k : ℂ)) at h
  simpa [zero_pow_eq, ite_div, Bg.sphereMomentDenom] using h

private theorem eval_even_powerMoment (d k : ℕ) (z : Fin (d + 1) → ℂ) :
    eval z (powerMoment (d + 1) (2 * k)) =
      (-lorentzSquare z) ^ k / ((k.factorial : ℂ) * 4 ^ k * (radialFactor d k : ℂ)) := by
  rw [eval_powerMoment (Nat.zero_lt_succ d), integral_div]
  cases k with
  | zero => simpa [radialFactor] using integral_const_one_sphere d
  | succ k =>
    let w (j : Fin (d + 1)) := (if j.val = 0 then Complex.I else 1) * z j
    have hw (q : Sph (d + 1)) :
        (∑ j, z j * signedCoordinate q j) = ∑ j, w j * ((q : Amb (d + 1)) j : ℂ) :=
      sum_congr rfl fun j _ => by simp [w, signedCoordinate, mul_left_comm, mul_assoc]
    simp_rw [hw, Bg.SphereMomentProof.sphere_even_power (Nat.zero_lt_succ d),
      show (∑ j, w j ^ 2) = _ from signedSquare d z,
      momentDenom_eq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, div_div,
      ← oddFactor_mul_factorial]
    have hp : (Bg.SphereMomentProof.oddFactor (k + 1) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr
        (ne_of_gt (prod_pos fun _ _ => by positivity))
    rw [show 4 = (2 : ℂ) * 2 by norm_num, mul_pow]
    rw [← mul_div_mul_left ((-lorentzSquare z) ^ (k + 1)) _ hp]
    congr 1
    ring

/-- The one-site Laguerre polynomial in its own coordinates, with complex coefficients. -/
def sitePolynomial (d N : ℕ) : MvPolynomial (Fin (d + 1)) ℂ :=
  Polynomial.eval₂ (MvPolynomial.C.comp Complex.ofRealHom) (lorentzSquare X)
    (Bg.laguerreFactor ((d + 1 : ℕ) / 2 : ℝ) N)

private theorem sitePolynomial_expansion (d N : ℕ) :
    sitePolynomial d N = ∑ k ∈ range (N + 1),
      C (cutoff N k : ℂ) * powerMoment (d + 1) (2 * k) := by
  apply MvPolynomial.funext
  intro z
  simp only [sitePolynomial, Bg.laguerreFactor, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, RingHom.comp_apply,
    Complex.ofRealHom, map_sum, map_mul, map_pow, eval_C, eval_even_powerMoment]
  refine sum_congr rfl fun k _ => ?_
  have he : eval z (lorentzSquare X : MvPolynomial (Fin (d + 1)) ℂ) = lorentzSquare z := by
    simp [lorentzSquare, lorentzPair]
  rw [he]
  change ((((-1 : ℝ) ^ k * (N.descFactorial k : ℝ)) /
    ((k.factorial : ℝ) * (4 * (N : ℝ)) ^ k * radialFactor d k) : ℝ) : ℂ) *
      lorentzSquare z ^ k = _
  rw [neg_pow (lorentzSquare z)]
  unfold cutoff
  push_cast
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem integral_spinPower_odd {n : ℕ} (a : Fin n →₀ ℕ) (ha : Odd a.degree) :
    (∫ q, spinPower a q ∂sphUnif n) = 0 := by
  have hj : ∃ j, Odd (a j) := by
    by_contra! hn
    exact (Nat.not_even_iff_odd.mpr ha)
      (even_sum _ fun j _ => Nat.not_odd_iff_even.mp (hn j))
  have h (q : Sph n) :
      spinPower a q = (∏ j, (if j.val = 0 then Complex.I else 1) ^ a j) *
        ((∏ j, (q : Amb n) j ^ a j : ℝ) : ℂ) := by
    rw [spinPower, Finsupp.prod_fintype _ _ (by simp), Complex.ofReal_prod, ← prod_mul_distrib]
    simp [signedCoordinate, mul_pow]
  simp_rw [h, integral_const_mul, integral_complex_ofReal,
    (Bg.SphereMonomialSigns.proof n a).2.1 hj, Complex.ofReal_zero, mul_zero]

/-- At a fixed exponent the site cutoff is a single falling factorial ratio. -/
theorem coeff_sitePolynomial (d N : ℕ) (a : Fin (d + 1) →₀ ℕ) :
    (sitePolynomial d N).coeff a = (cutoff N (a.degree / 2) : ℂ) *
      ((∫ q, spinPower a q ∂sphUnif (d + 1)) / (factorialWeight a : ℂ)) := by
  classical
  rw [sitePolynomial_expansion]
  simp only [coeff_sum, coeff_C_mul, coeff_powerMoment]
  by_cases he : Even a.degree
  · obtain ⟨m, hm⟩ := he
    have hd : a.degree = 2 * (a.degree / 2) := by omega
    rw [sum_eq_single (a.degree / 2)]
    · rw [ite_eq_left hd]
    · intro k _ hk
      rw [ite_eq_right (by omega), mul_zero]
    · intro hk
      have hn : N < a.degree / 2 := by simpa using hk
      simp [cutoff, Nat.descFactorial_eq_zero_iff_lt.mpr hn]
  · have ha : Odd a.degree := Nat.not_even_iff_odd.mp he
    rw [integral_spinPower_odd a ha, zero_div, mul_zero]
    simp

end

end SigmaModel.RotorFree
