module

public import Phi44.Proofs.S7b.Ord5.Remainders
public import Phi44.Defs.S7b.ModeShift
import Phi44.Proofs.S7b.Ord5.Jets
import Phi44.Proofs.S7b.Ord5.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local bounds for the Taylor pieces in the fifth-order estimate

The bounds use paper lines 843, 852–853, and 857, as in the table
at lines 1445–1448.
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ} {K : AdmConstants} {ε ν t : ℝ}
  {H : TorusField N → ℝ} {φ w : TorusField N}

private theorem oddSmooth (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (oddIncrement H φ) :=
  (((hH.comp (contDiff_const.add contDiff_id)).sub
    (hH.comp (contDiff_const.sub contDiff_id))).div_const _).sub
      (fderiv ℝ H φ).contDiff

private theorem evenSmooth (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (evenIncrement H φ) :=
  ((((hH.comp (contDiff_const.add contDiff_id)).add
    (hH.comp (contDiff_const.sub contDiff_id))).div_const _).sub contDiff_const).sub
      hH |>.add contDiff_const

private theorem oddEntryOne (hH : ContDiff ℝ ∞ H) (xs : Fin 1 → TorusSite N) :
    derivEntry 1 (oddIncrement H φ) 0 xs = 0 := by
  let L := fderiv ℝ H φ
  have hh : HasFDerivAt H L φ := (hH.differentiable (by simp) φ).hasFDerivAt
  have hp := (show HasFDerivAt H L (φ + id 0) by simpa only [id_eq, add_zero] using hh).comp
    (0 : TorusField N) ((hasFDerivAt_id (0 : TorusField N)).const_add φ)
  have hn := (show HasFDerivAt H L (φ - id 0) by simpa only [id_eq, sub_zero] using hh).comp
    (0 : TorusField N) ((hasFDerivAt_id (0 : TorusField N)).const_sub φ)
  have he : HasFDerivAt (oddIncrement H φ) (0 : TorusField N →L[ℝ] ℝ) 0 := by
    have h := ((hp.sub hn).const_mul (1 / 2 : ℝ)).sub (L.hasFDerivAt (x := 0))
    convert h using 1
    · funext x
      simp only [oddIncrement, Pi.sub_apply, Function.comp_apply, L]
      ring
    · ext x
      simp [smul_eq_mul, L]
      ring
  rw [derivEntry, iteratedFDeriv_one_apply, he.fderiv, zero_apply]

private theorem oddEntryEven (hH : ContDiff ℝ ∞ H) {k : ℕ} (hk : 2 ≤ k) (he : Even k)
    (xs : Fin k → TorusSite N) : derivEntry k (oddIncrement H φ) 0 xs = 0 := by
  unfold derivEntry
  rw [ordFive_odd_jet hH φ hk, he.neg_one_pow, sub_self, zero_div, zero_smul, zero_apply]

private theorem evenEntryOdd (hH : ContDiff ℝ ∞ H) (hEven : ∀ z, H (-z) = H z)
    {k : ℕ} (hk : 1 ≤ k) (ho : Odd k) (xs : Fin k → TorusSite N) :
    derivEntry k (evenIncrement H φ) 0 xs = 0 := by
  unfold derivEntry
  rw [ordFive_even_jet hH φ hk, ho.neg_one_pow, ordFive_base_odd hH hEven ho]
  norm_num

private theorem baseEntryOdd (hH : ContDiff ℝ ∞ H) (hEven : ∀ z, H (-z) = H z)
    {k : ℕ} (hk : Odd k) (xs : Fin k → TorusSite N) : derivEntry k H 0 xs = 0 := by
  unfold derivEntry
  rw [ordFive_base_odd hH hEven hk, zero_apply]

private theorem growthNonneg {k : ℕ} {v : TorusField N} (hv : ∀ x, 0 ≤ v x)
    (r : ℝ) (xs : Fin k → TorusSite N) (z : TorusField N) : 0 ≤ envGrowth r v xs z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hv x) (Real.exp_nonneg _))
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

private theorem zeroEnv {r B : ℝ} (hB : 0 ≤ B) {v : TorusField N} (hv : ∀ x, 0 ≤ v x)
    {k : ℕ} (xs : Fin k → TorusSite N) : |(0 : ℝ)| ≤ B * env r v xs :=
  abs_zero.trans_le (mul_nonneg hB (Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (Real.exp_nonneg _)))

/-- The odd increment, its cubic part, and its fourth-order Taylor remainder. -/
public theorem ordFive_local_odd (hH : ContDiff ℝ ∞ H) (hAdm : AdmAtField K ε H φ w)
    (hε : ε ∈ Set.Ioc 0 1) (hr : 0 < K.ϱ') :
    let O := oddIncrement H φ
    let s (a : ℝ) := a * ordFiveLocalCost K.ϱ'
    let v := fun x => √(w x)
    IsLocalFactor (K.ϱ' / 16) 5 (s ε) v (fun z (_ : Fin 0 → TorusSite N) => O z) ∧
    IsLocalFactor (K.ϱ' / 16) 5 (s ε) v
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveTaylorTerm O 3 z) ∧
    IsLocalFactor (K.ϱ' / 16) 5 (s (ε ^ 2 * √ε)) v
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveRemainder O {3} z) := by
  dsimp only
  have hv : ∀ x, 0 ≤ √(w x) := fun _ => Real.sqrt_nonneg _
  have hs : ε ^ 2 * √ε ≤ ε := by
    have hh : √ε ≤ 1 := Real.sqrt_le_one.mpr hε.2
    exact (mul_le_of_le_one_right (sq_nonneg _) hh).trans (by rw [pow_two]; exact mul_le_of_le_one_right hε.1.le hε.2)
  have h3 (xs : Fin 3 → TorusSite N) :
      |derivEntry 3 (oddIncrement H φ) 0 xs| ≤ ε * env K.ϱ' (fun x => √(w x)) xs := by
    unfold derivEntry
    rw [ordFive_odd_jet hH φ (by decide : 2 ≤ 3)]
    norm_num
    exact hAdm.2.1 xs
  refine ⟨ordFive_factor_of_jets (oddSmooth hH) hr hε.1.le hv ?_ ?_,
    ordFive_term_factor (oddSmooth hH) (by decide) hr hε.1.le hv h3,
    ordFive_remainder_factor (oddSmooth hH) {3} (by simp) hr (by positivity) hv ?_ (fun z xs => (hAdm.2.2.2.2 z xs).1)⟩
  · intro k hk hk' xs
    interval_cases k
    · rw [oddEntryOne hH]; exact zeroEnv hε.1.le hv xs
    · rw [oddEntryEven hH (by decide) (by decide)]; exact zeroEnv hε.1.le hv xs
    · exact h3 xs
    · rw [oddEntryEven hH (by decide) (by decide)]; exact zeroEnv hε.1.le hv xs
  · intro z xs
    exact (hAdm.2.2.2.2 z xs).1.trans (mul_le_mul_of_nonneg_right hs
      (growthNonneg hv _ _ _))
  · intro k hk hk' hk₀ xs
    have hs' : 0 ≤ ε ^ 2 * √ε := by positivity
    interval_cases k
    · rw [oddEntryOne hH]; exact zeroEnv hs' hv xs
    · rw [oddEntryEven hH (by decide) (by decide)]; exact zeroEnv hs' hv xs
    · exact (hk₀ (by simp)).elim
    · rw [oddEntryEven hH (by decide) (by decide)]; exact zeroEnv hs' hv xs

/-- After subtracting the quadratic term, the even increment has quartic size. -/
public theorem ordFive_local_even (hH : ContDiff ℝ ∞ H) (hEven : ∀ z, H (-z) = H z)
    (hAdm : AdmAtField K ε H φ w) (hε : ε ∈ Set.Ioc 0 1)
    (hr : 0 < K.ϱ') (hΛ' : 1 ≤ K.Λ') (hw : IsWeight w) :
    IsLocalFactor (K.ϱ' / 16) 5 ((K.Λ' * ε ^ 2) * ordFiveLocalCost K.ϱ') w
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveRemainder (evenIncrement H φ) {2} z) := by
  have hv : ∀ x, 0 ≤ w x := fun x => (hw x).1
  have hB : 0 ≤ K.Λ' * ε ^ 2 := mul_nonneg (zero_le_one.trans hΛ') (sq_nonneg _)
  apply ordFive_remainder_factor (evenSmooth hH) {2} (by simp) hr hB hv
  · intro k hk hk' hk₀ xs
    interval_cases k
    · rw [evenEntryOdd hH hEven (by decide) (by decide)]; exact zeroEnv hB hv xs
    · exact (hk₀ (by simp)).elim
    · rw [evenEntryOdd hH hEven (by decide) (by decide)]; exact zeroEnv hB hv xs
    · unfold derivEntry
      rw [ordFive_even_jet hH φ (by decide : 1 ≤ 4)]
      norm_num [sub_apply]
      exact hAdm.2.2.1 xs
  · intro z xs
    exact (hAdm.2.2.2.2 z xs).2.trans
      (mul_le_mul_of_nonneg_right
        (by rw [mul_comm (K.Λ')]; exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_one.mpr hε.2).trans hΛ') (sq_nonneg _))
        (growthNonneg hv _ _ _))

/-- The nonlinear base part has quartic size. Subtracting its quartic
term leaves a remainder of size ε³, using the fifth bound in clause (i).
The energy at zero is retained, since the local bounds only read derivatives. -/
public theorem ordFive_local_base (hH : ContDiff ℝ ∞ H) (hEven : ∀ z, H (-z) = H z)
    (hBase : AdmBase K b m N ε H ν t) (hε : ε ∈ Set.Ioc 0 1)
    (hr : 0 < K.ϱ') (hς : K.ς ≤ 1) (hςpos : 0 ≤ K.ς) :
    let s (a : ℝ) := a * ordFiveLocalCost K.ϱ'
    IsLocalFactor (K.ϱ' / 16) 5 (s (ε ^ 2)) 1
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveRemainder H {2} z) ∧
    IsLocalFactor (K.ϱ' / 16) 5 (s (ε ^ 3)) 1
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveRemainder H {2, 4} z) := by
  dsimp only
  have hv : ∀ x : TorusSite N, 0 ≤ (1 : TorusField N) x := fun _ => zero_le_one
  refine ⟨ordFive_remainder_factor hH {2} (by simp) hr (sq_nonneg _) hv ?_ ?_,
    ordFive_remainder_factor hH {2, 4} (by simp) hr (pow_nonneg hε.1.le _) hv ?_ hBase.2.2.2.2⟩
  · intro k hk hk' hk₀ xs
    interval_cases k
    · rw [baseEntryOdd hH hEven (by decide)]; exact zeroEnv (sq_nonneg ε) hv xs
    · exact (hk₀ (by simp)).elim
    · rw [baseEntryOdd hH hEven (by decide)]; exact zeroEnv (sq_nonneg ε) hv xs
    · exact (hBase.2.2.2.1 xs).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hςpos hς))
          (Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (Real.exp_nonneg _)))
  · intro z xs
    exact (hBase.2.2.2.2 z xs).trans
      (mul_le_mul_of_nonneg_right
        (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hε.2)
        (growthNonneg hv _ _ _))
  · intro k hk hk' hk₀ xs
    have hε₃ : 0 ≤ ε ^ 3 := pow_nonneg hε.1.le _
    interval_cases k
    · rw [baseEntryOdd hH hEven (by decide)]; exact zeroEnv hε₃ hv xs
    · exact (hk₀ (by simp)).elim
    · rw [baseEntryOdd hH hEven (by decide)]; exact zeroEnv hε₃ hv xs
    · exact (hk₀ (by simp)).elim

end Phi44.Proofs
