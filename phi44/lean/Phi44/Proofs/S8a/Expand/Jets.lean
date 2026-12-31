module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S7.Entry.Jets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! Derivatives of the reference quadratic and the Wick quartic in lines 1836–1838. -/

open Finset Matrix Phi44.Proofs.Entry
open scoped Matrix ContDiff

namespace Phi44.Proofs.Expand

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}

private noncomputable def row {X : Type*} (J : Matrix X (TorusSite N) ℝ) (x : X) :
    TorusField N →L[ℝ] ℝ :=
  ∑ y, J x y • ContinuousLinearMap.proj y

private theorem row_apply {X : Type*} (J : Matrix X (TorusSite N) ℝ) (x : X) (φ : TorusField N) :
    row J x φ = (J *ᵥ φ) x := by
  simp only [row, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]

private theorem row_single {X : Type*} (J : Matrix X (TorusSite N) ℝ) (x : X) (y : TorusSite N) :
    row J x (Pi.single y 1) = J x y := by
  rw [row_apply, Matrix.mulVec_single_one]
  rfl

private theorem refQuad_as_siteEnergy :
    refQuad b m N ν t = siteEnergy (refCov b m N ν t)⁻¹ (fun _ => 0) := by
  funext φ
  simp only [refQuad, siteEnergy, sum_const_zero, add_zero]
  ring

public theorem refQuad_smooth :
    ContDiff ℝ ∞ (refQuad b m N ν t) := by
  rw [refQuad_as_siteEnergy]
  exact siteEnergy_contDiff _ contDiff_const

public theorem refQuad_entry_high {k : ℕ} (hk : 3 ≤ k)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (refQuad b m N ν t) φ xs = 0 := by
  rw [derivEntry, refQuad_as_siteEnergy, siteEnergy_iteratedFDeriv _ contDiff_const hk]
  simp

public theorem refQuad_entry_two (h : (refCov b m N ν t).PosDef) (φ : TorusField N)
    (xs : Fin 2 → TorusSite N) :
    derivEntry 2 (refQuad b m N ν t) φ xs = (refCov b m N ν t)⁻¹ (xs 0) (xs 1) := by
  rw [derivEntry, refQuad_as_siteEnergy, siteEnergy_second _ contDiff_const]
  simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, zero_mul, sum_const_zero, add_zero,
    Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  rw [show (refCov b m N ν t)⁻¹ (xs 1) (xs 0) = (refCov b m N ν t)⁻¹ (xs 0) (xs 1)
    from h.isHermitian.inv.apply _ _]
  ring

public theorem quartic_smooth :
    ContDiff ℝ ∞ (quarticPart b m N ν t g) := by
  unfold quarticPart
  simp_rw [← row_apply]
  fun_prop

private theorem centeredQuartic_deriv (v z : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => x ^ 4 - 6 * v * x ^ 2) z =
      (4 : ℕ).descFactorial k * z ^ (4 - k) -
        6 * v * ((2 : ℕ).descFactorial k * z ^ (2 - k)) := by
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop)]
  rw [iteratedDeriv_const_mul_field (6 * v) (fun x : ℝ => x ^ 2), iteratedDeriv_pow, iteratedDeriv_pow]

private theorem quartic_entry (k : ℕ) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (quarticPart b m N ν t g) φ xs =
      (ν ^ 2 * g / 4) * ∑ x,
        (∏ i, condMean b 0 m N ν t x (xs i)) *
          iteratedDeriv k (fun z : ℝ => z ^ 4 - 6 * levelZeroCov b m N ν t x x * z ^ 2)
            ((condMean b 0 m N ν t *ᵥ φ) x) := by
  let J := condMean b 0 m N ν t
  let P (x : TorusSite (b ^ (m - 0) * N)) (z : ℝ) := z ^ 4 - 6 * levelZeroCov b m N ν t x x * z ^ 2
  have hp (x : TorusSite (b ^ (m - 0) * N)) : ContDiff ℝ (k : ℕ) (P x) := by unfold P; fun_prop
  have hs : ContDiff ℝ (k : ℕ) (fun φ => ∑ x, P x (row J x φ)) :=
    ContDiff.sum fun x _ => (hp x).comp (row J x).contDiff
  have he : quarticPart b m N ν t g = fun φ => (ν ^ 2 * g / 4) * ∑ x, P x (row J x φ) := by
    funext φ
    simp only [quarticPart, P, J, row_apply]
  rw [derivEntry, he]
  have hsc := iteratedFDeriv_const_smul_apply' (a := ν ^ 2 * g / 4) (x := φ) hs.contDiffAt
  change iteratedFDeriv ℝ k (fun φ => (ν ^ 2 * g / 4) • ∑ x, P x (row J x φ)) φ _ = _
  rw [hsc, _root_.smul_apply, smul_eq_mul,
    iteratedFDeriv_fun_sum_apply (u := univ) (f := fun x φ => P x (row J x φ))
      (fun x _ => ((hp x).comp (row J x).contDiff).contDiffAt)]
  congr 1
  rw [_root_.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  change iteratedFDeriv ℝ k (P x ∘ row J x) φ _ = _
  rw [(row J x).iteratedFDeriv_comp_right (hp x) φ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, row_single, smul_eq_mul]
  rw [row_apply]

public theorem quartic_entry_two (φ : TorusField N) (xs : Fin 2 → TorusSite N) :
    derivEntry 2 (quarticPart b m N ν t g) φ xs =
      3 * ν ^ 2 * g * ∑ x, (condMean b 0 m N ν t x (xs 0) * condMean b 0 m N ν t x (xs 1)) *
        (((condMean b 0 m N ν t *ᵥ φ) x) ^ 2 - levelZeroCov b m N ν t x x) := by
  rw [quartic_entry, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  norm_num [centeredQuartic_deriv, Nat.descFactorial, Fin.prod_univ_two]
  ring

public theorem quartic_entry_four (φ : TorusField N) (xs : Fin 4 → TorusSite N) :
    derivEntry 4 (quarticPart b m N ν t g) φ xs = 6 * ν ^ 2 * g * quarticProfile b m N ν t xs := by
  rw [quartic_entry, quarticProfile, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  norm_num [centeredQuartic_deriv, Nat.descFactorial]
  ring

public theorem quartic_entry_high {k : ℕ} (hk : 4 < k) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (quarticPart b m N ν t g) φ xs = 0 := by
  rw [quartic_entry]
  simp only [centeredQuartic_deriv, Nat.descFactorial_eq_zero_iff_lt.mpr hk,
    Nat.descFactorial_eq_zero_iff_lt.mpr (show 2 < k by omega), Nat.cast_zero, zero_mul, mul_zero,
    sub_zero, sum_const_zero]

public theorem remainder_smooth {H : TorusField N → ℝ} (hH : ContDiff ℝ 8 H) :
    ContDiff ℝ 8 (expandRemainder b m N ν t g H) :=
  ((hH.sub contDiff_const).sub (contDiff_infty.mp refQuad_smooth 8)).sub
    (contDiff_infty.mp quartic_smooth 8)

public theorem remainder_entry {H : TorusField N → ℝ} (hH : ContDiff ℝ 8 H)
    {k : ℕ} (hk : 1 ≤ k) (hk8 : k ≤ 8) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (expandRemainder b m N ν t g H) φ xs =
      derivEntry k H φ xs - derivEntry k (refQuad b m N ν t) φ xs -
        derivEntry k (quarticPart b m N ν t g) φ xs := by
  have h : ContDiff ℝ (k : ℕ) H := hH.of_le (by exact_mod_cast hk8)
  have hq : ContDiff ℝ (k : ℕ) (refQuad b m N ν t) := contDiff_infty.mp refQuad_smooth k
  have hp : ContDiff ℝ (k : ℕ) (quarticPart b m N ν t g) := contDiff_infty.mp quartic_smooth k
  unfold expandRemainder derivEntry
  rw [fun_iteratedFDeriv_sub_apply (((h.sub contDiff_const).sub hq).contDiffAt) hp.contDiffAt,
    fun_iteratedFDeriv_sub_apply ((h.sub contDiff_const).contDiffAt) hq.contDiffAt,
    fun_iteratedFDeriv_sub_apply h.contDiffAt contDiff_const.contDiffAt, iteratedFDeriv_const_of_ne (by omega)]
  simp only [Pi.zero_apply, sub_zero, _root_.sub_apply]

public theorem remainder_even {H : TorusField N → ℝ} (h : ∀ φ, H (-φ) = H φ)
    (φ : TorusField N) :
    expandRemainder b m N ν t g H (-φ) = expandRemainder b m N ν t g H φ := by
  simp only [expandRemainder, h, refQuad, quarticPart, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, Pi.neg_apply, even_two.neg_pow, (by decide : Even 4).neg_pow]

public theorem even_entry_odd_zero {H : TorusField N → ℝ} {a k : ℕ} (h : ContDiff ℝ a H)
    (hk : k ≤ a) (he : ∀ φ, H (-φ) = H φ) (ho : Odd k) (xs : Fin k → TorusSite N) :
    derivEntry k H 0 xs = 0 := by
  have hfun : (fun φ => H ((-1 : ℝ) • φ)) = H := by
    funext φ
    rw [neg_one_smul, he]
  have hcalc := iteratedFDeriv_comp_const_smul (-1 : ℝ) (h.of_le (by exact_mod_cast hk))
  rw [hfun] at hcalc
  have hz := congrArg (fun F => F (0 : TorusField N) (fun i => Pi.single (xs i) 1)) hcalc
  change derivEntry k H 0 xs = (-1 : ℝ) ^ k * derivEntry k H ((-1 : ℝ) • 0) xs at hz
  rw [smul_zero, ho.neg_one_pow, neg_one_mul] at hz
  linarith only [hz]

end Phi44.Proofs.Expand
