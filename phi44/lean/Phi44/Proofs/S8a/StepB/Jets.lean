module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S7.Entry.Jets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! Derivatives of the reference quadratic and the Wick quartic in lines 1836–1838. -/

open Finset Matrix Phi44.Proofs.Entry
open scoped Matrix ContDiff

namespace Phi44.Proofs.StepB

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


private theorem quad_as_energy (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    (fun z : TorusField N => (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z))) =
      siteEnergy A (fun _ => 0) := by
  funext z
  simp only [siteEnergy, sum_const_zero, add_zero]
  ring

public theorem quad_smooth (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    ContDiff ℝ ∞ (fun z : TorusField N => (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z))) := by
  rw [quad_as_energy]
  exact siteEnergy_contDiff _ contDiff_const

public theorem quad_entry_high (A : Matrix (TorusSite N) (TorusSite N) ℝ) {k : ℕ} (hk : 3 ≤ k)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) φ xs = 0 := by
  rw [derivEntry, quad_as_energy, siteEnergy_iteratedFDeriv _ contDiff_const hk]
  simp

public theorem residual_smooth {r : ℝ} {H : TorusField N → ℝ} (hH : ContDiff ℝ 8 H) :
    ContDiff ℝ 8 (stepVr b m N ν t r g H) := by
  have hm : ContDiff ℝ 8 (fun φ => ν * r * massQuad b m N ν t φ) :=
    ((quad_smooth (refInvDerivT b m N ν t)).of_le (by simp)).const_smul (ν * r)
  exact (((hH.sub hm).sub contDiff_const).sub (contDiff_infty.mp refQuad_smooth 8)).sub
    (contDiff_infty.mp quartic_smooth 8)

public theorem residual_entry {r : ℝ} {H : TorusField N → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hk8 : k ≤ 8) (hH : ContDiff ℝ 8 H) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (stepVr b m N ν t r g H) φ xs =
      derivEntry k H φ xs - derivEntry k (quarticPart b m N ν t g) φ xs := by
  let M := massQuad b m N ν t
  let Q := refQuad b m N ν t
  let P := quarticPart b m N ν t g
  let H₀ := fun z => H z - (ν * r) • M z
  have h : ContDiff ℝ k H := hH.of_le (by exact_mod_cast hk8)
  have hm : ContDiff ℝ k M := contDiff_infty.mp (quad_smooth _) k
  have hq : ContDiff ℝ k Q := contDiff_infty.mp refQuad_smooth k
  have hp : ContDiff ℝ k P := contDiff_infty.mp quartic_smooth k
  have h₀ : ContDiff ℝ k H₀ := h.sub (hm.const_smul _)
  have hc : ContDiff ℝ k (fun _ : TorusField N => H₀ 0) := contDiff_const
  change derivEntry k (fun z => H₀ z - H₀ 0 - Q z - P z) φ xs = _
  unfold derivEntry
  rw [fun_iteratedFDeriv_sub_apply (((h₀.sub hc).sub hq).contDiffAt) hp.contDiffAt,
    fun_iteratedFDeriv_sub_apply ((h₀.sub hc).contDiffAt) hq.contDiffAt,
    fun_iteratedFDeriv_sub_apply h₀.contDiffAt hc.contDiffAt, iteratedFDeriv_const_of_ne (by omega)]
  have he : iteratedFDeriv ℝ k H₀ φ = iteratedFDeriv ℝ k H φ -
      (ν * r) • iteratedFDeriv ℝ k M φ := by
    exact (fun_iteratedFDeriv_sub_apply h.contDiffAt (hm.const_smul _).contDiffAt).trans
      (by rw [iteratedFDeriv_const_smul_apply' hm.contDiffAt])
  simp only [he, _root_.sub_apply, Pi.zero_apply, sub_zero, _root_.smul_apply, smul_eq_mul]
  change derivEntry k H φ xs - ν * r * derivEntry k M φ xs -
    derivEntry k Q φ xs - derivEntry k P φ xs = _
  rw [refQuad_entry_high hk, show derivEntry k M φ xs = 0 from quad_entry_high _ hk φ xs]
  simp only [mul_zero, sub_zero]
  rfl

end Phi44.Proofs.StepB
