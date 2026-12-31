module

public import Phi44.Defs.S8a.StepObjects
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Jets of the transported quartic

The quartic in paper line 1859 has no jets above order four.
Its third derivative is the contraction of the constant fourth
derivative with the field.
-/

open Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}

private noncomputable def stepA_meanCLM (u : TorusSite (b ^ (m - 0) * N)) : TorusField N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj u).comp (condMean b 0 m N ν t).mulVecLin.toContinuousLinearMap

private theorem stepA_jet_pow (L : TorusField N →L[ℝ] ℝ) (n k : ℕ)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (fun ψ => (L ψ)^n) φ xs =
      (n.descFactorial k : ℝ) * (L φ) ^ (n - k) * ∏ i, L (Pi.single (xs i) 1) := by
  change (iteratedFDeriv ℝ k ((· ^ n) ∘ L) φ) (fun i => Pi.single (xs i) 1) = _
  rw [L.iteratedFDeriv_comp_right (show ContDiff ℝ k (fun x : ℝ => x ^ n) from contDiff_id.pow n) φ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedDeriv_pow, smul_eq_mul, mul_comm]

/-- The order-(k) jet of the quartic is a sum of the jets of powers of
the corresponding linear Gaussian means. -/
public theorem stepA_quartic_jet (k : ℕ) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (quarticPart b m N ν t g) φ xs =
      (ν^2 * g / 4) * ∑ u,
        (((4 : ℕ).descFactorial k : ℝ) * ((condMean b 0 m N ν t *ᵥ φ) u)^(4-k) -
          (6 * levelZeroCov b m N ν t u u) * ((2 : ℕ).descFactorial k : ℝ) *
            ((condMean b 0 m N ν t *ᵥ φ) u)^(2-k)) *
        ∏ i, condMean b 0 m N ν t u (xs i) := by
  let L : TorusSite (b ^ (m - 0) * N) → TorusField N →L[ℝ] ℝ := fun u => stepA_meanCLM (ν := ν) (t := t) u
  let f (u : TorusSite (b ^ (m - 0) * N)) (ψ : TorusField N) :=
    (L u ψ)^4 - (6 * levelZeroCov b m N ν t u u) * (L u ψ)^2
  have hf (u : TorusSite (b ^ (m - 0) * N)) : ContDiff ℝ k (f u) :=
    ((L u).contDiff.pow 4).sub (((L u).contDiff.pow 2).const_smul (6 * levelZeroCov b m N ν t u u))
  have he : quarticPart b m N ν t g = (ν^2 * g / 4) • (fun ψ => ∑ u, f u ψ) := rfl
  rw [he, derivEntry, iteratedFDeriv_const_smul_apply (ContDiff.sum (fun u _ => hf u)).contDiffAt,
    _root_.smul_apply, smul_eq_mul, iteratedFDeriv_fun_sum_apply (fun u _ => (hf u).contDiffAt),
    _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have hd : derivEntry k (f u) φ xs =
      derivEntry k (fun ψ => (L u ψ)^4) φ xs -
        (6 * levelZeroCov b m N ν t u u) * derivEntry k (fun ψ => (L u ψ)^2) φ xs := by
    let d : ℝ := 6 * levelZeroCov b m N ν t u u
    change ((iteratedFDeriv ℝ k (fun ψ => (L u ψ)^4 - d • (L u ψ)^2) φ)
      (fun i => Pi.single (xs i) 1)) = _
    rw [fun_iteratedFDeriv_sub_apply ((L u).contDiff.pow 4).contDiffAt
      (((L u).contDiff.pow 2).const_smul d).contDiffAt]
    rw [iteratedFDeriv_const_smul_apply' ((L u).contDiff.pow 2).contDiffAt]
    rfl
  change derivEntry k (f u) φ xs = _
  rw [hd, stepA_jet_pow, stepA_jet_pow]
  have hL (i : Fin k) : L u (Pi.single (xs i) 1) = condMean b 0 m N ν t u (xs i) := by
    change (condMean b 0 m N ν t *ᵥ Pi.single (xs i) 1) u = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hLu : L u φ = (condMean b 0 m N ν t *ᵥ φ) u := rfl
  simp only [hLu, hL]
  ring

/-- All orders above four vanish. -/
public theorem stepA_quartic_higher {k : ℕ} (hk : 5 ≤ k)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (quarticPart b m N ν t g) φ xs = 0 := by
  rw [stepA_quartic_jet,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 4 < k),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 2 < k)]
  simp

/-- The third derivative is the field applied to the fourth-order
tensor. -/
public theorem stepA_quartic_third (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntry 3 (quarticPart b m N ν t g) φ xs =
      ∑ y, φ y * (6 * ν^2 * g * quarticProfile b m N ν t (Fin.cons y xs)) := by
  rw [stepA_quartic_jet]
  norm_num [Nat.descFactorial, quarticProfile, Fin.prod_univ_succ]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end Phi44.Proofs
