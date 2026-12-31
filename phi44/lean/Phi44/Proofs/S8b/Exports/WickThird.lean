module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Third derivative of the transported Wick cube

The third derivative in paper line 2612 is the quartic profile with
one index contracted against the wave.
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private noncomputable def wickRow (f : TorusSite N → ℝ) : TorusField N →L[ℝ] ℝ :=
  ∑ x, f x • ContinuousLinearMap.proj x

private theorem wickRow_apply (f : TorusSite N → ℝ) (φ : TorusField N) :
    wickRow f φ = f ⬝ᵥ φ := by
  simp only [wickRow, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, dotProduct]

private theorem wickRow_single (f : TorusSite N → ℝ) (x : TorusSite N) :
    wickRow f (Pi.single x 1) = f x := by
  classical
  rw [wickRow_apply]
  simp [dotProduct, Pi.single_apply, mul_ite]

private theorem exports_wick_term_third (f : TorusSite N → ℝ) (c : ℝ) (a : ℂ)
    (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntryC 3 (fun ψ => a * (((f ⬝ᵥ ψ) ^ 3 - c * (f ⬝ᵥ ψ) : ℝ) : ℂ)) φ xs =
      a * (6 * ∏ i, (f (xs i) : ℂ)) := by
  let L := wickRow f
  let T (s : ℝ) := s ^ 3 - c * s
  let B : ℝ →L[ℝ] ℂ := a • Complex.ofRealCLM
  have ht : ContDiff ℝ 3 T := by unfold T; fun_prop
  have hder (s : ℝ) : iteratedDeriv 3 T s = 6 := by
    unfold T
    rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul _ (by fun_prop)]
    norm_num [iteratedDeriv_pow, iteratedDeriv_fun_id, Nat.descFactorial]
  have hF : (fun ψ => a * (((f ⬝ᵥ ψ) ^ 3 - c * (f ⬝ᵥ ψ) : ℝ) : ℂ)) = B ∘ T ∘ L := by
    funext ψ
    change _ = B (T (L ψ))
    simp only [B, T, L, wickRow_apply, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  unfold derivEntryC
  rw [hF, B.iteratedFDeriv_comp_left (ht.comp L.contDiff).contDiffAt le_rfl,
    L.iteratedFDeriv_comp_right ht φ le_rfl]
  change B (iteratedFDeriv ℝ 3 T (L φ) (fun i => L (Pi.single (xs i) 1))) = _
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hder, L, wickRow_single, B, smul_apply,
    smul_eq_mul, Complex.ofRealCLM_apply]
  push_cast
  ring

/-- The third derivative is independent of the field and contracts one index of the quartic profile. -/
public theorem exports_wickCube_third (m : ℕ) (ν t : ℝ) (j : TorusSite N)
    (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntryC 3 (wickCube b m N ν t j) φ xs =
      6 * ∑ y, waveCoeff j y * (quarticProfile b m N ν t (Fin.cons y xs) : ℂ) := by
  let J := condMean b 0 m N ν t
  let P (x : TorusSite (b ^ (m - 0) * N)) (y : TorusSite N) (ψ : TorusField N) :=
    (waveCoeff j y * (J x y : ℂ)) *
      ((((J x) ⬝ᵥ ψ) ^ 3 - (3 * levelZeroCov b m N ν t x x) * ((J x) ⬝ᵥ ψ) : ℝ) : ℂ)
  have hc (x : TorusSite (b ^ (m - 0) * N)) (y : TorusSite N) :
      ContDiff ℝ 3 (P x y) := by
    unfold P
    refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
    have hrow : ContDiff ℝ 3 (fun ψ : TorusField N => (J x) ⬝ᵥ ψ) := by
      rw [show (fun ψ : TorusField N => J x ⬝ᵥ ψ) = wickRow (J x) from
        funext (fun ψ => (wickRow_apply (J x) ψ).symm)]
      exact (wickRow (J x)).contDiff
    exact (hrow.pow 3).sub (contDiff_const.mul hrow)
  have he : wickCube b m N ν t j = fun ψ => ∑ x, ∑ y, P x y ψ := rfl
  unfold derivEntryC
  rw [he, iteratedFDeriv_fun_sum_apply (fun x _ => (ContDiff.sum fun y _ => hc x y).contDiffAt),
    sum_apply]
  have hterm (x : TorusSite (b ^ (m - 0) * N)) :
      iteratedFDeriv ℝ 3 (fun ψ => ∑ y, P x y ψ) φ (fun i => Pi.single (xs i) 1) =
        ∑ y, (waveCoeff j y * (J x y : ℂ)) * (6 * ∏ i, (J x (xs i) : ℂ)) := by
    rw [iteratedFDeriv_fun_sum_apply (fun y _ => (hc x y).contDiffAt),
      sum_apply]
    exact Finset.sum_congr rfl fun y _ =>
      exports_wick_term_third (J x) _ (waveCoeff j y * (J x y : ℂ)) φ xs
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_comm]
  unfold quarticProfile
  simp only [Complex.ofReal_sum, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    dsimp only [J]
    push_cast
    ring

end Phi44.Proofs
