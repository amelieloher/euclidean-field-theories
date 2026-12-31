module

public import Phi44.Proofs.S1314.Cubic.TensorDifferential
public import Phi44.Proofs.S1314.Cubic.SourceLocalization
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The cubic Wick polynomial as an odd observable

The third derivative has the envelope required in Lemma 8.20, which
is used at lines 4800 and 4814.
-/

open Matrix Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem cubic_derivEntryC_next (n : ℕ) (F : TorusField N → ℂ) (hF : ContDiff ℝ ∞ F)
    (φ : TorusField N) (xs : Fin (n + 1) → TorusSite N) :
    derivEntryC (n + 1) F φ xs = partialAt (fun ψ => derivEntryC n F ψ (Fin.tail xs)) (xs 0) φ := by
  let v (i : Fin (n + 1)) : TorusField N := Pi.single (xs i) (1 : ℝ)
  have he := ((hF.differentiable_iteratedFDeriv (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) φ).iteratedFDeriv_succ_apply_left'
    (m := v))
  exact he

private theorem cubic_derivEntryC_zero (F : TorusField N → ℂ) (φ : TorusField N) (xs : Fin 0 → TorusSite N) :
    derivEntryC 0 F φ xs = F φ := by
  simp [derivEntryC, iteratedFDeriv_zero_eq_comp]

private theorem cubic_partial_ofReal {F : TorusField N → ℝ} (hF : Differentiable ℝ F)
    (x : TorusSite N) (φ : TorusField N) :
    partialAt (fun ψ => (F ψ : ℂ)) x φ = (sitePartial x F φ : ℂ) := by
  unfold partialAt sitePartial
  exact congrArg (fun L : TorusField N →L[ℝ] ℂ => L (Pi.single x 1))
    (Complex.ofRealCLM.hasFDerivAt.comp φ (hF φ).hasFDerivAt).fderiv

private theorem cubic_partial_smooth_real {F : TorusField N → ℝ} (hF : ContDiff ℝ ∞ F) (x : TorusSite N) :
    ContDiff ℝ ∞ (sitePartial x F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

public theorem cubic_derivEntryC_three (F : TorusField N → ℝ) (hF : ContDiff ℝ ∞ F)
    (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntryC 3 (fun ψ => (F ψ : ℂ)) φ xs =
      (sitePartial (xs 0) (sitePartial (xs 1) (sitePartial (xs 2) F)) φ : ℂ) := by
  let G (ψ : TorusField N) := (F ψ : ℂ)
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hF
  have he (m : ℕ) (i : Fin (m + 1) → TorusSite N) (φ : TorusField N) :=
    cubic_derivEntryC_next m G hG φ i
  change derivEntryC 3 G φ xs = _
  simp_rw [he 2, he 1, he 0, cubic_derivEntryC_zero]
  change partialAt (fun φ => partialAt (fun φ => partialAt G (xs 2) φ) (xs 1) φ) (xs 0) φ = _
  change partialAt (fun φ => partialAt (fun φ => partialAt (fun ψ => (F ψ : ℂ)) (xs 2) φ) (xs 1) φ)
    (xs 0) φ = _
  simp_rw [cubic_partial_ofReal (hF.differentiable (by simp)),
    cubic_partial_ofReal ((cubic_partial_smooth_real hF (xs 2)).differentiable (by simp)),
    cubic_partial_ofReal ((cubic_partial_smooth_real (cubic_partial_smooth_real hF (xs 2))
      (xs 1)).differentiable (by simp))]

public theorem cubic_wickTensor_odd (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ) (φ : TorusField N) :
    cubicWickTensor C K (-φ) = -(cubicWickTensor C K φ) := by
  have h (i j k : TorusSite N) :
      wickProduct (fun x y => C x y) 3 ![i, j, k] (-φ) =
        -(wickProduct (fun x y => C x y) 3 ![i, j, k] φ) := by
    have h₁ := cubic_wick_three C i j k (-φ)
    have h₂ := cubic_wick_three C i j k φ
    change wickProduct (fun x y => C x y) 3 ![i, j, k] (-φ) = _ at h₁
    change wickProduct (fun x y => C x y) 3 ![i, j, k] φ = _ at h₂
    rw [h₁, h₂]
    simp only [Pi.neg_apply]
    ring
  change ∑ p, K p * wickProduct (fun x y => C x y) 3 ![p.1, p.2.1, p.2.2] (-φ) =
    -(∑ p, K p * wickProduct (fun x y => C x y) 3 ![p.1, p.2.1, p.2.2] φ)
  simp only [h, mul_neg, sum_neg_distrib]

public theorem cubic_wickTensor_translate (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (hC : ∀ i j a, C (i + a) (j + a) = C i j)
    (hK : ∀ i j k a, K (i + a, j + a, k + a) = K (i, j, k))
    (a : TorusSite N) (φ : TorusField N) :
    cubicWickTensor C K (fun x => φ (x + a)) = cubicWickTensor C K φ := by
  let e : Equiv.Perm (TorusSite N) := Equiv.addRight a
  let E := e.prodCongr (e.prodCongr e)
  let W (p : TorusSite N × TorusSite N × TorusSite N) (F : TorusField N) :=
    wickProduct (fun x y => C x y) 3 ![p.1, p.2.1, p.2.2] F
  have h (i j k : TorusSite N) : W (i, j, k) (fun x => φ (x + a)) = W (i + a, j + a, k + a) φ := by
    have h₁ := cubic_wick_three C i j k (fun x => φ (x + a))
    have h₂ := cubic_wick_three C (i + a) (j + a) (k + a) φ
    change W (i, j, k) (fun x => φ (x + a)) = _ at h₁
    change W (i + a, j + a, k + a) φ = _ at h₂
    rw [h₁, h₂]
    simp only [hC]
  change ∑ p, K p * W p (fun x => φ (x + a)) = ∑ p, K p * W p φ
  calc
    _ = ∑ p, K (E p) * W (E p) φ := by
      refine sum_congr rfl fun p _ => ?_
      rcases p with ⟨i, j, k⟩
      change K (i, j, k) * W (i, j, k) (fun x => φ (x + a)) =
        K (i + a, j + a, k + a) * W (i + a, j + a, k + a) φ
      rw [h, hK]
    _ = _ := Equiv.sum_comp E (fun p => K p * W p φ)

/-- A symmetric localized Wick kernel that is invariant under
translations yields an odd zero-momentum observable. -/
public theorem cubic_wickTensor_isOddObservable (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (hC : ∀ i j a, C (i + a) (j + a) = C i j)
    (hTr : ∀ i j k a, K (i + a, j + a, k + a) = K (i, j, k))
    {r B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ p, |K p| ≤ B / (N : ℝ) ^ 2 * Real.exp (-r * cubicRelativeWeight p)) :
    IsOddObservable (0 : TorusSite N) r 1 (6 * B) (fun φ => (cubicWickTensor C K φ : ℂ)) := by
  let F := cubicWickTensor C K
  have hF := cubic_wickTensor_contDiff C K
  refine ⟨Complex.ofRealCLM.contDiff.comp hF, ?_, ?_, ?_⟩
  · intro φ
    change ((cubicWickTensor C K (-φ) : ℝ) : ℂ) = -((cubicWickTensor C K φ : ℝ) : ℂ)
    rw [cubic_wickTensor_odd, Complex.ofReal_neg]
  · intro a φ
    change ((cubicWickTensor C K (fun x => φ (x + a)) : ℝ) : ℂ) = _
    rw [cubic_wickTensor_translate C K hC hTr a φ]
    simp [wavePhase]
  · intro φ xs
    rw [cubic_derivEntryC_three F hF, cubic_wickTensor_third_entry C K h₁ h₂, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
    have hSym : K (xs 2, xs 1, xs 0) = K (xs 0, xs 1, xs 2) := by
      exact (h₁ (xs 1) (xs 2) (xs 0)).trans ((h₂ (xs 1) (xs 0) (xs 2)).trans (h₁ (xs 0) (xs 1) (xs 2)))
    rw [hSym]
    have hEnv : Real.exp (-r * cubicRelativeWeight (xs 0, xs 1, xs 2)) ≤
        envGrowth r 1 xs ((1 : ℝ) • φ) := by
      let i := xs 0
      have hh : (∑ j, Real.exp (-r * torusDist i j + |((1 : ℝ) • φ) j|)) ≥ 1 := by
        refine le_trans ?_ (single_le_sum (f := fun j => Real.exp (-r * torusDist i j + |((1 : ℝ) • φ) j|))
          (fun _ _ => Real.exp_nonneg _) (mem_univ i))
        rw [coercive_dist_self, mul_zero, zero_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (abs_nonneg _)
      calc
        _ = Real.exp (-r * ∑ j : Fin 3, torusDist i (xs j)) := by
          simp [cubicRelativeWeight, Fin.sum_univ_succ, i, coercive_dist_self]
        _ ≤ Real.exp (-r * ∑ j : Fin 3, torusDist i (xs j)) *
            ∑ j, Real.exp (-r * torusDist i j + |((1 : ℝ) • φ) j|) :=
          le_mul_of_one_le_right (Real.exp_nonneg _) hh
        _ ≤ _ := by
          unfold envGrowth
          simp only [Pi.one_apply, one_mul]
          exact single_le_sum (f := fun z : TorusSite N =>
            Real.exp (-r * ∑ j : Fin 3, torusDist z (xs j)) *
              ∑ j, Real.exp (-r * torusDist z j + |((1 : ℝ) • φ) j|))
            (fun _ _ => by positivity) (mem_univ i)
    calc
      _ ≤ 6 * (B / (N : ℝ) ^ 2 * Real.exp (-r * cubicRelativeWeight (xs 0, xs 1, xs 2))) :=
        mul_le_mul_of_nonneg_left (hK _) (by norm_num)
      _ ≤ _ := by
        simp only [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          hEnv (by positivity)) hB) (by norm_num)

end Phi44.Proofs
