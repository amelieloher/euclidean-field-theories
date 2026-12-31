module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Defs.S7b.LocalFactor
import Phi44.Proofs.S7b.Ord5.Jets
public import Phi44.Proofs.S7b.Ord5.LocalJets
import Phi44.Proofs.S7b.Ord5.LocalPieces
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local sizes of the two increments

The Taylor jets at zero and the fifth-derivative envelopes give the first-
and second-derivative bounds used at paper line 1597. The four descents
use a rate of `ϱ' / 16`, and the block scale can be chosen after that rate.
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {K : AdmConstants}
  {φ w : TorusField N} {ε : ℝ}

private theorem env_anti {r s : ℝ} (hrs : r ≤ s) {v : TorusField N}
    (hv : ∀ x, 0 ≤ v x) {k : ℕ} (ys : Fin k → TorusSite N) :
    env s v ys ≤ env r v ys := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hv x)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hrs)
    (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)

private theorem env_nonneg (r : ℝ) {v : TorusField N} (hv : ∀ x, 0 ≤ v x)
    {k : ℕ} (ys : Fin k → TorusSite N) : 0 ≤ env r v ys :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (Real.exp_nonneg _)

private theorem growth_nonneg (r : ℝ) {v : TorusField N} (hv : ∀ x, 0 ≤ v x)
    {k : ℕ} (ys : Fin k → TorusSite N) (z : TorusField N) : 0 ≤ envGrowth r v ys z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hv x) (Real.exp_nonneg _))
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- Paper lines 1437–1448, for the complete even increment. -/
public theorem even_local (hH : ContDiff ℝ ∞ H) (hEven : ∀ z, H (-z) = H z)
    (hAdm : AdmAtField K ε H φ w) (hε : ε ∈ Set.Ioc 0 1) (hw : IsWeight w)
    (hr : 0 < K.ϱ') (hρ : K.ϱ' ≤ K.ϱ) (hΛ : 0 ≤ K.Λ) (hΛ' : 0 ≤ K.Λ') :
    IsLocalFactor (K.ϱ' / 16) 5
      ((K.Λ + K.Λ' * ε ^ 2 + 1) * ordFiveLocalCost K.ϱ') w
      (fun z (_ : Fin 0 → TorusSite N) => evenIncrement H φ z) := by
  let B := K.Λ + K.Λ' * ε ^ 2 + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hw₀ (x : TorusSite N) : 0 ≤ w x := (hw x).1
  have he : ContDiff ℝ ∞ (evenIncrement H φ) :=
    ((((hH.comp (contDiff_const.add contDiff_id)).add
      (hH.comp (contDiff_const.sub contDiff_id))).div_const _).sub contDiff_const).sub
        hH |>.add contDiff_const
  apply ordFive_factor_of_jets he hr hB hw₀
  · intro k hk hk' xs
    unfold derivEntry
    rw [ordFive_even_jet hH φ hk]
    interval_cases k
    · rw [ordFive_base_odd hH hEven (by decide : Odd 1)]
      norm_num
      exact mul_nonneg hB (env_nonneg _ hw₀ _)
    · have hjet : ‖(iteratedFDeriv ℝ 2 H φ - iteratedFDeriv ℝ 2 H 0)
          (fun i => Pi.single (xs i) 1)‖ ≤ K.Λ * env K.ϱ w xs := by
        have hxs : ![xs 0, xs 1] = xs := by funext i; fin_cases i <;> rfl
        simpa only [hessian, Matrix.sub_apply, Matrix.of_apply, derivEntry, hxs, sub_apply,
          Real.norm_eq_abs] using hAdm.1.2 (xs 0) (xs 1)
      have hd : K.Λ * env K.ϱ w xs ≤ B * env K.ϱ' w xs :=
        mul_le_mul (by dsimp [B]; linarith [mul_nonneg hΛ' (sq_nonneg ε)]) (env_anti hρ hw₀ _)
          (env_nonneg _ hw₀ _) hB
      norm_num
      refine le_trans ?_ hd
      simpa only [Real.norm_eq_abs, sub_apply] using hjet
    · rw [ordFive_base_odd hH hEven (by decide : Odd 3)]
      norm_num
      exact mul_nonneg hB (env_nonneg _ hw₀ _)
    · norm_num
      exact (hAdm.2.2.1 xs).trans
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (env_nonneg _ hw₀ _))
  · intro z xs
    apply ((hAdm.2.2.2.2 z xs).2).trans
    apply mul_le_mul_of_nonneg_right _ (growth_nonneg _ hw₀ _ _)
    have hsmall : ε ^ 2 * √ε ≤ 1 :=
      (mul_le_of_le_one_right (sq_nonneg ε) (Real.sqrt_le_one.mpr hε.2)).trans
        (pow_le_one₀ hε.1.le hε.2)
    dsimp [B]
    linarith [mul_nonneg hΛ' (sq_nonneg ε)]

/-- Paper lines 1437–1448, for the complete odd increment. -/
public theorem odd_local (hH : ContDiff ℝ ∞ H) (hAdm : AdmAtField K ε H φ w)
    (hε : ε ∈ Set.Ioc 0 1) (hr : 0 < K.ϱ') :
    IsLocalFactor (K.ϱ' / 16) 5 (ε * ordFiveLocalCost K.ϱ') (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite N) => oddIncrement H φ z) :=
  (ordFive_local_odd hH hAdm hε hr).1

end Phi44.Proofs.Fresh
