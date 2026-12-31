module

public import YMFlow.M2.Proofs.Halving.Pair
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Misc.Misc12

/-!
# x.halving: Step 1 (10:256-262) at the level `m`

For `|A| ≤ (log β_m)^D` and a link `e₁` put `B = A 1_{Y_m(e₁)}`. Then `‖D³𝓡_m(A)‖_{e₁,0}` is at most the
row norm of `D³𝓡_m(A) - D³𝓡_m(B)` (l.localisation `Local`), the far part of the row of `D³𝓡_m(B)`
(`Far`), and the sum over the pairs `(e₂, e₃)` of links within `(log β_m)⁴` of `e₁` of the largest
coefficient `|D³𝓡_m(B)(e₁,e₂,e₃)[u_a]|` on basis triples.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- `B = A 1_{Y(e₁)}`. -/
@[expose] def cutField (β : ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ) : Field ℤ (Lie N) :=
  (nearLinks β e).indicator A

/-- The finite set of links within `(log β)⁴` of `e`. -/
@[expose] def nearF (β : ℝ) (e : Link ℤ) : Finset (Link ℤ) := Lib.Graphs.nearFin ⌊Real.log β ^ 4⌋₊ e

theorem mem_nearF {β : ℝ} {e f : Link ℤ} (h : f ∈ nearLinks β e) : f ∈ nearF β e := Lib.Graphs.mem_nearFin h

section Step1

variable {β : ℝ} (R : WeaklyLocal N β)

theorem coordDerivMax_le_tau (Y : Field ℤ (Lie N)) (f0 f1 f2 : Link ℤ) :
    coordDerivMax (fun Zs => R.deriv Y ![f0, f1, f2] Zs) ≤ tau R Y f0 f1 f2 := by
  rw [Lib.Gaussian.coordDerivMax_eq]
  refine iSup_le fun as => ?_
  rw [← bas_three]
  exact enorm_deriv_le_tau R Y (bas_norm as 0) (bas_norm as 1) (bas_norm as 2) f0 f1 f2

/-- The row of `D³𝓡(B)` at `e`: near pairs and the far terms. -/
theorem row_near_far (Y : Field ℤ (Lie N)) (e : Link ℤ) {Q : ℝ≥0∞}
    (hQ : ∀ q ∈ nearF β e ×ˢ nearF β e, ∀ as : Fin 3 → LieIdx N,
      ‖R.deriv Y ![e, q.1, q.2] (Lib.Gaussian.bas as)‖ₑ ≤ Q) :
    wlRowNorm R 2 Y e 0 ≤
      ((nearF β e).card : ℝ≥0∞) ^ 2 * Q + termRowSum R (farTerms β e) 2 Y e 2 := by
  set S := nearF β e ×ˢ nearF β e
  rw [← rowWl_eq]
  have hpt : ∀ q : Link ℤ × Link ℤ, coordDerivMax (fun Zs => R.deriv Y ![e, q.1, q.2] Zs) ≤
      (if q ∈ S then Q else 0) + ENNReal.ofReal ((1 + (ldist e q.1 : ℝ)) * (1 + (ldist e q.2 : ℝ))) *
        tauFar R Y e q.1 q.2 := by
    intro q
    by_cases hq : q ∈ S
    · rw [if_pos hq]
      refine le_trans ?_ le_self_add
      rw [Lib.Gaussian.coordDerivMax_eq]
      exact iSup_le fun as => hQ q hq as
    · rw [if_neg hq, zero_add]
      have hor : q.1 ∉ nearLinks β e ∨ q.2 ∉ nearLinks β e := by
        by_contra hc
        push Not at hc
        exact hq (Finset.mem_product.2 ⟨mem_nearF hc.1, mem_nearF hc.2⟩)
      refine (coordDerivMax_le_tau R Y e q.1 q.2).trans ?_
      rw [tau_eq_far R Y hor]
      calc tauFar R Y e q.1 q.2 = 1 * tauFar R Y e q.1 q.2 := (one_mul _).symm
        _ ≤ _ := by gcongr; exact one_le_weight e q.1 q.2
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add]
  gcongr
  · rw [tsum_eq_sum (s := S) fun q hq => if_neg hq, Finset.sum_ite_mem, Finset.inter_self,
      Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, sq]
  · exact rowFar_le R Y e

/-- **Step 1**. -/
theorem step1 (A : Field ℤ (Lie N)) (e : Link ℤ) {Q : ℝ≥0∞}
    (hQ : ∀ q ∈ nearF β e ×ˢ nearF β e, ∀ as : Fin 3 → LieIdx N,
      ‖R.deriv (cutField β A e) ![e, q.1, q.2] (Lib.Gaussian.bas as)‖ₑ ≤ Q) :
    wlRowNorm R 2 A e 0 ≤
      coefRowNorm (l' := 2) (fun es Xs => R.deriv A es Xs - R.deriv (cutField β A e) es Xs) e 1 +
        (((nearF β e).card : ℝ≥0∞) ^ 2 * Q + termRowSum R (farTerms β e) 2 (cutField β A e) e 2) := by
  have h1 : wlRowNorm R 2 A e 0 ≤
      1 * coefRowNorm (l' := 2) (fun es Xs => R.deriv A es Xs - R.deriv (cutField β A e) es Xs) e 0 +
        1 * wlRowNorm R 2 (cutField β A e) e 0 := by
    refine Lib.Gaussian.coefRowNorm_le_add e 0 fun es as => ?_
    simp only [one_mul]
    calc ‖R.deriv A (Fin.cons e es) (Lib.Gaussian.bas as)‖ₑ =
          ‖(R.deriv A (Fin.cons e es) (Lib.Gaussian.bas as) - R.deriv (cutField β A e) (Fin.cons e es) (Lib.Gaussian.bas as)) +
            R.deriv (cutField β A e) (Fin.cons e es) (Lib.Gaussian.bas as)‖ₑ := by rw [sub_add_cancel]
      _ ≤ _ := enorm_add_le _ _
  rw [one_mul, one_mul] at h1
  refine h1.trans (add_le_add (Lib.Misc.coefRowNorm_mono _ e (by norm_num)) (row_near_far R _ e hQ))

end Step1

end YMFlow.M2.Proofs.Halving
