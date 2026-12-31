module

public import SigmaModel.Proofs.Drift.FoldedJets.DeterminantRemainder
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Order six of the determinant remainder for a quadratic perturbation,
L1919 and L2225–2228.
-/

public section

namespace SigmaModel.DriftFoldedJets

open Filter Asymptotics
open scoped Matrix Topology

theorem logdet_remainder_order {X : Type} [Fintype X] [DecidableEq X]
    (A B : ℝ → Matrix X X ℝ) (hB : ∀ x y, ContinuousAt (fun t => B t x y) 0)
    (hA : ∀ t, A t = t^2 • B t) :
    (fun t => Real.log (1+A t).det - ((A t).trace - ((A t)^2).trace/2)) =O[𝓝 0]
      (fun t => t^6) := by
  let q (t : ℝ) := ∑ x : X, ∑ y : X, |B t x y|
  have hq : ContinuousAt q 0 := by
    unfold q
    exact tendsto_finsetSum _ (fun x _ => tendsto_finsetSum _ (fun y _ =>
      (hB x y).abs))
  let K := q 0 + 1
  have hK : 0 < K := by
    unfold K q
    have h : 0 ≤ ∑ x : X, ∑ y : X, |B 0 x y| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hnear : ∀ᶠ t in 𝓝 0, q t ≤ K :=
    (hq.eventually_lt_const (by unfold K; linarith)).mono fun _ h => h.le
  have hnear' : ∀ᶠ t : ℝ in 𝓝 0, K*t^2 < 1/2 := by
    have hc : ContinuousAt (fun t : ℝ => K*t^2) 0 := by fun_prop
    exact hc.eventually_lt_const (by norm_num)
  refine IsBigO.of_bound (2 * Fintype.card X * K^3) ?_
  filter_upwards [hnear, hnear'] with t ht ht'
  have hr (x : X) : ∑ y, |A t x y| ≤ K*t^2 := by
    rw [hA]
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
      ← Finset.mul_sum]
    rw [mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    exact (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)).trans ht
  have hb := logdet_quadratic_remainder (A t) (by positivity)
    (show K*t^2 < 1 by linarith) hr
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ t^6 by positivity)]
  refine hb.trans ?_
  have hden : 0 < 1-K*t^2 := by linarith
  rw [div_le_iff₀ hden]
  have hpos : 0 ≤ (Fintype.card X : ℝ)*K^3*t^6 := by positivity
  nlinarith only [mul_nonneg hpos (show 0 ≤ 1-2*(K*t^2) by linarith)]

end SigmaModel.DriftFoldedJets
