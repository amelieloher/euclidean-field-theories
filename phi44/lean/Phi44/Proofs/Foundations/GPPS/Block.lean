module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Phi44.Proofs.Foundations.GPPS.Block.Histogram
import Phi44.Proofs.Foundations.GPPS.Block.SingleLaw
import Phi44.Proofs.Foundations.GPPS.Block.Spins

/-! # GPPS Lemma 3.26

The binomial histogram gives the Griffiths–Simon limit in Proposition 3.24
for a single block. The repeated-site terms in the spin-sum expansion are
accounted for by the finite recurrence for mixed moments.
-/

open Filter MeasureTheory Phi44.GPPS
open scoped ENNReal Topology

namespace Phi44.Proofs

open GPPS.Block

private theorem numerator_empty (g lam : ℝ) (N q : ℕ) :
    numerator g lam N ∅ q =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) *
        Real.exp (blockExchange g lam N * (2 * (k : ℝ) - N) ^ 2 / 2) *
          (spinScale g N * (2 * (k : ℝ) - N)) ^ q := by
  let f (s : ℝ) := Real.exp (blockExchange g lam N * s ^ 2 / 2) * (spinScale g N * s) ^ q
  have he (a : Fin N → Bool) :
      (spinScale g N * ∑ x, sign (a x)) ^ q *
        Real.exp (blockExchange g lam N * (∑ x, sign (a x)) ^ 2 / 2) =
          f (∑ x, sign (a x)) := by
    exact mul_comm _ _
  simp only [numerator, Finset.prod_empty, one_mul, he]
  rw [sum_spin_sum N f]
  simp only [f, mul_assoc]

private theorem mixedMoment_tendsto (g lam : ℝ) (hg : 0 < g) (p q : ℕ) :
    Tendsto (fun N => mixedMoment g lam N p q) atTop (𝓝 (singleMoment g lam (p + q))) := by
  induction p using Nat.strong_induction_on generalizing q with
  | _ p ih =>
    cases p with
    | zero =>
      rw [Nat.zero_add, singleMoment_ratio g lam hg]
      simpa only [mixedMoment_zero, numerator_empty, pow_zero, mul_one] using
        binomial_moment_tendsto g lam hg q
    | succ p =>
      cases p with
      | zero =>
        have h := ih 0 (by omega) (q + 1)
        simp only [Nat.zero_add] at h
        change Tendsto (fun N => mixedMoment g lam N 1 q) atTop (𝓝 (singleMoment g lam (1 + q)))
        rw [Nat.add_comm 1 q]
        apply h.congr'
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
        exact (mixedMoment_one g lam N q hN).symm
      | succ j =>
        have h₁ := ih (j + 1) (by omega) (q + 1)
        have h₂ := ih j (by omega) q
        have hsize : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (hsize.const_div_atTop ((j + 1 : ℕ) : ℝ))
        simp only [sub_zero] at hd
        have hzero := (tendsto_collision_scale g).const_mul ((j + 1 : ℕ) : ℝ)
        simp only [mul_zero] at hzero
        have h := (h₁.sub (hzero.mul h₂)).div hd one_ne_zero
        simp only [zero_mul, sub_zero, div_one] at h
        rw [show j + 1 + (q + 1) = j + 2 + q by omega] at h
        apply h.congr'
        filter_upwards [eventually_gt_atTop (j + 1)] with N hN
        have hcoef : (1 - ((j + 1 : ℕ) : ℝ) / N) ≠ 0 := by
          apply (sub_pos.mpr _).ne'
          exact (div_lt_one (by exact_mod_cast (show 0 < N by omega))).mpr (by exact_mod_cast hN)
        change (_ - _ * _) / (1 - ((j + 1 : ℕ) : ℝ) / N) = _
        rw [← mixedMoment_step g lam N j q hN, mul_div_cancel_left₀ _ hcoef]

private theorem mixedMoment_tendsto_special (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    Tendsto (fun N => mixedMoment g lam N p 0) atTop (𝓝 (singleMoment g lam p)) := by
  by_cases hp : p = 0
  · subst p
    have hprob := (singleLaw_integrable g lam hg 0).1
    rw [singleMoment, show (∫ s : ℝ, s ^ 0 ∂singleLaw g lam) = 1 by simp]
    apply tendsto_const_nhds.congr
    intro N
    rw [mixedMoment_zero, div_self]
    unfold numerator
    simp only [Finset.prod_empty, one_mul, pow_zero, mul_one]
    exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩).ne'
  · by_cases ho : Odd p
    · have hzero : (fun N => mixedMoment g lam N p 0) =ᶠ[atTop] (fun _ => 0) :=
        (eventually_ge_atTop p).mono fun N hN => mixedMoment_odd_zero g lam N p ho hN
      have h := tendsto_const_nhds.congr' hzero.symm
      have he := tendsto_nhds_unique (mixedMoment_tendsto g lam hg p 0) h
      rw [Nat.add_zero] at he
      rw [he]
      exact h
    · simpa only [Nat.add_zero] using mixedMoment_tendsto g lam hg p 0

/-- GPPS Lemma 3.26 for the complete block at zero field. -/
public theorem gppsBlockMoments_of : Phi44.GPPSBlockMoments.Stmt := by
  intro g hg lam p
  have hpos := eventually_blockExchange_pos g lam hg
  have hp := eventually_ge_atTop p
  obtain ⟨hlaw, hint⟩ := singleLaw_integrable g lam hg p
  refine ⟨hlaw, hint, ?_, ?_⟩
  · filter_upwards [hpos, hp] with N hN hpN
    exact ⟨hpN, hN, blockMass_empty_pos g lam N, blockMass_lt_top g lam N ∅,
      blockMass_lt_top g lam N (blockMarks N 0 p)⟩
  · apply (mixedMoment_tendsto_special g lam hg p).congr'
    exact hpos.mono fun N hN => mixedMoment_current g lam N p hN

end Phi44.Proofs
