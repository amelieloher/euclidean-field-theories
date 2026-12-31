module

public import Phi44Eps.Statements.S6.SignStatements
public import Phi44Eps.Proofs.S6.Removal.FreePairs
import Phi44Eps.Proofs.S6.Lower.Symmetry
import Phi44Eps.Proofs.S6.TwoCurrents.Outside
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Proof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The clusters that meet a set (paper, Step 1 of the proof of Lemma 6.3, lines 1404–1417)

For `a ≥ 0` with support in `𝒯` let `I_w` be the sum of `a(v)` over the sites `v` in the cluster of `w` in the sum of two independent currents without sources. The first
two moments of `I_w` are bounded by Lemma 6.4. Since `I_w = 0` unless the cluster meets `𝒯`, `2κI_w ≤ κ²I_w² + 1{hit}` for every `κ`; the best `κ` gives the
Cauchy–Schwarz inequality of the paper.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.SetRemoval

open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

omit [DecidableEq V] in
theorem signTwoPoint_symm (J : Matrix V V ℝ) (u v : V) : signTwoPoint J u v = signTwoPoint J v u := by
  simp only [signTwoPoint, ferroTwoPoint, mul_comm]

/-- The law of the cluster of `w`: a bracket of a function of the cluster is a finite sum. -/
private theorem exists_cluster_law (hJ : IsFerromagnetic J) (w : V) : ∃ m : Finset V → ℝ, (∀ U, 0 ≤ m U) ∧
    ∀ H : Finset V → ℝ, currentBracket J w w (fun k k' => H ((k + k').cluster w)) = ∑ U, H U * m U := by
  classical
  have hs (H : Finset V → ℝ) := ((twoCurrents V J hJ).2 w w).1 (fun k k' => H ((k + k').cluster w)) (bounded_of_finite H fun k k' : Current V => (k + k').cluster w)
  refine ⟨fun U => currentBracket J w w fun k k' => if (k + k').cluster w = U then 1 else 0, fun U => ?_, fun H => ?_⟩
  · refine mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun p => ?_)
    have h₁ := weight_nonneg hJ p.1
    have h₂ := weight_nonneg hJ p.2
    unfold bracketTerm
    split_ifs <;> positivity
  · simp only [currentBracket, mul_left_comm (H _), ← mul_sum, ← tsum_mul_left (a := H _)]
    rw [← Summable.tsum_finsetSum fun U _ => (hs fun U' => if U' = U then 1 else 0).mul_left (H U)]
    refine congrArg _ (tsum_congr fun p => ?_)
    rw [sum_eq_single ((p.1 + p.2).cluster w) (fun U _ hU => ?_) fun h => absurd (mem_univ _) h]
    · unfold bracketTerm
      split_ifs <;> simp_all [mul_comm]
    · unfold bracketTerm
      simp [hU.symm]

/-- One site `w`: twice the first moment is at most the second moment plus the probability to hit `T`. -/
private theorem moments_le_hit (hJ : IsFerromagnetic J) (T : Finset V) {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) (haT : ∀ v, v ∉ T → a v = 0) (κ : ℝ) (w : V) :
    2 * κ * ∑ v, a v * signTwoPoint J w v ^ 2 ≤
      κ ^ 2 * (∑ v, ∑ v', a v * a v' * (signTwoPoint J v v' * (2 * (signTwoPoint J w v * signTwoPoint J w v')))) +
        (currentPartition J ^ 2)⁻¹ * freePairs J J fun m => ¬ Disjoint (m.cluster w) T := by
  classical
  obtain ⟨m, hm, hH⟩ := exists_cluster_law hJ w
  have h₀ := (twoCurrents V J hJ).2 w w
  have h₁ (v : V) : ∑ U, (if v ∈ U then 1 else 0) * m U = signTwoPoint J w v ^ 2 := by
    rw [← hH fun U => if v ∈ U then 1 else 0, sq]
    nth_rewrite 2 [signTwoPoint_symm]
    convert (h₀.2.2 v v).1
  have h₂ (v v' : V) : ∑ U, (if v ∈ U ∧ v' ∈ U then 1 else 0) * m U ≤ signTwoPoint J v v' * (2 * (signTwoPoint J w v * signTwoPoint J w v')) := by
    rw [← hH fun U => if v ∈ U ∧ v' ∈ U then 1 else 0]
    have h := (h₀.2.2 v v').2.2
    rw [signTwoPoint_symm J v' w, signTwoPoint_symm J v w, mul_comm (signTwoPoint J w v'), ← two_mul] at h
    convert h
  have h₃ : ∑ U, (if ¬ Disjoint U T then 1 else 0) * m U = (currentPartition J ^ 2)⁻¹ * freePairs J J fun m => ¬ Disjoint (m.cluster w) T := by
    rw [← hH fun U => if ¬ Disjoint U T then 1 else 0, ← bracket_hit]
  let I (U : Finset V) : ℝ := ∑ v, a v * if v ∈ U then 1 else 0
  have hI (U : Finset V) : 2 * κ * I U ≤ κ ^ 2 * I U ^ 2 + if ¬ Disjoint U T then 1 else 0 := by
    by_cases hd : Disjoint U T
    · have h0 : I U = 0 := by
        refine sum_eq_zero fun v _ => ?_
        by_cases hv : v ∈ U
        · rw [haT v (disjoint_left.1 hd hv), zero_mul]
        · rw [ite_eq_right hv, mul_zero]
      simp [h0, hd]
    · rw [ite_eq_left hd]
      nlinarith only [sq_nonneg (κ * I U - 1)]
  have e₁ : ∑ U, I U * m U = ∑ v, a v * signTwoPoint J w v ^ 2 := by
    simp only [I, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← h₁ v, mul_sum]
    exact sum_congr rfl fun U _ => mul_assoc _ _ _
  have e₂ : ∑ U, I U ^ 2 * m U = ∑ v, ∑ v', a v * a v' * ∑ U, (if v ∈ U ∧ v' ∈ U then 1 else 0) * m U := by
    simp only [I, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v' _ => sum_congr rfl fun U _ => ?_
    by_cases h : v ∈ U <;> by_cases h' : v' ∈ U <;> simp [h, h', mul_comm (a v)]
  have hsum := sum_le_sum fun U (_ : U ∈ univ) => mul_le_mul_of_nonneg_right (hI U) (hm U)
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at hsum
  rw [e₁, e₂, h₃] at hsum
  rw [mul_assoc]
  refine hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)) _)
  exact sum_le_sum fun v _ => sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left (h₂ v v') (mul_nonneg (ha v) (ha v'))

/-- The bound of the quotient in (e.bubble.predict) by the clusters that meet `T` (lines 1408–1417). -/
theorem predictorQuotient_le_hit (hJ : IsFerromagnetic J) (hT : HasTransitiveSymmetry J) (T : Finset V) (hG : ∀ v w, 0 ≤ signTwoPoint J v w)
    (hG1 : ∀ v, signTwoPoint J v v = 1) {a : V → ℝ} (ha : a ∈ predictorSet T) (u : V) :
    predictorQuotient J a ≤ 2 * (∑ v, signTwoPoint J u v) ^ 2 / (∑ v, signTwoPoint J u v ^ 2) *
      ∑ w, (currentPartition J ^ 2)⁻¹ * freePairs J J fun m => ¬ Disjoint (m.cluster w) T := by
  obtain ⟨ha0, hane, haT⟩ := ha
  set χ := ∑ v, signTwoPoint J u v with hχ
  set B := ∑ v, signTwoPoint J u v ^ 2 with hB
  set s := ∑ v, a v with hs
  set D := ∑ v, ∑ w, a v * signTwoPoint J v w * a w with hD
  have hχ' (w : V) : ∑ v, signTwoPoint J v w = χ := by
    rw [hχ, ← SignsLower.sum_signTwoPoint_eq hT (fun x => x) u w]
    exact sum_congr rfl fun v _ => signTwoPoint_symm J v w
  have hB' (w : V) : ∑ v, signTwoPoint J v w ^ 2 = B := by
    rw [hB, ← SignsLower.sum_signTwoPoint_eq hT (fun x => x ^ 2) u w]
    exact sum_congr rfl fun v _ => by rw [signTwoPoint_symm J v w]
  have hBpos : 0 < B := by
    refine lt_of_lt_of_le one_pos ?_
    have := single_le_sum (f := fun v => signTwoPoint J u v ^ 2) (fun v _ => sq_nonneg _) (mem_univ u)
    simpa only [hG1, one_pow] using this
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.1 hane
  have hDpos : 0 < D := by
    have hnn (v w : V) : 0 ≤ a v * signTwoPoint J v w * a w := mul_nonneg (mul_nonneg (ha0 v) (hG v w)) (ha0 w)
    have h1 := single_le_sum (f := fun w => a v₀ * signTwoPoint J v₀ w * a w) (fun w _ => hnn v₀ w) (mem_univ v₀)
    have h2 := single_le_sum (f := fun v => ∑ w, a v * signTwoPoint J v w * a w) (fun v _ => sum_nonneg fun w _ => hnn v w) (mem_univ v₀)
    have h3 : 0 < a v₀ * signTwoPoint J v₀ v₀ * a v₀ := by
      rw [hG1, mul_one]
      exact mul_self_pos.2 hv₀
    exact h3.trans_le (h1.trans h2)
  have hN : ∑ v, ∑ w, signTwoPoint J v w * a w = χ * s := by
    rw [sum_comm, hs, mul_sum]
    exact sum_congr rfl fun w _ => by rw [← sum_mul, hχ']
  set R := ∑ w, (currentPartition J ^ 2)⁻¹ * freePairs J J fun m => ¬ Disjoint (m.cluster w) T with hR
  have main (κ : ℝ) : 2 * κ * (B * s) ≤ κ ^ 2 * (2 * B * D) + R := by
    have h := sum_le_sum fun w (_ : w ∈ univ) => moments_le_hit hJ T ha0 haT κ w
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm] at h
    have e₁ : ∑ v, ∑ w, a v * signTwoPoint J w v ^ 2 = B * s := by
      rw [hs, mul_sum]
      exact sum_congr rfl fun v _ => by rw [← mul_sum, hB', mul_comm]
    have e₂ : ∑ w, ∑ v, ∑ v', a v * a v' * (signTwoPoint J v v' * (2 * (signTwoPoint J w v * signTwoPoint J w v'))) ≤ 2 * B * D := by
      rw [sum_comm, hD, mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun v' _ => ?_
      have hle : ∑ w, 2 * (signTwoPoint J w v * signTwoPoint J w v') ≤ 2 * B := by
        rw [two_mul B]
        nth_rewrite 1 [← hB' v]
        rw [← hB' v', ← sum_add_distrib]
        exact sum_le_sum fun w _ => by linarith only [two_mul_le_add_sq (signTwoPoint J w v) (signTwoPoint J w v')]
      rw [← mul_sum, ← mul_sum]
      have h0 : 0 ≤ a v * a v' * signTwoPoint J v v' := mul_nonneg (mul_nonneg (ha0 v) (ha0 v')) (hG v v')
      calc _ = a v * a v' * signTwoPoint J v v' * ∑ w, 2 * (signTwoPoint J w v * signTwoPoint J w v') := by ring
        _ ≤ a v * a v' * signTwoPoint J v v' * (2 * B) := mul_le_mul_of_nonneg_left hle h0
        _ = _ := by ring
    rw [e₁] at h
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left e₂ (sq_nonneg κ)) _)
  have hopt : B * s ^ 2 / (2 * D) ≤ R := by
    have h := main (s / (2 * D))
    have e : 2 * (s / (2 * D)) * (B * s) - (s / (2 * D)) ^ 2 * (2 * B * D) = B * s ^ 2 / (2 * D) := by
      field_simp
      ring
    linarith only [h, e]
  have hc : 0 ≤ 2 * χ ^ 2 / B := by positivity
  rw [predictorQuotient, hN]
  calc (χ * s) ^ 2 / D = 2 * χ ^ 2 / B * (B * s ^ 2 / (2 * D)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hopt hc

end Phi44Eps.Proofs.SetRemoval
