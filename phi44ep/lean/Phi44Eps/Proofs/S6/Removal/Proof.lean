module

public import Phi44Eps.Statements.S6.SignStatements
import Phi44Eps.Proofs.Foundations.OneSite.Decoupled
import Phi44Eps.Proofs.S6.Removal.Halves
import Phi44Eps.Proofs.S6.Removal.Hit
import Phi44Eps.Proofs.S6.Removal.Maximum
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Mathlib.Algebra.Order.Chebyshev

/-!
# Removing a set, and hitting a cluster (paper, Lemma 6.6, line 1366, and Steps 1 and 2 of the proof of Lemma 6.3, lines 1404–1430)

* `removalOfSet`: if `a` is the function of `exists_predictor`, then `∑ G - 2N + D ≤ ∑ G^𝒯` with `N = ∑ G(v,w)a(w)` and `D = ∑ a(v)G(v,w)a(w)`, and `2N - D ≤ N²/D`.
* `clusterHit`: each quotient is bounded by `(2χ²/B) ∑ ρ` (`predictorQuotient_le_hit`), and `ρ ≤ 2ρ'` (`hit_le_two_mul_hit`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open _root_.Phi44Eps.Proofs.SetRemoval

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- Without couplings that meet `T`, the spins outside `T` have the two-point function `G^T`. -/
private theorem signTwoPoint_isolatedMatrix (J : Matrix V V ℝ) (T : Finset V) {v w : V} (hv : v ∉ T) (hw : w ∉ T) :
    signTwoPoint (isolatedMatrix J T) v w = signTwoPointOff J T v w := by
  have hv' := mem_compl.2 hv
  have hw' := mem_compl.2 hw
  have h := (ferroLawDecoupled V (fun x => x ∈ Tᶜ) ⊤ 1 (isolatedMatrix J T) 0 ENNReal.zero_lt_top fun x y hx hy => by
    have hy' : y ∈ T := by simpa using hy
    have hne : x ≠ y := fun h => mem_compl.1 hx (h ▸ hy')
    exact ⟨ite_eq_left ⟨hne, .inr hy'⟩, ite_eq_left ⟨hne.symm, .inl hy'⟩⟩).1
  have hsub : (isolatedMatrix J T).submatrix Subtype.val Subtype.val = fun a b : {x // x ∈ Tᶜ} => J a b := by
    funext a b
    exact ite_eq_right fun h => h.2.elim (mem_compl.1 a.2) (mem_compl.1 b.2)
  have hoff : signTwoPointOff J T v w = signTwoPoint (fun a b : {x // x ∈ Tᶜ} => J a b) ⟨v, hv'⟩ ⟨w, hw'⟩ := dite_eq_left ⟨hv', hw'⟩
  have hi : Subtype.fintype (fun x => x ∈ Tᶜ) = Finset.Subtype.fintype Tᶜ := Subsingleton.elim _ _
  rw [hsub, hi] at h
  rw [hoff]
  change _ = ∫ φ : {x // x ∈ Tᶜ} → ℝ, φ ⟨v, hv'⟩ * φ ⟨w, hw'⟩ ∂ferroLaw ⊤ 1 (fun a b : {x // x ∈ Tᶜ} => J a b) fun _ => 0
  have hm : Measurable fun (φ : V → ℝ) (x : {x // x ∈ Tᶜ}) => φ x := by fun_prop
  refine Eq.trans ?_ (congrArg (fun μ => ∫ φ : {x // x ∈ Tᶜ} → ℝ, φ ⟨v, hv'⟩ * φ ⟨w, hw'⟩ ∂μ) h)
  rw [integral_map hm.aemeasurable (by fun_prop)]
  rfl

private theorem loss_isolatedMatrix (J : Matrix V V ℝ) (T : Finset V) :
    predictLoss (isolatedMatrix J T) (fun v => if v ∈ T then 1 else 0) = ∑ v, ∑ w, signTwoPointOff J T v w := by
  rw [predictLoss_eq]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases hv : v ∈ T
  · have : signTwoPointOff J T v w = 0 := dite_eq_right fun h => mem_compl.1 h.1 hv
    rw [ite_eq_left hv, sub_self, zero_mul, zero_mul, this]
  by_cases hw : w ∈ T
  · have : signTwoPointOff J T v w = 0 := dite_eq_right fun h => mem_compl.1 h.2 hw
    rw [ite_eq_left hw, sub_self, mul_zero, zero_mul, this]
  · rw [ite_eq_right hv, ite_eq_right hw, sub_zero, one_mul, one_mul, signTwoPoint_isolatedMatrix J T hv hw]

private theorem denominator_ge (hJ : IsFerromagnetic J) {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) :
    ∑ v, a v ^ 2 ≤ ∑ v, ∑ w, a v * signTwoPoint J v w * a w := by
  refine sum_le_sum fun v _ => ?_
  have h := single_le_sum (f := fun w => a v * signTwoPoint J v w * a w)
    (fun w _ => mul_nonneg (mul_nonneg (ha v) (signTwoPoint_nonneg hJ v w)) (ha w)) (mem_univ v)
  simpa only [signTwoPoint_self, mul_one, sq] using h

omit [DecidableEq V] in
private theorem sum_sq_pos {a : V → ℝ} (ha : a ≠ 0) : 0 < ∑ v, a v ^ 2 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 ha
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨v, mem_univ v, sq_pos_of_ne_zero hv⟩

/-- The quotients are at most `|𝒱|³`: `N ≤ |𝒱| ∑ a` and `(∑ a)² ≤ |𝒱| ∑ a² ≤ |𝒱| D`. -/
private theorem predictorQuotient_le (hJ : IsFerromagnetic J) {T : Finset V} {a : V → ℝ} (ha : a ∈ predictorSet T) :
    predictorQuotient J a ≤ (Fintype.card V : ℝ) ^ 3 := by
  have hD := denominator_ge hJ ha.1
  have hpos := (sum_sq_pos ha.2.1).trans_le hD
  have hN : ∑ v, ∑ w, signTwoPoint J v w * a w ≤ Fintype.card V * ∑ w, a w := by
    calc ∑ v, ∑ w, signTwoPoint J v w * a w ≤ ∑ _v : V, ∑ w, a w :=
          sum_le_sum fun v _ => sum_le_sum fun w _ => mul_le_of_le_one_left (ha.1 w) (signTwoPoint_le_one J v w)
      _ = _ := by simp
  have hN0 : 0 ≤ ∑ v, ∑ w, signTwoPoint J v w * a w := sum_nonneg fun v _ => sum_nonneg fun w _ => mul_nonneg (signTwoPoint_nonneg hJ v w) (ha.1 w)
  have hcs : (∑ w, a w) ^ 2 ≤ Fintype.card V * ∑ w, a w ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := a)
  rw [predictorQuotient, div_le_iff₀ hpos]
  calc _ ≤ (Fintype.card V * ∑ w, a w) ^ 2 := pow_le_pow_left₀ hN0 hN 2
    _ = (Fintype.card V : ℝ) ^ 2 * (∑ w, a w) ^ 2 := mul_pow _ _ _
    _ ≤ (Fintype.card V : ℝ) ^ 2 * (Fintype.card V * ∑ v, ∑ w, a v * signTwoPoint J v w * a w) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))) (sq_nonneg _)
    _ = _ := by ring

/-- **Lemma 6.6, Removal of a set** (`l.bubble.predict`, line 1366). -/
theorem removalOfSet : Phi44Eps.RemovalOfSet.Stmt := by
  intro V _ _ J hJ T hT
  obtain ⟨t, ht⟩ := hT
  have hbdd : BddAbove (predictorQuotient J '' predictorSet T) := ⟨(Fintype.card V : ℝ) ^ 3, by
    rintro _ ⟨a, ha, rfl⟩
    exact predictorQuotient_le hJ ha⟩
  have hsingle : Pi.single t 1 ∈ predictorSet T := by
    refine ⟨fun v => ?_, fun h => ?_, fun v hv => Pi.single_eq_of_ne (fun h => hv (by rwa [h])) 1⟩
    · by_cases h : v = t
      · subst h; simp
      · simp [h]
    · simpa using congrFun h t
  refine ⟨⟨_, _, hsingle, rfl⟩, hbdd, ?_⟩
  obtain ⟨a, h0, h1, hle⟩ := exists_predictor hJ T
  rw [loss_isolatedMatrix, predictLoss_eq] at hle
  set N := ∑ v, ∑ w, signTwoPoint J v w * a w with hN
  set D := ∑ v, ∑ w, a v * signTwoPoint J v w * a w with hD
  have hN' : ∑ v, ∑ w, a v * signTwoPoint J v w = N := by
    rw [hN, sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [signTwoPoint_symm J w v, mul_comm]
  have e : ∑ v, ∑ w, (1 - a v) * (1 - a w) * signTwoPoint J v w = ∑ v, ∑ w, signTwoPoint J v w - 2 * N + D := by
    have : ∑ v, ∑ w, (1 - a v) * (1 - a w) * signTwoPoint J v w =
        ∑ v, ∑ w, signTwoPoint J v w - ∑ v, ∑ w, a v * signTwoPoint J v w - N + D := by
      simp only [hN, hD, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    rw [this, hN']
    ring
  rw [e] at hle
  simp only [sum_sub_distrib]
  by_cases ha : a = 0
  · have hN0 : N = 0 := by simp [hN, ha]
    have hD0 : D = 0 := by simp [hD, ha]
    have hs : 0 ≤ predictorQuotient J (Pi.single t 1) :=
      div_nonneg (sq_nonneg _) (le_trans (sum_nonneg fun _ _ => sq_nonneg _) (denominator_ge hJ hsingle.1))
    have := hs.trans (le_csSup hbdd ⟨_, hsingle, rfl⟩)
    linarith
  · have hDpos : 0 < D := (sum_sq_pos ha).trans_le (denominator_ge hJ h0)
    have hq : 2 * N - D ≤ N ^ 2 / D := by
      rw [le_div_iff₀ hDpos]
      linarith [sq_nonneg (N - D)]
    have := hq.trans (le_csSup hbdd ⟨a, ⟨h0, ha, h1⟩, rfl⟩)
    linarith

/-- (e.bubble.hit) with (e.bubble.halves), lines 1406 and 1422. -/
theorem clusterHit : Phi44Eps.ClusterHit.Stmt := by
  intro V _ _ J hJ hS T hT
  have hF := cutMatrix_isFerromagnetic hJ T
  refine ⟨⟨TwoCurrents.currentPartition_pos hF.1, fun w => summable_hitTerm hJ T w⟩, fun u => ?_⟩
  obtain ⟨hne, _, hle⟩ := removalOfSet V J hJ T hT
  refine hle.trans (csSup_le hne ?_)
  rintro _ ⟨a, ha, rfl⟩
  refine (predictorQuotient_le_hit hJ hS T (signTwoPoint_nonneg hJ) (signTwoPoint_self J) ha u).trans ?_
  have hc : 0 ≤ 2 * (∑ v, signTwoPoint J u v) ^ 2 / ∑ v, signTwoPoint J u v ^ 2 :=
    div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => hit_le_two_mul_hit hJ T w) hc).trans (le_of_eq ?_)
  rw [← mul_sum]
  ring

end Phi44Eps.Proofs
