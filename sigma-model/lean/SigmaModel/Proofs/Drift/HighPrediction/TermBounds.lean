module

public import SigmaModel.Proofs.Drift.HighPrediction.AnchorSum
public import SigmaModel.Proofs.Drift.HighPrediction.WeightBound
public import SigmaModel.Proofs.Drift.HighPrediction.WardBound

/-!
# Summed prediction terms for `DriftHighPrediction`

L2364–L2373. The term containing only differences keeps all its inverse
powers of the side. In each remaining term, the constant slot is summed
using the Ward identity before estimating the absolute values.
-/

public section

namespace SigmaModel.DriftHighPrediction

private theorem multiply_entry_bound {p t U V D q E : ℝ}
    (hp : |p| ≤ U * Real.exp (q / 2 * D) * E)
    (ht : |t| ≤ V * Real.exp (-q * D)) (hU : 0 ≤ U) (hE : 0 ≤ E) :
    |p * t| ≤ U * V * Real.exp (-(q / 2) * D) * E := by
  rw [abs_mul]
  refine (mul_le_mul hp ht (abs_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = U * V * (Real.exp (q / 2 * D) * Real.exp (-q * D)) * E := by ring
    _ = _ := by rw [← Real.exp_add, show q / 2 * D + -q * D = -(q / 2) * D by ring]

theorem expanded_top_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (P : Periods X) (Q : Periods Y)
    (hP : P.IsCoarse (ordinaryGrid φ L) Q)
    {p : X → Y → ℝ} {h a C : ℝ} (hh : 0 < h) (ha : 0 < a) (hC : 0 < C)
    (hr : RowEstimate P.dist Q.dist (P.blockOf (ordinaryGrid φ L) Q) p h a C L)
    {k : ℕ} (hk : k ≤ 6) (I : Fin (k + 1) → Y) (S : Finset (Fin k))
    {N : ℝ} (hN : 0 ≤ N) (t : (Fin (k + 1) → X) → ℝ)
    (ht : ∀ J, |t J| ≤ N * Real.exp (-h * tupleDiameter P.dist J)) :
    Summable (fun J => |expandedWeight p I S J * t J|) ∧
      |∑' J, expandedWeight p I S J * t J| ≤
        C ^ (k + 1) * (∏ i, differenceFactor (L : ℝ) S i) * N *
          ((L : ℝ) ^ 2 * latticeExpSum (a / 2)) * latticeExpSum (h / 12) ^ k *
            Real.exp (-(a / 4) * tupleDiameter Q.dist I) := by
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => X)
  let U := C ^ (k + 1) * ∏ i, differenceFactor (L : ℝ) S i
  let f (J : X × (Fin k → X)) := expandedWeight p I S (e J) * t (e J)
  have hL₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hU : 0 ≤ U := mul_nonneg (pow_nonneg hC.le _) (Finset.prod_nonneg fun i _ =>
    differenceFactor_nonneg hL₀ S i)
  have h (J : X × (Fin k → X)) :
      |f J| ≤ U * N * Real.exp (-(h / 2) * tupleDiameter P.dist (Fin.cons J.1 J.2)) *
        ∏ i, Real.exp (-a * Q.dist (P.blockOf (ordinaryGrid φ L) Q J.1) (I i)) := by
    let D := tupleDiameter P.dist (e J)
    have hdain (i : Fin (k + 1)) : P.dist (e J 0) (e J i) ≤ D :=
      dist_le_tupleDiameter (e J) 0 i
    have hD := (dist_nonneg P (e J 0) (e J 0)).trans (hdain 0)
    have hw := expandedWeight_bound hr hC.le hL₀ hh.le hD hk I S (e J) hdain
    exact multiply_entry_bound hw (ht (e J)) hU (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  obtain ⟨hs, hb⟩ := anchored_bound hL P Q hP hk I 0 ha hh (mul_nonneg hU hN) f h
  refine ⟨e.summable_iff.mp hs, ?_⟩
  rw [← e.tsum_eq]
  exact hb

theorem expanded_ward_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (P : Periods X) (Q : Periods Y)
    (hP : P.IsCoarse (ordinaryGrid φ L) Q)
    {p : X → Y → ℝ} {h a C : ℝ} (hh : 0 < h) (ha : 0 < a) (hC : 0 < C)
    (hr : RowEstimate P.dist Q.dist (P.blockOf (ordinaryGrid φ L) Q) p h a C L)
    {k : ℕ} (hk : k + 1 ≤ 6) (I : Fin (k + 2) → Y) (S : Finset (Fin (k + 1)))
    (j : Fin (k + 1)) {R : ℝ} (hR : 0 ≤ R) (t : (Fin (k + 1) → X) → ℝ)
    (ht : ∀ J, |t J| ≤ R * Real.exp (-h * tupleDiameter P.dist J)) :
    |∑' J : Fin (k + 1) → X, expandedWeight p I S (reinsertSlot j (J j) J) * t J| ≤
        C ^ (k + 2) * R * ((L : ℝ) ^ 2 * latticeExpSum (a / 2)) *
          latticeExpSum (h / 12) ^ k * Real.exp (-(a / 4) * tupleDiameter Q.dist I) := by
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => X)
  let f (J : X × (Fin k → X)) :=
    expandedWeight p I S (reinsertSlot j (e J j) (e J)) * t (e J)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h (J : X × (Fin k → X)) :
      |f J| ≤ C ^ (k + 2) * R * Real.exp (-(h / 2) * tupleDiameter P.dist (Fin.cons J.1 J.2)) *
        ∏ i, Real.exp (-a * Q.dist (P.blockOf (ordinaryGrid φ L) Q J.1) (I i)) := by
    let J' := reinsertSlot j (e J j) (e J)
    let D := tupleDiameter P.dist (e J)
    have hD := (dist_nonneg P (e J 0) (e J 0)).trans (dist_le_tupleDiameter (e J) 0 0)
    have hzero : J' 0 = e J 0 := reinsertSlot_anchor j _ _
    have hdist (i : Fin (k + 2)) : P.dist (J' 0) (J' i) ≤ D := by
      obtain ⟨b, hb⟩ := reinsertSlot_mem_range j (e J) i
      rw [hzero, show J' i = e J b from hb]
      exact dist_le_tupleDiameter (e J) 0 b
    have hw := expandedWeight_bound hr hC.le hL₀ hh.le hD hk I S J' hdist
    rw [hzero] at hw
    have hw' := hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hC.le _) (differenceFactor_prod_le hL₁ S))
      (Real.exp_nonneg _)) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
    exact multiply_entry_bound hw' (ht (e J)) (pow_nonneg hC.le _)
      (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  obtain ⟨_, hb⟩ := anchored_bound hL P Q hP (Nat.le_of_succ_le hk) I 0 ha hh
    (mul_nonneg (pow_nonneg hC.le _) hR) f h
  rw [← e.tsum_eq]
  exact hb

end SigmaModel.DriftHighPrediction
