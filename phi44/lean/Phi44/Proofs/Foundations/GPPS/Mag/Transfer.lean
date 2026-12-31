module

public import Phi44.Proofs.Foundations.GPPS.Mag.Gap
public import Phi44.Proofs.Foundations.GPPS.Mag.Cutoff
import Phi44.Proofs.Foundations.GPPS.Mag.TanglingShift
import Phi44.Proofs.Foundations.GPPS.Limit.FiniteJoint

/-! # Summing the source replacement over finite current atoms -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSLimit

private theorem atom_push {g lam : ℝ} {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {U S : Finset Site} (hSU : S ⊆ U) {A : Moment Site} {L : ℕ}
    {K : Edge (Option Site) → ℝ≥0} {n m d : Current (Option Site)}
    {κ : ℝ≥0} (hκ : ∀ s t : ℕ, Even s → Even t → s + t ≤ L → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p)
    (hoff : ∀ z ∉ S, A z = 0 ∧ ∀ v, d s(some z, v) = 0)
    (hn : currentWeight g lam U true K A n ≠ 0)
    (hn' : currentWeight g lam U true K 0 (n + d) ≠ 0)
    (hm : currentWeight g lam U false K 0 m ≠ 0)
    (hcounts : ∀ x ∈ S, (portList U (n + d) 0 x).length + (portList U m 0 x).length ≤ L)
    {E : Set (TangledPair Site)}
    (htest : ∀ τ : LocalTanglings U n m A 0, ∀ υ : LocalTanglings U (n + d) m 0 0,
      tanglingWeight ρ U n m A 0 τ ≠ 0 →
      badPairing U A (labelTanglings U n m A 0 τ) ≠ 0 →
      (∀ x ∉ S, (labelTanglings U n m A 0 τ).2 x = (labelTanglings U (n + d) m 0 0 υ).2 x) →
      labelTanglings U (n + d) m 0 0 υ ∈ E) :
    (κ : ℝ≥0∞) ^ S.card * (∑' τ : LocalTanglings U n m A 0, tanglingWeight ρ U n m A 0 τ *
      badPairing U A (labelTanglings U n m A 0 τ)) ≤
      ∑' τ : LocalTanglings U (n + d) m 0 0, tanglingWeight ρ U (n + d) m 0 0 τ *
        @ite ℝ≥0∞ (labelTanglings U (n + d) m 0 0 τ ∈ E) (Classical.propDecidable _) 1 0 := by
  classical
  let F q := badPairing U A q
  let H (q : TangledPair Site) : ℝ≥0∞ := if q ∈ E then 1 else 0
  -- Zero-weight source tanglings impose no condition on the destination.
  let F'' (q : TangledPair Site) : ℝ≥0∞ :=
    if ∃ τ : LocalTanglings U n m A 0, labelTanglings U n m A 0 τ = q ∧
        tanglingWeight ρ U n m A 0 τ ≠ 0 then F q else 0
  have hterm (τ : LocalTanglings U n m A 0) :
      tanglingWeight ρ U n m A 0 τ * F'' (labelTanglings U n m A 0 τ) =
        tanglingWeight ρ U n m A 0 τ * F (labelTanglings U n m A 0 τ) := by
    by_cases hτ : tanglingWeight ρ U n m A 0 τ = 0
    · simp [hτ]
    · exact congrArg (fun z => tanglingWeight ρ U n m A 0 τ * z)
        (ite_eq_left ⟨τ, rfl, hτ⟩)
  have hcomp (τ : LocalTanglings U n m A 0) (υ : LocalTanglings U (n + d) m 0 0)
      (he : ∀ x ∉ S, (labelTanglings U n m A 0 τ).2 x =
        (labelTanglings U (n + d) m 0 0 υ).2 x) :
      F'' (labelTanglings U n m A 0 τ) ≤ H (labelTanglings U (n + d) m 0 0 υ) := by
    unfold F''
    split
    · rename_i h
      obtain ⟨τ', he', hτ'⟩ := h
      by_cases hf : F (labelTanglings U n m A 0 τ) = 0
      · simp [hf]
      · have hh := htest τ' υ hτ' (by rwa [he']) (fun x hx => by rw [he']; exact he x hx)
        rw [show H (labelTanglings U (n + d) m 0 0 υ) = 1 from ite_eq_left hh]
        unfold F badPairing
        split <;> simp
    · exact zero_le
  have h := tangling_shift_lower hρ hκ hSU hn hn' hm hoff hcounts F'' H hcomp
  simpa only [hterm] using h

private theorem mul_transfer (a k w v t : ℝ≥0∞) :
    (a * k) * (w * v * t) = (a * w) * v * (k * t) := by
  ac_rfl

/-- The current and block comparison carries the truncated source mass
into an ordinary event with the same finite-volume normalization. -/
public theorem transfer_cutoff_sum {g lam : ℝ} {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (r : ℕ) {S : Finset Site} (hSU : S ⊆ box r) {A : Moment Site} {M L : ℕ}
    (d : Current (Option Site)) {κ : ℝ≥0} {a : ℝ≥0∞} (ha : a ≠ 0)
    (hκ : ∀ s t : ℕ, Even s → Even t → s + t ≤ L → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p)
    (hoff : ∀ z ∉ S, A z = 0 ∧ ∀ v, d s(some z, v) = 0)
    {E : Set (TangledPair Site)} (hE : MeasurableSet E)
    (hStep :
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      ∀ n m : Current (Option Site), combinedDegree S n m ≤ M →
        currentWeight g lam U true K A n ≠ 0 → currentWeight g lam U false K 0 m ≠ 0 →
        (a * currentWeight g lam U true K A n ≤ currentWeight g lam U true K 0 (n + d)) ∧
        (∀ x ∈ S, (portList U (n + d) 0 x).length + (portList U m 0 x).length ≤ L) ∧
        ∀ τ : LocalTanglings U n m A 0, ∀ υ : LocalTanglings U (n + d) m 0 0,
          tanglingWeight ρ U n m A 0 τ ≠ 0 →
          badPairing U A (labelTanglings U n m A 0 τ) ≠ 0 →
          (∀ x ∉ S, (labelTanglings U n m A 0 τ).2 x = (labelTanglings U (n + d) m 0 0 υ).2 x) →
          labelTanglings U (n + d) m 0 0 υ ∈ E) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    (a * (κ : ℝ≥0∞) ^ S.card) * (cutoffSum g lam ρ U S K A M / mixedNormalizer g lam r) ≤
      mixedLaw g lam ρ r E := by
  classical
  intro U K
  let F q := badPairing U A q
  let H (q : TangledPair Site) : ℝ≥0∞ := if q ∈ E then 1 else 0
  let w := currentWeight g lam U true K A
  let w' := currentWeight g lam U true K 0
  let v := currentWeight g lam U false K 0
  let T (n m : Current (Option Site)) := ∑' τ : LocalTanglings U n m A 0,
    tanglingWeight ρ U n m A 0 τ * (if combinedDegree S n m ≤ M then F (labelTanglings U n m A 0 τ) else 0)
  let T' (n m : Current (Option Site)) := ∑' τ : LocalTanglings U n m 0 0,
    tanglingWeight ρ U n m 0 0 τ * H (labelTanglings U n m 0 0 τ)
  have he : mixedLaw g lam ρ r E =
      (∑' n, ∑' m, w' n * v m * T' n m) / mixedNormalizer g lam r := by
    rw [mixed_law_apply_atoms r hE, div_eq_mul_inv, mul_comm]
    unfold mixedNormalizer
    congr 1
    refine tsum_congr fun n => tsum_congr fun m => ?_
    dsimp only [T']
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    by_cases h : labelTanglings U n m 0 0 τ ∈ E <;> simp [H, h, U, K, w', v]
  rw [he, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  change (a * (κ : ℝ≥0∞) ^ S.card) * (∑' n, ∑' m, w n * v m * T n m) ≤ _
  simp only [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum fun m =>
    show (a * (κ : ℝ≥0∞) ^ S.card) * (w n * v m * T n m) ≤
          w' (n + d) * v m * T' (n + d) m from ?_)).trans ?_
  · by_cases hn : w n = 0
    · simp [hn]
    by_cases hm : v m = 0
    · simp [hm]
    by_cases hM : combinedDegree S n m ≤ M
    · obtain ⟨hb, hcounts, htest⟩ := hStep n m hM hn hm
      have hn' : w' (n + d) ≠ 0 := (bot_lt_iff_ne_bot.mpr (mul_ne_zero ha hn)).trans_le hb |>.ne'
      have ht' : (κ : ℝ≥0∞) ^ S.card * T n m ≤ T' (n + d) m := by
        simpa only [T, T', F, H, hM, ite_true] using
          atom_push hρ hSU hκ hoff hn hn' hm hcounts htest
      calc
        _ = (a * w n) * v m * ((κ : ℝ≥0∞) ^ S.card * T n m) := mul_transfer ..
        _ ≤ _ := mul_le_mul' (mul_le_mul_left hb _) ht'
    · simp [T, hM]
  · exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n => n + d)
      (fun _ _ h => add_right_cancel h) (fun n => ∑' m, w' n * v m * T' n m)

end Phi44.Proofs.GPPSMag
