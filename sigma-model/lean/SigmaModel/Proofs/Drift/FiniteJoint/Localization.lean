module

public import SigmaModel.Statements.Drift.FiniteParts
public import SigmaModel.Proofs.Drift.FiniteJoint.SpinWeight
import SigmaModel.Proofs.Drift.FiniteJoint.Coercivity
import SigmaModel.Proofs.Drift.TorusIntegrals.Coercivity
public import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff

/-! # Joint localization for DriftFiniteJointLaplace, L2199 and L2217 -/

public section

namespace SigmaModel.DriftFiniteJoint

open DriftTorus MeasureTheory
open scoped Matrix

noncomputable section

theorem jointMean_close {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (q : X → Amb n) (e : Amb n) (r : ℝ) (hq : ∀ x, ‖q x - e‖ ≤ r) (y : Y) :
    ‖jointMean Q q y - e‖ ≤ r := by
  have he : jointMean Q q y - e = ∑ x, Q y x • (q x - e) := by
    simp only [jointMean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hQ, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, Q y x * r := by
      exact Finset.sum_le_sum fun x _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hQ₀ y x)]
        exact mul_le_mul_of_nonneg_left (hq x) (hQ₀ y x)
    _ = r := by rw [← Finset.sum_mul, hQ, one_mul]

theorem jointMean_norm_ge {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (q : Config (X ⊕ Y) n) (j : Y)
    (hq : pinnedSq (.inr j) (fun x => (q x : Amb n)) ≤ 1 / 16) (y : Y) :
    3 / 4 ≤ ‖jointMean Q (fun x => (q (.inl x) : Amb n)) y‖ := by
  have hdist (x : X) : ‖(q (.inl x) : Amb n) - (q (.inr j) : Amb n)‖ ≤ 1 / 4 := by
    let a := ‖(q (.inl x) : Amb n) - (q (.inr j) : Amb n)‖
    have he : a ^ 2 ≤ 1 / 16 := (chord_sq_le_pinned (Sum.inr j : X ⊕ Y)
      (fun x => (q x : Amb n)) (.inl x)).trans hq
    have ha : 0 ≤ a := norm_nonneg _
    change a ≤ 1/4
    nlinarith only [he, ha]
  have h := jointMean_close Q hQ hQ₀ (fun x => (q (.inl x) : Amb n))
    (q (.inr j) : Amb n) (1/4) hdist y
  have he := abs_norm_sub_norm_le (jointMean Q (fun x => (q (.inl x) : Amb n)) y)
    (q (.inr j) : Amb n)
  have hnorm : ‖(q (.inr j) : Amb n)‖ = 1 := by simp
  rw [hnorm] at he
  linarith [(abs_le.mp (he.trans h)).1]

theorem joint_pinned_bound {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : X) (j : Y) (q : Config (X ⊕ Y) n) :
    let D := pinnedSq i (fun x => (q (.inl x) : Amb n))
    let R := jointDiscrepancy Q i (fun x => (q (.inl x) : Amb n)) (fun y => (q (.inr y) : Amb n))
    pinnedSq (.inr j) (fun x => (q x : Amb n)) ≤
      32 * (Fintype.card X + Fintype.card Y : ℝ) * (D + 2*R) := by
  intro D R
  let u : Config X n := fun x => q (.inl x)
  let v : Config Y n := fun y => q (.inr y)
  by_cases hm : ∀ y, jointMean Q (fun x => (u x : Amb n)) y ≠ 0
  · have h := joint_chord_bound Q hQ hQ₀ u v i j hm
    dsimp only [pinnedSq] at h ⊢
    rw [Fintype.sum_sum_type]
    have hR : 2 * R = ∑ y, ‖(v y : Amb n) -
        ‖jointMean Q (fun x => (u x : Amb n)) y‖⁻¹ •
          jointMean Q (fun x => (u x : Amb n)) y‖ ^ 2 := by
      unfold R jointDiscrepancy
      simp only [jointDirection, hm, ite_false, u, v]
      ring
    rw [hR]
    exact h
  · push Not at hm
    obtain ⟨y, hy⟩ := hm
    have h := mean_close_to_pin (Q y) (hQ y) (hQ₀ y) u i
    change ‖jointMean Q (fun x => (u x : Amb n)) y - (u i : Amb n)‖ ≤ √D at h
    rw [hy, zero_sub, norm_neg, show ‖(u i : Amb n)‖ = 1 by simp] at h
    have hD₀ : 0 ≤ D := pinnedSq_nonneg i (fun x => (u x : Amb n))
    have hD : 1 ≤ D := by nlinarith only [Real.sq_sqrt hD₀, Real.sqrt_nonneg D, h]
    have hR : 0 ≤ R := jointDiscrepancy_nonneg _ _ _ _
    have hpoint (x : X ⊕ Y) : ‖(q x : Amb n) - (q (.inr j) : Amb n)‖ ^ 2 ≤ 4 := by
      have hh := norm_sub_le (q x : Amb n) (q (.inr j) : Amb n)
      simp at hh
      nlinarith [norm_nonneg ((q x : Amb n) - (q (.inr j) : Amb n))]
    calc
      _ ≤ ∑ _ : X ⊕ Y, (4 : ℝ) := Finset.sum_le_sum fun x _ => hpoint x
      _ = 4 * (Fintype.card X + Fintype.card Y : ℝ) := by
        simp [Fintype.card_sum, Nat.cast_add, mul_comm]
      _ ≤ _ := by nlinarith only [mul_nonneg (by positivity :
          0 ≤ (Fintype.card X + Fintype.card Y : ℝ)) (show 0 ≤ D + 2*R - 1 by linarith)]

theorem joint_energy_coercivity {s : ℕ} [NeZero s] {Y : Type} [Fintype Y] {n : ℕ}
    (κ : Lattice → ℝ) (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (Q : Matrix Y (Site s s) ℝ)
    (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : Site s s) (j : Y)
    {χ : Config (Site s s) n → ℝ}
    (hχ : IsDriftCutoff (driftFormalEnergy (Periods.square s s) Finset.univ κ a) χ) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧
      ∀ t, 0 < t → t < τ → ∀ q : Config (Site s s ⊕ Y) n,
        χ (fun x => q (.inl x)) ≠ 0 →
        c * pinnedSq (.inr j) (fun x => (q x : Amb n)) ≤
          driftFormalEnergy (Periods.square s s) Finset.univ κ a (fun x => q (.inl x)) t +
          jointDiscrepancy Q i (fun x => (q (.inl x) : Amb n)) (fun y => (q (.inr y) : Amb n)) := by
  obtain ⟨c₀, hc₀, hU⟩ := cutoff_pinned_energy hχ i
  obtain ⟨B, hB, htB⟩ := energy_time_bound κ a ha i (n := n)
  let N : ℝ := Fintype.card (Site s s) + Fintype.card Y
  have hN : 0 < N := by
    have : 0 < Fintype.card (Site s s) := Fintype.card_pos
    positivity
  let c := min (c₀/2) (1/2) / (32*N)
  have hc : 0 < c := div_pos (lt_min (half_pos hc₀) (by norm_num)) (by positivity)
  let τ := min 1 (c₀ / (2 * (B+1)))
  have hτ : 0 < τ := lt_min one_pos (div_pos hc₀ (by positivity))
  refine ⟨c, τ, hc, hτ, fun t ht htt q hq => ?_⟩
  let u : Config (Site s s) n := fun x => q (.inl x)
  let D := pinnedSq i (fun x => (u x : Amb n))
  let R := jointDiscrepancy Q i (fun x => (q (.inl x) : Amb n)) (fun y => (q (.inr y) : Amb n))
  let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
  have hD : 0 ≤ D := pinnedSq_nonneg i (fun x => (u x : Amb n))
  have hR : 0 ≤ R := jointDiscrepancy_nonneg _ _ _ _
  have ht₁ : t ≤ 1 := htt.le.trans (min_le_left _ _)
  have htime := htB u t ⟨ht.le, ht₁⟩
  have hcoef : t*B ≤ c₀/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (B+1))).mp
      (htt.le.trans (min_le_right _ _))
    nlinarith only [h, ht.le]
  have he : (c₀/2) * D ≤ U u t := by
    have h₀ : c₀ * D ≤ U u 0 := hU u hq
    have h₁ : -(B*t*D) ≤ U u t - U u 0 := (abs_le.mp htime).1
    nlinarith only [h₀, h₁, mul_le_mul_of_nonneg_right hcoef hD]
  have hco : min (c₀/2) (1/2) * (D+2*R) ≤ U u t + R := by
    rw [mul_add]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hD).trans he
    · have h := mul_le_mul_of_nonneg_right (min_le_right (c₀/2) (1/2))
        (show 0 ≤ 2*R by positivity)
      linarith
  have h := joint_pinned_bound Q hQ hQ₀ i j q
  change c * pinnedSq (.inr j) (fun x => (q x : Amb n)) ≤ U u t + R
  refine (mul_le_mul_of_nonneg_left h hc.le).trans ?_
  convert hco using 1
  dsimp [c, N]
  field_simp
  ring

end

end SigmaModel.DriftFiniteJoint
