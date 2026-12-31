module

public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Proofs.Moves.Flow.BondDistance
public import SigmaModel.Proofs.Moves.Flow.WeightChange

/-! # CompactPowerCertificate
P2:L1645–1648. Control weighted energy changes everywhere by the local certificate.
-/

public section

namespace SigmaModel
open Compact CompactFlow

theorem CompactPowerCertificate.proof : CompactPowerCertificate.Stmt := by
  classical
  intro n R _ _ rate k hr q q' P y hfix hdist hcert x
  let d : Bond R → ℝ := fun e =>
    if e.1 ∈ P ∨ e.tip ∈ P then chord q' e ^ p - chord q e ^ p else 0
  have hd (e : Bond R) : d e = chord q' e ^ p - chord q e ^ p := by
    by_cases he : e.1 ∈ P ∨ e.tip ∈ P
    · simp only [d, ite_eq_left he]
    · obtain ⟨hbase, htip⟩ := not_or.mp he
      simp only [d, ite_eq_right he, chord, hfix e.1 hbase, hfix e.tip htip, sub_self]
  have hv : localPowerVariation q q' P = ∑ e, |d e| := by
    unfold localPowerVariation
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.1 ∈ P ∨ e.tip ∈ P <;> simp [d, he]
  have hc : localPowerChange q q' P = ∑ e, d e := rfl
  rw [decreasesCertificate, hc, hv] at hcert
  let a : ℝ := rate * siteDist x y
  have hterm (e : Bond R) :
      Real.exp (-rate * bondDistance x e) * d e ≤
        Real.exp (-a) * (d e + (Real.exp (rate * k) - 1) * |d e|) := by
    by_cases he : e.1 ∈ P ∨ e.tip ∈ P
    · obtain ⟨_, hb, ht⟩ := hdist e he
      have harg : |a - rate * bondDistance x e| ≤ rate * k := by
        dsimp only [a]
        rw [← mul_sub, abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left (bondDistance_sub_le x y e k hb ht) hr
      calc
        _ = Real.exp (-a) * (Real.exp (a - rate * bondDistance x e) * d e) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_le_add_abs harg (d e))
          (Real.exp_nonneg _)
    · simp [d, he]
  apply sub_nonpos.mp
  calc
    weightedEnergy rate q' x - weightedEnergy rate q x =
        ∑ e, Real.exp (-rate * bondDistance x e) * d e := by
      unfold weightedEnergy
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [hd, mul_sub]
    _ ≤ ∑ e, Real.exp (-a) * (d e + (Real.exp (rate * k) - 1) * |d e|) :=
      Finset.sum_le_sum fun e _ => hterm e
    _ = Real.exp (-a) * ((∑ e, d e) + (Real.exp (rate * k) - 1) * ∑ e, |d e|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hcert

end SigmaModel
