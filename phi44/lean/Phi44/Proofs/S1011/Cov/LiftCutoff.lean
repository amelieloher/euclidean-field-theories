module

public import Phi44.Proofs.S1011.Cov.PositionCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds

/-! A smooth lift of the fundamental cube to a compact neighborhood in real
momentum coordinates. It lets the balls at the zeroth scale cross torus
faces as in paper lines 3217–3225. -/

namespace Phi44.Proofs

open Metric Set Finset
open scoped ContDiff

/-- Translates by the three adjacent periods cover the compact lift. -/
@[expose] public def covariance_liftIndex (i : Fin 3) : ℤ := (i.val : ℤ) - 1

@[expose] public noncomputable def covariance_liftStep (i : Fin 3) : ℝ := (covariance_liftIndex i : ℝ) * (2 * Real.pi)

private theorem covariance_liftStep_zero : covariance_liftStep 0 = -(2 * Real.pi) := by norm_num [covariance_liftStep, covariance_liftIndex]
private theorem covariance_liftStep_one : covariance_liftStep 1 = 0 := by norm_num [covariance_liftStep, covariance_liftIndex]
private theorem covariance_liftStep_two : covariance_liftStep 2 = 2 * Real.pi := by norm_num [covariance_liftStep, covariance_liftIndex]

private theorem coordinate_lift :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, Real.pi + 1 / 8 ≤ |t| → χ t = 0) ∧
      (∀ t, |t| ≤ 1 → χ t = 1) ∧
      (∀ t, |t| ≤ Real.pi → ∑ i : Fin 3, χ (t + covariance_liftStep i) = 1) := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨Real.pi, Real.pi + 1 / 8, Real.pi_pos, by linarith⟩
  let α : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let P := 2 * Real.pi
  let A (t : ℝ) := ρ (t - P) + ρ t + ρ (t + P)
  let D (t : ℝ) := A t + α (A t)
  let χ (t : ℝ) := ρ t / D t
  have ha (t : ℝ) : 0 ≤ A t := add_nonneg (add_nonneg ρ.nonneg ρ.nonneg) ρ.nonneg
  have hd (t : ℝ) : 0 < D t := by
    by_cases h : A t = 0
    · have hα : α (A t) = 1 := α.one_of_mem_closedBall (by
        rw [h]; exact mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
      change 0 < A t + α (A t)
      rw [hα, h, zero_add]
      exact zero_lt_one
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (ha t) (Ne.symm h)) α.nonneg
  have hA : ContDiff ℝ ∞ A :=
    ((ρ.contDiff.comp (contDiff_id.sub contDiff_const)).add ρ.contDiff).add
      (ρ.contDiff.comp (contDiff_id.add contDiff_const))
  have hD : ContDiff ℝ ∞ D := hA.add (α.contDiff.comp hA)
  have hz (t : ℝ) (ht : Real.pi + 1 / 8 ≤ |t|) : ρ t = 0 := by
    apply ρ.zero_of_le_dist
    rwa [dist_zero_right, Real.norm_eq_abs]
  have h1 (t : ℝ) (ht : |t| ≤ Real.pi) : ρ t = 1 := by
    apply ρ.one_of_mem_closedBall
    rwa [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hD_eq (t : ℝ) (ht : 1 ≤ A t) : D t = A t := by
    have hh : α (A t) = 0 := α.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (ha t)])
    change A t + α (A t) = _
    rw [hh, add_zero]
  have hbase (t : ℝ) (ht : |t| ≤ Real.pi) : 1 ≤ A t := by
    dsimp only [A]
    rw [h1 t ht]
    linarith only [ρ.nonneg (x := t - P), ρ.nonneg (x := t + P)]
  refine ⟨χ, ρ.contDiff.div hD (fun t => (hd t).ne'), fun t => ⟨div_nonneg ρ.nonneg (hd t).le, ?_⟩,
    ?_, ?_, ?_⟩
  · apply (div_le_one (hd t)).mpr
    change ρ t ≤ ρ (t - P) + ρ t + ρ (t + P) + α (A t)
    linarith only [ρ.nonneg (x := t - P), ρ.nonneg (x := t + P), α.nonneg (x := A t)]
  · intro t ht
    dsimp only [χ]
    rw [hz t ht, zero_div]
  · intro t ht
    have hlo := (abs_le.mp ht).1
    have hhi := (abs_le.mp ht).2
    have hleft : ρ (t - P) = 0 := hz _ (by
      have hh := neg_le_abs (t - P)
      dsimp only [P] at hh
      linarith only [hh, hhi, Real.pi_gt_three])
    have hright : ρ (t + P) = 0 := hz _ (by
      have hh := le_abs_self (t + P)
      dsimp only [P] at hh
      linarith only [hh, hlo, Real.pi_gt_three])
    have hρ : ρ t = 1 := h1 t (ht.trans (by linarith only [Real.pi_gt_three]))
    have hA : A t = 1 := by simp only [A, hleft, hright, hρ, zero_add, add_zero]
    change ρ t / D t = 1
    rw [hD_eq t hA.ge, hA, hρ, div_self one_ne_zero]
  · intro t ht
    simp only [Fin.sum_univ_three, covariance_liftStep_zero, covariance_liftStep_one, covariance_liftStep_two, add_zero]
    rw [← sub_eq_add_neg]
    have hlo := (abs_le.mp ht).1
    have hhi := (abs_le.mp ht).2
    have hχ0 : χ t = ρ t / A t := by dsimp only [χ]; rw [hD_eq t (hbase t ht)]
    have hχp : χ (t + P) = ρ (t + P) / A t := by
      by_cases h : ρ (t + P) = 0
      · simp only [χ, h, zero_div]
      · have ht' : t + P < Real.pi + 1 / 8 := by
          by_contra! hh
          exact h (hz (t + P) (hh.trans (le_abs_self _)))
        have hleft : ρ (t - P) = 0 := hz _ (by
          have hh := neg_le_abs (t - P)
          dsimp only [P] at ht' hh ⊢
          linarith only [hh, ht', Real.pi_gt_three])
        have hright : ρ (t + P + P) = 0 := hz _ (by
          have hh := le_abs_self (t + P + P)
          dsimp only [P] at hh
          linarith only [hh, hlo, Real.pi_gt_three])
        have hh : A (t + P) = A t := by
          simp only [A, add_sub_cancel_right, hleft, hright, zero_add, add_zero]
        dsimp only [χ]
        rw [hD_eq _ (hh.symm ▸ hbase t ht), hh]
    have hχm : χ (t - P) = ρ (t - P) / A t := by
      by_cases h : ρ (t - P) = 0
      · simp only [χ, h, zero_div]
      · have ht' : -(Real.pi + 1 / 8) < t - P := by
          by_contra! hh
          exact h (hz (t - P) (by linarith only [hh, neg_le_abs (t - P)]))
        have hright : ρ (t + P) = 0 := hz _ (by
          have hh := le_abs_self (t + P)
          dsimp only [P] at ht' hh ⊢
          linarith only [hh, ht', Real.pi_gt_three])
        have hleft : ρ (t - P - P) = 0 := hz _ (by
          have hh := neg_le_abs (t - P - P)
          dsimp only [P] at hh
          linarith only [hh, hhi, Real.pi_gt_three])
        have hh : A (t - P) = A t := by
          simp only [A, sub_add_cancel, hleft, hright, zero_add, add_zero]
        dsimp only [χ]
        rw [hD_eq _ (hh.symm ▸ hbase t ht), hh]
    change χ (t - P) + χ t + χ (t + P) = 1
    rw [hχm, hχ0, hχp, ← add_div, ← add_div]
    exact div_self (zero_lt_one.trans_le (hbase t ht)).ne'

/-- The compact smooth lift of the torus has unit periodization. -/
public theorem covariance_lift_cutoff :
    ∃ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ i, Real.pi + 1 / 8 ≤ |p i|) → χ p = 0) ∧
      (∀ p, (∀ i, |p i| ≤ 1) → χ p = 1) ∧
      ∀ p ∈ brillouinZone,
        ∑ k : Fin 4 → Fin 3, χ (fun i => p i + covariance_liftStep (k i)) = 1 := by
  classical
  obtain ⟨χ, hs, hI, hz, h1, hsum⟩ := coordinate_lift
  let ψ (p : Fin 4 → ℝ) := ∏ i, χ (p i)
  have hψ : ContDiff ℝ ∞ ψ := by
    have hc (i : Fin 4) : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ => χ (p i)) :=
      hs.comp ((ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff)
    exact contDiff_prod fun i _ => hc i
  refine ⟨ψ, hψ, fun p => ⟨prod_nonneg fun i _ => (hI (p i)).1,
    prod_le_one₀ (fun i _ => (hI (p i)).1) (fun i _ => (hI (p i)).2)⟩, ?_, ?_, ?_⟩
  · rintro p ⟨i, hi⟩
    exact prod_eq_zero (mem_univ i) (hz (p i) hi)
  · intro p hp
    exact prod_eq_one fun i _ => h1 (p i) (hp i)
  · intro p hp
    change (∑ k : Fin 4 → Fin 3, ∏ i, χ (p i + covariance_liftStep (k i))) = 1
    calc
      _ = ∏ i : Fin 4, ∑ j : Fin 3, χ (p i + covariance_liftStep j) :=
        (Fintype.prod_sum (fun (i : Fin 4) (j : Fin 3) => χ (p i + covariance_liftStep j))).symm
      _ = 1 := prod_eq_one fun i _ => hsum (p i) (abs_le.mpr ⟨hp.1 i, hp.2 i⟩)

end Phi44.Proofs
