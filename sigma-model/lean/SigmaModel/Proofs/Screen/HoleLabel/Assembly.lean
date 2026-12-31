module

public import SigmaModel.Proofs.Screen.HoleLabel.Pieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the source estimates for ScreenHoleLabelEnergy

L5877–L5880 and L5886. The retained sets and the slow sites partition the
source. Weighted Cauchy–Schwarz and the geometric scale sums combine their
integrated energies.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenHoleLabelEnergy

open Bg FormCalc

variable {t w n : ℕ}

theorem partition_source (X U : Finset (Site t w)) (R : ℕ → Finset (Site t w)) (j : ℕ)
    (hR : ∀ i l, i ≠ l → Disjoint (R i) (R l))
    (hU : ∀ x ∈ X, x ∈ U ↔ ¬ ∃ i ≤ j, x ∈ R i) :
    ∀ x : X, x ∈ (Finset.univ : Finset X) ↔
      ∃! i, i ∈ Finset.range (j + 2) ∧ x ∈ source X (if i ≤ j then R i else U) := by
  classical
  intro x
  simp only [Finset.mem_univ, true_iff, source_mem, Finset.mem_range]
  by_cases hx : ∃ i ≤ j, x.val ∈ R i
  · obtain ⟨i, hi, hxi⟩ := hx
    refine ⟨i, ⟨by omega, by simp [hi, hxi]⟩, ?_⟩
    intro l hl
    by_cases hlj : l ≤ j
    · by_contra hne
      exact Finset.disjoint_left.mp (hR l i hne) (by simpa only [ite_eq_left hlj] using hl.2) hxi
    · have hxu : x.val ∈ U := by simpa only [ite_eq_right hlj] using hl.2
      exact ((hU x x.property).mp hxu ⟨i, hi, hxi⟩).elim
  · have hxu := (hU x x.property).mpr hx
    refine ⟨j + 1, ⟨by omega, by simpa using hxu⟩, ?_⟩
    intro l hl
    by_cases hlj : l ≤ j
    · exact (hx ⟨l, hlj, by simpa only [ite_eq_left hlj] using hl.2⟩).elim
    · omega

private theorem sum_levels {L J j : ℕ} (hL : 2 ≤ L) (hj : j ≤ J) (u v z r : ℝ)
    (hu : 0 ≤ u) (_hv : 0 ≤ v) (hz : 0 ≤ z) (_hr : 0 ≤ r)
    (hjr : (L : ℝ) ^ j ≤ r) (hJr : (L : ℝ) ^ J ≤ r)
    (A : ℕ → ℝ) (hA₀ : ∀ i, 0 ≤ A i)
    (hA : ∀ i < j, A i ≤ u * screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i)
    (hTop : A j ≤ v * r ^ 2) (hSlow : A (j + 1) ≤ z * ((L : ℝ) ^ J) ^ 2) :
    let a := fun i => if i < j then (3 / 4 : ℝ) ^ (j - i) else 1
    let b := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
    ((∑ i ∈ Finset.range (j + 2), a i) * ∑ i ∈ Finset.range (j + 2), (a i)⁻¹ * A i) ≤
      6 * (u * 6 * (1 + 4 * Real.log L) * b * r + (v + z) * r ^ 2) := by
  intro a b
  have ha (i) : 0 < a i := by unfold a; split <;> positivity
  have h1 (i : ℕ) (hi : i ∈ Finset.range j) : a i = (3 / 4 : ℝ) ^ (j - i) :=
    ite_eq_left (Finset.mem_range.mp hi)
  have h2 : a j = 1 := ite_eq_right (lt_irrefl _)
  have h3 : a (j + 1) = 1 := ite_eq_right (by omega)
  have hc : ∑ i ∈ Finset.range (j + 2), a i ≤ 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h2, h3, Finset.sum_congr rfl h1]
    linarith [lower_weights j]
  have hd : ∑ i ∈ Finset.range j, (a i)⁻¹ * A i ≤
      u * 6 * (1 + 4 * Real.log L) * b * r := by
    calc
      _ ≤ ∑ i ∈ Finset.range j, (a i)⁻¹ *
          (u * screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hA i (Finset.mem_range.mp hi))
          (inv_nonneg.mpr (ha i).le)
      _ = u * ∑ i ∈ Finset.range j,
          (screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i) / (3 / 4 : ℝ) ^ (j - i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [h1 i hi]; ring
      _ ≤ u * (6 * (1 + 4 * Real.log L) * b * (L : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (lower_ratios hL hj) hu
      _ = u * 6 * (1 + 4 * Real.log L) * b * (L : ℝ) ^ j := by ring
      _ ≤ _ := by
        have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
        have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL'
        have hb : 0 ≤ b := (zero_le_one.trans (log_pos ..))
        exact mul_le_mul_of_nonneg_left hjr (by positivity)
  have hz' : A (j + 1) ≤ z * r ^ 2 := hSlow.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJr _) hz)
  have hsum : ∑ i ∈ Finset.range (j + 2), (a i)⁻¹ * A i ≤
      u * 6 * (1 + 4 * Real.log L) * b * r + (v + z) * r ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h2, h3, inv_one, one_mul, one_mul]
    linarith
  exact (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
    mul_nonneg (inv_nonneg.mpr (ha i).le) (hA₀ i))).trans
    (mul_le_mul_of_nonneg_left hsum (by norm_num))

/-- Apply the weighted sum estimate after integrating over the exterior. -/
theorem assemble_integral {β M : ℝ} (hn : 0 < n) (hM : 0 ≤ M)
    (hFibre : FibreLabelsMeasurable.Stmt)
    {L J j : ℕ} (hL : 2 ≤ L) (hj : j ≤ J) (u v z r : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hjr : (L : ℝ) ^ j ≤ r) (hJr : (L : ℝ) ^ J ≤ r)
    (X S : Finset (Site t w)) (R : ℕ → Finset (Site t w))
    (hR : ∀ i l, i ≠ l → Disjoint (R i) (R l))
    (hS : ∀ x ∈ X, x ∈ S ↔ ¬ ∃ i ≤ j, x ∈ R i)
    (s : Site t w → ℝ) (D : Finset X) (A : Fin n × Fin n)
    (W : Config (Site t w) n → ℝ) (hW : Measurable W) (hWM : ∀ q, W q ≤ M)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (H : ℕ → ℝ)
    (hH : ∀ i, H i = ∫ η, screenLabelEnergy β (fun x : X => s x)
      (screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
        (source X (if i ≤ j then R i else S)) (planeGen A.1 A.2)) D ∂μ)
    (hLow : ∀ i < j, H i ≤ u * screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i)
    (hTop : H j ≤ v * r ^ 2) (hSlow : H (j + 1) ≤ z * ((L : ℝ) ^ J) ^ 2) :
    let F := fun η => screenLabelEnergy β (fun x : X => s x)
      (screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
        Finset.univ (planeGen A.1 A.2)) D
    Integrable F μ ∧ (∫ η, F η ∂μ) ≤
      6 * (u * 6 * (1 + 4 * Real.log L) * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) * r +
        (v + z) * r ^ 2) := by
  classical
  intro F
  let V (i : ℕ) (η : Config (Site t w) n) := screenRotation (screenWeightedLaw β X η W)
    β (fun x : X => s x) (source X (if i ≤ j then R i else S)) (planeGen A.1 A.2)
  let E (i : ℕ) (η : Config (Site t w) n) := screenLabelEnergy β (fun x : X => s x) (V i η) D
  let a := fun i => if i < j then (3 / 4 : ℝ) ^ (j - i) else 1
  let I := Finset.range (j + 2)
  have hi := (fibre_integrable (β := β) hFibre hn X W hW hWM hM (fun x : X => s x) D Finset.univ
    _ (plane_skew A) μ).1
  have hej (i : ℕ) : Integrable (E i) μ :=
    (fibre_integrable (β := β) hFibre hn X W hW hWM hM (fun x : X => s x) D
      (source X (if i ≤ j then R i else S)) _ (plane_skew A) μ).1
  have hpoint (η : Config (Site t w) n) :
      F η ≤ (∑ i ∈ I, a i) * ∑ i ∈ I, (a i)⁻¹ * E i η := by
    let : IsFiniteMeasure (screenWeightedLaw β X η W) := weighted_finite hn X η W hWM
    have he := rotation_partition (ν := screenWeightedLaw β X η W) β (fun x : X => s x)
      (planeGen A.1 A.2) I (fun i => source X (if i ≤ j then R i else S)) Finset.univ
      (partition_source X S R j hR hS) (fun _ _ => Finset.subset_univ _)
    unfold F
    rw [he]
    exact energy_sum_le β (fun x : X => s x) D I a (fun i _ => by unfold a; split <;> positivity)
      (fun i => V i η)
  refine ⟨hi, (integral_mono hi ((integrable_finsetSum I
    (fun i _ => (hej i).const_mul _)).const_mul _) hpoint).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum I (fun i _ => (hej i).const_mul _)]
  simp only [E, V, integral_const_mul]
  simp_rw [← hH]
  exact sum_levels hL hj u v z r hu hv hz hr hjr hJr H
    (fun i => by rw [hH]; exact integral_nonneg fun _ => energy_nonneg ..) hLow hTop hSlow

end SigmaModel.ScreenHoleLabelEnergy
