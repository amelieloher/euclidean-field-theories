module

public import Phi44.Proofs.S8b.Shoot.Allowance
public import Phi44.Proofs.S8b.Shoot.Comparison
import Phi44.Proofs.S8b.Shoot.Recurrences
import Phi44.Proofs.S8b.Shoot.StepRatios
import Mathlib.Tactic.Linarith

/-! Running coupling, stiffness and bare-mass derivative estimates along
a trajectory that has satisfied the shooting walls at the earlier levels
(paper lines 2310–2322). -/

namespace Phi44.Proofs

open Finset Filter
open scoped Topology

/-- A small uniform bound on the earlier couplings gives positive
couplings and mass derivatives at the next level. The product ratio
has the slack required by the derivative remainder recursion. -/
public theorem shooting_oneStep_positive {G G' z z' β a D A B g : ℝ}
    (hG : 0 < G) (hz : 0 < z) (_hg : 0 < g) (hGg : G ≤ 2 * g) (hG₁ : G ≤ 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hA : 0 ≤ A) (_ha : 0 ≤ a) (haA : a ≤ A * G)
    (hβ : |β| ≤ B) (hsmall : (B + D * (1 + A)) * (2 * g) ≤ 1 / 8)
    (hG' : |G' - (G - β * G ^ 2)| ≤ D * (G ^ 3 + a * G))
    (hz' : |z' / z - (1 - β * G / 3)| ≤ D * (G ^ 2 + a)) :
    let p := G' / G - 1
    let q := z' / z - 1
    let P := B + D * (1 + A)
    0 < G' ∧ 0 < z' ∧ 3 / 4 * (G * z) ≤ G' * z' ∧
    |p| ≤ 1 / 8 ∧ |q| ≤ 1 / 8 ∧ |p| ≤ P * G ∧ |q| ≤ P * G ∧
    |p + β * G| ≤ D * (G ^ 2 + a) ∧ |q + β * G / 3| ≤ D * (G ^ 2 + a) := by
  intro p q P
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have he (x : ℝ) : x / G - 1 + β * G = (x - (G - β * G ^ 2)) / G := by
    field_simp [hG.ne']
    ring
  have hp₂ : |p + β * G| ≤ D * (G ^ 2 + a) := by
    dsimp only [p]
    rw [he, abs_div, abs_of_pos hG, div_le_iff₀ hG]
    nlinarith only [hG']
  have hq₂ : |q + β * G / 3| ≤ D * (G ^ 2 + a) := by
    simpa only [q, sub_sub_eq_add_sub, show z' / z + β * G / 3 - 1 =
      z' / z - 1 + β * G / 3 by ring] using hz'
  have hsq : G ^ 2 ≤ G := by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hG₁)]
  have hErr : D * (G ^ 2 + a) ≤ D * ((1 + A) * G) := by
    apply mul_le_mul_of_nonneg_left _ hD
    nlinarith only [hsq, haA]
  have hβG : |β * G| ≤ B * G := by
    rw [abs_mul, abs_of_pos hG]
    exact mul_le_mul_of_nonneg_right hβ hG.le
  have hp₁ : |p| ≤ P * G := by
    calc
      _ = |(p + β * G) - β * G| := by rw [add_sub_cancel_right]
      _ ≤ _ := abs_sub ..
      _ ≤ _ := by dsimp [P]; nlinarith only [hp₂, hErr, hβG]
  have hq₁ : |q| ≤ P * G := by
    have hh : |β * G / 3| ≤ B * G := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans hβG
    calc
      _ = |(q + β * G / 3) - β * G / 3| := by rw [add_sub_cancel_right]
      _ ≤ _ := abs_sub ..
      _ ≤ _ := by dsimp [P]; nlinarith only [hq₂, hErr, hh]
  have hsmall' : P * G ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hGg hP).trans hsmall
  have hp := hp₁.trans hsmall'
  have hq := hq₁.trans hsmall'
  have hGlo : (7 / 8 : ℝ) * G ≤ G' := by
    apply (le_div_iff₀ hG).mp
    have hh := (abs_le.mp hp).1
    dsimp [p] at hh
    linarith only [hh]
  have hzlo : (7 / 8 : ℝ) * z ≤ z' := by
    apply (le_div_iff₀ hz).mp
    have hh := (abs_le.mp hq).1
    dsimp [q] at hh
    linarith only [hh]
  have hG'₀ : 0 < G' := (mul_pos (by norm_num) hG).trans_le hGlo
  have hz'₀ : 0 < z' := (mul_pos (by norm_num) hz).trans_le hzlo
  have hprod := mul_le_mul hGlo hzlo (show 0 ≤ (7 / 8 : ℝ) * z by positivity) hG'₀.le
  exact ⟨hG'₀, hz'₀, by nlinarith only [hprod, mul_nonneg hG.le hz.le], hp, hq, hp₁, hq₁, hp₂, hq₂⟩

/-- Sum the inverse and logarithmic errors across the retained
trajectory. No smallness depending on the terminal level enters. -/
public theorem shooting_path_errors {b i j : ℕ} (hb : 1 < b) (hj : j ≤ i + 1)
    {g A c C D B βstar Bsum : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hA : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hG : ℕ → ℝ) (z β : ℕ → ℝ) (hG₀ : 0 < hG 0) (hz₀ : 0 < z 0)
    (hprev : ∀ k < j, c * couplingScale g k ≤ hG k ∧ hG k ≤ C * couplingScale g k ∧
      hG k ≤ 2 * g ∧ hG k ≤ 1 ∧ 0 < z k ∧ |β k| ≤ B)
    (hsmall : (B + D * (1 + A / c)) * (2 * g) ≤ 1 / 8)
    (hcoeff : (∑ k ∈ range j, |β k - βstar|) ≤ Bsum)
    (hstep : ∀ k < j,
      let a := shootAllowance b g A i k
      |hG (k + 1) - (hG k - β k * hG k ^ 2)| ≤ D * (hG k ^ 3 + a * hG k) ∧
      |z (k + 1) / z k - (1 - β k * hG k / 3)| ≤ D * (hG k ^ 2 + a)) :
    let r := ((b : ℝ) ^ 2)⁻¹
    let P := B + D * (1 + A / c)
    0 < hG j ∧ 0 < z j ∧
    |(hG j)⁻¹ - (hG 0)⁻¹ - βstar * j| ≤
      (D + 2 * P ^ 2) * (C * g * j) + D * ((A / c) * (1 - r)⁻¹) + Bsum ∧
    |Real.log (z j / z 0) - 1 / 3 * Real.log (hG j / hG 0)| ≤
      (D + D / 3 + 2 * P ^ 2 + 2 * P ^ 2 / 3) *
        (2 * C ^ 2 * g + A * g * (1 - r)⁻¹) := by
  intro r P
  have ha (k : ℕ) (hk : k < j) : 0 ≤ shootAllowance b g A i k ∧
      shootAllowance b g A i k ≤ (A / c) * hG k := by
    obtain ⟨ha, ha'⟩ := shooting_allowance_bounds hb (by omega : k ≤ i) hg hA
    refine ⟨ha, ha'.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_left (hprev k hk).1 (div_nonneg hA hc.le)
    exact (by field_simp [hc.ne'] : A * couplingScale g k = A / c * (c * couplingScale g k)) ▸ hh
  have hGpos (k : ℕ) (hk : k < j) : 0 < hG k :=
    (mul_pos hc (shooting_couplingScale_pos hg k)).trans_le (hprev k hk).1
  have hrat (k : ℕ) (hk : k < j) := shooting_oneStep_positive (hGpos k hk) (hprev k hk).2.2.2.2.1
    hg (hprev k hk).2.2.1 (hprev k hk).2.2.2.1 hD hB (div_nonneg hA hc.le)
    (ha k hk).1 (ha k hk).2 (hprev k hk).2.2.2.2.2 hsmall (hstep k hk).1 (hstep k hk).2
  have hGpos' (k : ℕ) (hk : k ≤ j) : 0 < hG k := by
    cases k with
    | zero => exact hG₀
    | succ k => exact (hrat k hk).1
  have hzpos (k : ℕ) (hk : k ≤ j) : 0 < z k := by
    cases k with
    | zero => exact hz₀
    | succ k => exact (hrat k hk).2.1
  refine ⟨hGpos' j le_rfl, hzpos j le_rfl, ?_⟩
  let a := shootAllowance b g A i
  let U := D + 2 * P ^ 2
  let V := D + D / 3 + 2 * P ^ 2 + 2 * P ^ 2 / 3
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hrec (k : ℕ) (hk : k < j) :
      |(hG (k + 1))⁻¹ - (hG k)⁻¹ - β k| ≤ U * hG k + D * (a k / hG k) ∧
      |Real.log (z (k + 1) / z k) - 1 / 3 * Real.log (hG (k + 1) / hG k)| ≤
        V * (hG k ^ 2 + a k) := by
    let p := hG (k + 1) / hG k - 1
    let q := z (k + 1) / z k - 1
    obtain ⟨_, _, _, hp, hq, hp₁, hq₁, hp₂, hq₂⟩ := hrat k hk
    have hh := shooting_step_ratios (hGpos k hk) (ha k hk).1
      (hp.trans (by norm_num)) (hq.trans (by norm_num)) hp₁ hq₁ hp₂ hq₂
    have hp' : 1 + p = hG (k + 1) / hG k := by dsimp [p]; ring
    have hq' : 1 + q = z (k + 1) / z k := by dsimp [q]; ring
    change |(hG k * (1 + p))⁻¹ - (hG k)⁻¹ - β k| ≤ U * hG k + D * (a k / hG k) ∧
      |Real.log (1 + q) - Real.log (1 + p) / 3| ≤ V * (hG k ^ 2 + a k) at hh
    rw [hp', hq', show hG k * (hG (k + 1) / hG k) = hG (k + 1) by
      field_simp [(hGpos k hk).ne']] at hh
    convert hh using 2
    ring_nf
  have hgg (k : ℕ) : couplingScale g k ≤ g :=
    (shooting_couplingScale_antitone hg (Nat.zero_le k)).trans_eq (shooting_couplingScale_zero g)
  have hgsum : (∑ k ∈ range j, hG k) ≤ C * g * j := by
    calc
      _ ≤ ∑ _k ∈ range j, C * g := sum_le_sum fun k hk =>
        (hprev k (mem_range.mp hk)).2.1.trans (mul_le_mul_of_nonneg_left (hgg k) hC)
      _ = _ := by simp [mul_comm]
  have hgsq : (∑ k ∈ range j, hG k ^ 2) ≤ 2 * C ^ 2 * g := by
    calc
      _ ≤ ∑ k ∈ range j, C ^ 2 * couplingScale g k ^ 2 :=
        sum_le_sum fun k hk => by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hGpos k (mem_range.mp hk)).le (hprev k (mem_range.mp hk)).2.1 _
      _ ≤ C ^ 2 * (2 * g) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (shooting_couplingScale_sq_sum hg hg₁ j) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨ha₁, ha₂⟩ := shooting_allowance_sums hb hj hg hA hc hG fun k hk => (hprev k hk).1
  constructor
  · have hh := shooting_inverse_sum (G := fun k => (hG k)⁻¹) (β := β) (βstar := βstar)
      (fun k hk => (hrec k hk).1)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
    exact hh.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgsum hU)
      (mul_le_mul_of_nonneg_left ha₂ hD)) hcoeff)
  · have hh := shooting_log_sum hGpos' hzpos (fun k hk => (hrec k hk).2)
    rw [← mul_sum, sum_add_distrib] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hgsq ha₁) hV)

end Phi44.Proofs
