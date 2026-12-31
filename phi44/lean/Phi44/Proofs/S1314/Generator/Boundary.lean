module

public import Phi44.Statements.S1314.Generator
public import Phi44.Statements.Foundations.P1b.Walk
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The boundary part of the box approximation, paper lines 4493 and 4497–4499. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.Generator

/-- Extend the restriction to a finite set by zero off the set. -/
@[expose] public def zeroExterior (S : Finset Site) (φ : Field) : Field :=
  (S : Set Site).indicator φ

private theorem exterior_difference (S : Finset Site) (φ : Field) {x : Site}
    (hx : x ∈ S) :
    latticeLaplacian (zeroExterior S φ) x - latticeLaplacian φ x =
      -(∑ i : Fin 4, ((if x + unitVec i ∈ S then 0 else φ (x + unitVec i)) +
        (if x - unitVec i ∈ S then 0 else φ (x - unitVec i)))) := by
  classical
  unfold latticeLaplacian
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zeroExterior, Set.indicator_of_mem (show x ∈ (S : Set Site) from hx)]
  by_cases hp : x + unitVec i ∈ S <;> by_cases hm : x - unitVec i ∈ S
  all_goals simp [Set.indicator, hp, hm]
  ring

/-- In the difference between the box and lattice generators, only missing bonds contribute. -/
public theorem box_generator_difference (g : ℝ) (S : Finset Site) (F : Field → ℝ)
    (φ : Field) :
    (∑ x ∈ S, (spinPartial (fun ψ => spinPartial F x ψ) x φ +
      langevinDrift (criticalMass g) g (zeroExterior S φ) x * spinPartial F x φ)) -
        cylinderGenerator g S F φ =
      -(∑ x ∈ S, (∑ i : Fin 4, ((if x + unitVec i ∈ S then 0 else φ (x + unitVec i)) +
        (if x - unitVec i ∈ S then 0 else φ (x - unitVec i)))) * spinPartial F x φ) := by
  rw [cylinderGenerator, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have he : zeroExterior S φ x = φ x := Set.indicator_of_mem hx _
  unfold langevinDrift
  rw [he, ← neg_mul, ← exterior_difference S φ hx]
  ring

/-- A geometric envelope for the factorial tail in line 4499. -/
public theorem expTail_le_geom {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    expTail t n ≤ Real.exp (16 * t) * (1 / 2 : ℝ) ^ n := by
  let a (k : ℕ) := (16 * t) ^ k / (k.factorial : ℝ)
  have ha : Summable a := Real.summable_pow_div_factorial _
  let b (k : ℕ) := (1 / 2 : ℝ) ^ n * a k
  have hb : Summable b := ha.mul_left _
  have hb0 (k : ℕ) : 0 ≤ b k := by dsimp [b, a]; positivity
  have hle (k : ℕ) :
      (if n ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) ≤ b k := by
    split_ifs with hk
    · have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have he : (8 * t) ^ k / (k.factorial : ℝ) = (1 / 2 : ℝ) ^ k * a k := by
        dsimp [a]
        rw [← mul_div_assoc, ← mul_pow]
        congr 2
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right hpow (by dsimp [a]; positivity)
    · exact hb0 k
  have hsum : Summable (fun k : ℕ => if n ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) :=
    hb.of_nonneg_of_le (fun k => by split_ifs <;> positivity) hle
  unfold expTail
  refine (hsum.tsum_le_tsum hle hb).trans_eq ?_
  rw [show (∑' k, b k) = (1 / 2 : ℝ) ^ n * ∑' k, a k from tsum_mul_left]
  rw [mul_comm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Same-noise box trajectories transmit a single-spin perturbation with a factorial tail. -/
public theorem box_single_spin_comparison (hwalk : WalkBounds.Stmt)
    {m g : ℝ} (hg : 0 ≤ g) (S : Finset Site) (X Y : ℝ → Field)
    (hX : ∀ x, Continuous fun t => X t x) (hY : ∀ x, Continuous fun t => Y t x)
    (hout : ∀ t x, x ∉ S → X t x = 0 ∧ Y t x = 0)
    (hnoise : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t →
      X t x - X 0 x - ∫ s in (0 : ℝ)..t, langevinDrift m g (X s) x =
        Y t x - Y 0 x - ∫ s in (0 : ℝ)..t, langevinDrift m g (Y s) x)
    {y x : Site} (hy : y ∈ S) (hx : x ∈ S)
    (hinit : ∀ z ≠ y, X 0 z = Y 0 z) {t : ℝ} (ht : 0 ≤ t) :
    |X t x - Y t x| ≤ Real.exp (|m| * t) * expTail t (siteDistOne x y) *
      |X 0 y - Y 0 y| := by
  classical
  have hsource (z : Site) (u : ℝ) : comparisonSource S m m X Y u z = 0 := by
    unfold comparisonSource
    simp only [sub_self, abs_zero, zero_mul, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    have hz (v : Site) :
        (if v ∈ S then 0 else |X u v| + |Y u v|) = 0 := by
      by_cases hv : v ∈ S
      · simp only [hv, ite_true]
      · simp only [hv, ite_false, (hout u v hv).1, (hout u v hv).2, abs_zero, add_zero]
    rw [hz, hz, add_zero]
  have h := hwalk.1 m m g hg S X Y hX hY hnoise t ht x hx
  simp only [hsource, intervalIntegral.integral_zero, add_zero] at h
  rw [Finset.sum_eq_single_of_mem y hy] at h
  · rw [mul_assoc]
    exact h
  · intro z _ hzy
    rw [hinit z hzy, sub_self, abs_zero, mul_zero]

end Phi44.Proofs.Generator
