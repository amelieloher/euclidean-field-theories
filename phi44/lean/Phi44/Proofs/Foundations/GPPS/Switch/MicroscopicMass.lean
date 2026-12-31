module

public import Phi44.Proofs.Foundations.GPPS.Switch.LiftOffset
public import Phi44.Proofs.Foundations.GPPS.Switch.Projection
public import Phi44.Proofs.Foundations.GPPS.Lifts.Normalize
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Renormalized tested lift masses

Proposition 3.28 controls the masses with and without bad lifts. In the
two-current tests of Lemma 3.31 a uniform test bound controls the error by
the product of one bad lift mass and an entire lift mass.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

/-- The renormalized weight of one microscopic current at a specified
projected current and offset. -/
@[expose] public noncomputable def scaledLiftWeight {V : Type} {N : ℕ}
    (g lam : ℝ) (U : Finset V) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (O A : Moment V) (n : Current (Option V)) (a : Current (Option (V × Fin N))) : ℝ≥0∞ := by
  classical
  exact normFactor g lam N U A *
    if HasOffsetSources U O A a ∧ ProjectsTo a n then
      bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) a
    else 0

/-- The mass restricted to good lifts, or to their complement. -/
@[expose] public noncomputable def selectedLiftWeight {V : Type} {N : ℕ}
    (g lam : ℝ) (U : Finset V) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (O A : Moment V) (n : Current (Option V)) (good : Bool)
    (a : Current (Option (V × Fin N))) : ℝ≥0∞ := by
  classical
  exact if IsGoodLift a ↔ good = true then scaledLiftWeight g lam U ghost K O A n a else 0

/-- Summing the selected shifted weights gives the lift mass. -/
public theorem tsum_selectedLiftWeight {V : Type} {N : ℕ} (g lam : ℝ) (U : Finset V)
    (ghost : Bool) (K : Edge (Option V) → ℝ≥0) (O A : Moment V)
    (hN : ∀ x ∈ U, O x + A x ≤ N) (n : Current (Option V)) (good : Bool) :
    (∑' a : Current (Option (V × Fin N)), selectedLiftWeight g lam U ghost K O A n good a) =
      liftMass g lam U ghost K A n good N := by
  classical
  have he (a : Current (Option (V × Fin N))) :
      selectedLiftWeight g lam U ghost K O A n good a =
        normFactor g lam N U A *
          if HasOffsetSources U O A a ∧ ProjectsTo a n ∧ (IsGoodLift a ↔ good = true) then
            bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) a else 0 := by
    by_cases h : IsGoodLift a ↔ good = true <;>
      simp [selectedLiftWeight, scaledLiftWeight, h]
  simp only [he, ENNReal.tsum_mul_left]
  exact offset_liftMass g lam U ghost K O A hN n good

/-- The unselected weight is the sum of the two selected weights. -/
public theorem scaledLiftWeight_split {V : Type} {N : ℕ}
    (g lam : ℝ) (U : Finset V) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (O A : Moment V) (n : Current (Option V)) (a : Current (Option (V × Fin N))) :
    scaledLiftWeight g lam U ghost K O A n a =
      selectedLiftWeight g lam U ghost K O A n true a +
      selectedLiftWeight g lam U ghost K O A n false a := by
  classical
  by_cases ha : IsGoodLift a <;> simp [selectedLiftWeight, ha]

/-- At fixed projection, the sum of all shifted lift weights converges to the
macroscopic weight of Proposition 3.28. -/
public theorem scaledLiftWeight_tendsto {V : Type} {g lam : ℝ} (hg : 0 < g)
    (hl : GPPSLiftWeights.Stmt) (U : Finset V) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (O A : Moment V) (n : Current (Option V)) :
    Tendsto (fun N => ∑' a : Current (Option (V × Fin N)), scaledLiftWeight g lam U ghost K O A n a)
      atTop (𝓝 (currentWeight g lam U ghost K A n)) := by
  classical
  have hh := (hl g hg lam V U ghost K A n).2.2.2
  have ht := hh.1.add hh.2
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (∑ x ∈ U, (O x + A x))] with N hN
  have h (x : V) (hx : x ∈ U) : O x + A x ≤ N :=
    (Finset.single_le_sum (f := fun x => O x + A x) (fun _ _ => Nat.zero_le _) hx).trans hN
  simp_rw [scaledLiftWeight_split, ENNReal.tsum_add, tsum_selectedLiftWeight g lam U ghost K O A h]

/-- The total tested mass splits according to the goodness of the two lifts. -/
public theorem tested_pair_split {X : Type}
    (w₁ w₂ g₁ g₂ b₁ b₂ : X → ℝ≥0∞) (h₁ : ∀ a, w₁ a = g₁ a + b₁ a)
    (h₂ : ∀ a, w₂ a = g₂ a + b₂ a) (F : X → X → ℝ≥0∞) :
    (∑' a, ∑' b, w₁ a * w₂ b * F a b) =
      (∑' a, ∑' b, g₁ a * g₂ b * F a b) +
      (∑' a, ∑' b, b₁ a * w₂ b * F a b) +
      (∑' a, ∑' b, g₁ a * b₂ b * F a b) := by
  have he (a b : X) : w₁ a * w₂ b * F a b =
      (g₁ a * g₂ b * F a b + b₁ a * w₂ b * F a b) + g₁ a * b₂ b * F a b := by
    rw [h₁ a, add_mul, add_mul, h₂ b, mul_add, add_mul]
    ac_rfl
  simp only [he, ENNReal.tsum_add]

/-- A tested product mass is dominated by the uniform test bound times the
two marginal masses. -/
public theorem tested_pair_le {X : Type} (w₁ w₂ : X → ℝ≥0∞) (F : X → X → ℝ≥0∞)
    {C : ℝ≥0∞} (hF : ∀ a b, F a b ≤ C) :
    (∑' a, ∑' b, w₁ a * w₂ b * F a b) ≤ (∑' a, w₁ a) * (∑' b, w₂ b) * C := by
  calc
    _ ≤ ∑' a, ∑' b, w₁ a * w₂ b * C :=
      ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum fun b => by gcongr; exact hF a b)
    _ = _ := by simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

end Phi44.Proofs.GPPS.Switch
