module

public import Phi44.Proofs.P1.Grad.Integration
public import Phi44.Defs.P1b.Gradient
import Mathlib.MeasureTheory.Function.L2Space

/-! Local moments of the infinite-volume quartic force. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Grad

/-- All powers of one spin are square integrable in the local-moment limit. -/
public theorem spin_power_memLp {g mass : ℝ} {μ : Measure Field}
    (hμ : IsFreeState g mass μ) (x : Site) (n : ℕ) :
    MemLp (fun φ => φ x ^ n) 2 μ := by
  let S : Finset Site := {x}
  let i : S := ⟨x, Finset.mem_singleton_self x⟩
  let f : (S → ℝ) → ℝ := fun z => z i ^ (2 * n)
  have hc : Continuous f := (continuous_apply i).pow _
  have hb : PolyBounded f := by
    refine ⟨1, 2 * n, fun z => ?_⟩
    rw [one_mul]
    change |z i ^ (2 * n)| ≤ (1 + ∑ j, |z j|) ^ (2 * n)
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun j : S => |z j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hi := (hμ.2 S f hc hb).1
  apply (memLp_two_iff_integrable_sq ((measurable_pi_apply x).pow_const n).aestronglyMeasurable).2
  convert hi using 1
  funext φ
  change (φ x ^ n) ^ 2 = φ x ^ (2 * n)
  rw [← pow_mul, Nat.mul_comm]

/-- The singleton force is a continuous local polynomial. -/
public theorem singletonForce_continuous (g mass h : ℝ) (x : Site) :
    Continuous (singletonForce g mass h x) := by
  have he (y : Site) : Continuous (fun φ : Field => φ y) := continuous_apply y
  have hL : Continuous (fun φ => latticeLaplacian φ x) :=
    continuous_finsetSum _ fun k _ => ((he _).add (he _)).sub ((he x).const_mul _)
  have H := fun φ => singletonForce_eq g mass h x φ
  rw [funext H]
  exact ((hL.neg.add ((he x).const_mul mass)).add (((he x).pow 3).const_mul g)).sub continuous_const

/-- In particular the force is square integrable for the critical free state. -/
public theorem singletonForce_memLp {g mass : ℝ} {μ : Measure Field}
    (hμ : IsFreeState g mass μ) (h : ℝ) (x : Site) :
    MemLp (singletonForce g mass h x) 2 μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hspin (y : Site) : MemLp (fun φ : Field => φ y) 2 μ := by
    simpa only [pow_one] using spin_power_memLp hμ y 1
  have hL : MemLp (fun φ => latticeLaplacian φ x) 2 μ := by
    unfold latticeLaplacian
    refine memLp_finsetSum _ fun k _ => ?_
    exact ((hspin _).add (hspin _)).sub ((hspin x).const_mul _)
  have H := fun φ => singletonForce_eq g mass h x φ
  rw [funext H]
  exact ((hL.neg.add ((hspin x).const_mul mass)).add
    ((spin_power_memLp hμ x 3).const_mul g)).sub (memLp_const h)

end Phi44.Proofs.Grad
