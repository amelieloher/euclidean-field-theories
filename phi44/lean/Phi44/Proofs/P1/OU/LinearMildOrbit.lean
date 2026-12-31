module

public import Phi44.Defs.P1b.Dynamics
public import Phi44.Proofs.P1.OU.MovingNoiseTests
import Phi44.Proofs.P1.OU.MovingNoiseLimit

/-!
# Mild identity along a backward Schwartz orbit

Apply the moving-test argument to equally spaced partitions. Their
cutoff noise tests converge to the actual space-time evaluation.
-/

open Filter MeasureTheory Set Topology
open scoped Laplacian

namespace Phi44.Proofs

/-- A weak solution tested along any continuous backward Schwartz orbit
satisfying the scalar backward equation obeys the mild identity. -/
public theorem ou_linear_mild_backward_orbit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ D P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (v : ℝ → SchwartzTestFn) (hv : ContinuousOn v (Icc a b))
    (hderiv : ∀ F : RealDistribution, ∀ s ∈ Ioo a b,
      HasDerivAt (fun u => F (v u)) (-F ((η * ν) • Δ (v s))) s) :
    ∀ᵐ ω ∂P, D b ω (v b) = D a ω (v a) + √(2 * η) * ξ (ouMovingNoise a b v) ω := by
  let t (n k : ℕ) := a + (b - a) * (k : ℝ) / (n + 1)
  have ht (n : ℕ) : Monotone (t n) := by
    intro k j hkj
    change a + (b - a) * (k : ℝ) / (n + 1) ≤ a + (b - a) * (j : ℝ) / (n + 1)
    gcongr
  have hzero (n : ℕ) : t n 0 = a := by simp [t]
  have hlast (n : ℕ) : t n (n + 1) = b := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [t, mul_div_cancel_right₀, hn]
  have hmesh (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, ∀ k < n + 1, t n (k + 1) - t n k < δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
    filter_upwards [eventually_ge_atTop m] with n hn k _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiff : t n (k + 1) - t n k = (b - a) / (n + 1) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    apply (div_lt_iff₀ hpos).mpr
    have hm' := (div_lt_iff₀ hδ).mp hm
    have hn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  exact ou_linear_backward_test h ha v hv hderiv t (fun n => n + 1) ht hzero hlast hmesh _
    (ou_moving_noise_memLp hv) (ou_moving_noise_step_limit ha hv t (fun n => n + 1) ht hzero hlast hmesh)

end Phi44.Proofs
