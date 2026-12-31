module

public import Phi44.Proofs.S8b.Coef.CubicProjectionComparison
public import Phi44.Proofs.S8b.Coef.ScheduledMoments
import Phi44.Proofs.S8b.Coef.LiftedCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the scheduled cubic projection to the massless moment

The torus shape defect reduces to its fine displacement moment, which
has the uniform torus-to-lattice comparison in paper line 2168.
-/

open Filter Real
open scoped Topology

namespace Phi44.Proofs

/-- At the scheduled mass the shape defect of the cubic contraction differs
from the massless weighted moment by a multiple of the scale ratio. -/
public theorem coef_scheduled_cubic_projection
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hpart : ReferenceTotals.partRef.Stmt)
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (hd : ReferenceKernels.massDerivative.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ}, IsDepthRatio b θ Q → θ ≤ 1 →
        ∀ (s : Stop b θ M) (m : ℕ), m < s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      let N := levelSide Q b M (m + 1)
      |shapeDefect b (m + 1) N ν (s.sched (m + 1)) (stepS b m N ν (s.sched m)) -
        coef_stepMoment b m ν 1| ≤ C * ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  filter_upwards [coef_torus_cubic_projected_moment hs hv hg hgt hpart htotal hfourier hd hk,
    coef_scheduled_fine_moment hs hv hg hgt hd hr hl hc hk hkl 1 le_rfl] with ρ hproj hmoment
  intro b _ hb ho
  obtain ⟨A, hA, hproj⟩ := hproj b hb ho
  obtain ⟨B, hB, hmoment⟩ := hmoment b hb ho
  refine ⟨2 * b * A + B, by positivity, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν N
  let r := (b : ℝ) ^ m / (b : ℝ) ^ s.n
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht' : s.sched (m + 1) ≤ 1 :=
    (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans (s.upper.trans hθ)
  have hpos : 0 < (b : ℝ) ^ 2 := by positivity
  have ht : s.sched m ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
    refine ⟨s.sched_pos m, ?_⟩
    rw [s.sched_succ (NeZero.ne b), mul_comm] at ht'
    simpa only [one_div] using (le_div_iff₀ hpos).mpr ht'
  have hN : Even N := hQ.2.2.1.mul_right _
  have hsize : 1 ≤ s.sched m * ((b * N : ℕ) : ℝ) ^ 2 := by
    rw [coef_levelSide_succ (hm.trans_le s.n_le)]
    exact s.one_le_sched_mul_sq hQ ((hm.trans_le s.n_le).le)
  have hroot : √(s.sched (m + 1)) ≤ (b : ℝ) * r := by
    have H := coef_stop_sqrt_sched s hθ (m + 1)
    rw [pow_succ, mul_comm ((b : ℝ) ^ m), mul_div_assoc] at H
    exact H
  have hsize' : 1 ≤ s.sched (m + 1) * (N : ℝ) ^ 2 :=
    s.one_le_sched_mul_sq hQ (hm.trans_le s.n_le)
  have hinv : (N : ℝ)⁻¹ ≤ √(s.sched (m + 1)) := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (s.sched_pos (m + 1)).le, inv_pow, ← one_div]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2)).mpr hsize'
  have h₁ := hproj N m hN ν hν (s.sched m) ht hsize
  dsimp only at h₁
  rw [← s.sched_succ (NeZero.ne b)] at h₁
  have h₂ := hmoment Q M hQ hθ s m hm ν hν
  dsimp only at h₂
  norm_num only [Nat.reduceAdd, pow_one] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h := mul_le_mul_of_nonneg_left
    (show √(s.sched (m + 1)) + (N : ℝ)⁻¹ ≤ 2 * b * r by linarith only [hroot, hinv]) hA.le
  change A * (√(s.sched (m + 1)) + (N : ℝ)⁻¹) + B * r ≤ (2 * b * A + B) * r
  nlinarith only [h]

end Phi44.Proofs
